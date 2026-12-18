module

public import Defs
public import MainCover
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.MeasureTheory.Constructions.SimpleGraph

/-!
# Universality: Deduction of Spanning $1$-Density Universality (Conjecture 5.1)

Formalizes Section 5.1 of the paper:
Deduces `OneDensityUniversality.main_target` (Conjecture 5.1 of Campos–Morris–Morris–Riordan,
arXiv:2612.11595) from Theorem 1.1 (`polylog_cover_probability_ineq_exp`) and the explicit
hypothesis `CMMRCoverWeightLowerBound`:
1. Finite-sum bridge between `SimpleGraph.binomialRandom (Fin n) p` and `bernProb Finset.univ`.
2. Monotone density normalization $p_*(n) = n^{-1/\lambda + \varepsilon_0} \le p(n)$ and exact
   two-round coupling $G_1 \cup G_2 \sim G(n, p_*(n))$ at $p_1(n) = 1 - \sqrt{1 - p_*(n)}$.
3. Verification that every $H$ with $\Delta(H) \le \Delta$ and $m_1(H) \le \lambda$ lies in
   `InCMMRFamily H Δ (p₁ n) n ε'`, invoking `hCMMR`.
4. Second-round exposure via `polylog_cover_probability_ineq_exp` on `fragmentHypergraph H G₁`.
5. Counting bound on bounded-degree graphs and union bound yielding $\Pr(\text{UniversalFor}) \to 1$.
-/

@[expose] public section

namespace OneDensityUniversality

open scoped BigOperators ENNReal Classical

/-! ## Section 1: Finite-Sum Bridge for `SimpleGraph.binomialRandom (Fin n) p` -/

section BinomialBridge

/-- The edge set of `G : SimpleGraph (Fin n)` as a `Finset (CompleteEdge n)`. -/
private noncomputable def graphEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    Finset (CompleteEdge n) :=
  open Classical in
  Finset.univ.filter fun e : CompleteEdge n => e.1 ∈ G.edgeSet

/-- Reconstruct a simple graph on `Fin n` from a `Finset (CompleteEdge n)`. -/
private def graphOfEdges {n : ℕ} (S : Finset (CompleteEdge n)) : SimpleGraph (Fin n) where
  Adj u v := ∃ h : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag, ⟨s(u, v), h⟩ ∈ S
  symm := ⟨fun u v ⟨h, hm⟩ => by
    have h' : ¬ (s(v, u) : Sym2 (Fin n)).IsDiag := by simpa [Sym2.eq_swap] using h
    exact ⟨h', by simpa [Sym2.eq_swap] using hm⟩⟩
  loopless := ⟨fun v ⟨h, _⟩ => h (Sym2.mk_isDiag_iff.2 rfl)⟩

private lemma mem_graphEdges {n : ℕ} {G : SimpleGraph (Fin n)} {e : CompleteEdge n} :
    e ∈ graphEdges G ↔ e.1 ∈ G.edgeSet := by
  classical
  simp [graphEdges]

private lemma graphEdges_graphOfEdges {n : ℕ} (S : Finset (CompleteEdge n)) :
    graphEdges (graphOfEdges S) = S := by
  ext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    simp only [mem_graphEdges, graphOfEdges, SimpleGraph.mem_edgeSet]
    exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨he, h⟩⟩

private lemma graphOfEdges_graphEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    graphOfEdges (graphEdges G) = G := by
  ext u v
  simp only [graphOfEdges, mem_graphEdges, SimpleGraph.mem_edgeSet]
  constructor
  · rintro ⟨_, h⟩
    exact h
  · intro h
    exact ⟨by simpa [Sym2.mk_isDiag_iff] using G.ne_of_adj h, h⟩

/-- Bijection between `SimpleGraph (Fin n)` and `Finset (CompleteEdge n)`. -/
private noncomputable def graphEdgesEquiv (n : ℕ) :
    SimpleGraph (Fin n) ≃ Finset (CompleteEdge n) where
  toFun := graphEdges
  invFun := graphOfEdges
  left_inv := graphOfEdges_graphEdges
  right_inv := graphEdges_graphOfEdges

private lemma graphEdges_sup {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) :
    graphEdges (G₁ ⊔ G₂) = graphEdges G₁ ∪ graphEdges G₂ := by
  ext e
  simp only [mem_graphEdges, Finset.mem_union, SimpleGraph.edgeSet_sup, Set.mem_union]

private lemma graphEdges_bot (n : ℕ) :
    graphEdges (⊥ : SimpleGraph (Fin n)) = ∅ := by
  ext e
  simp [mem_graphEdges]

private lemma graphEdges_le_iff {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) :
    G₁ ≤ G₂ ↔ graphEdges G₁ ⊆ graphEdges G₂ := by
  constructor
  · intro h e he
    rw [mem_graphEdges] at he ⊢
    exact SimpleGraph.edgeSet_mono h he
  · intro h u v huv
    have hnd : ¬ (s(u, v) : Sym2 (Fin n)).IsDiag := by
      simpa [Sym2.mk_isDiag_iff] using G₁.ne_of_adj huv
    have hm : (⟨s(u, v), hnd⟩ : CompleteEdge n) ∈ graphEdges G₁ := by
      simpa [mem_graphEdges, SimpleGraph.mem_edgeSet] using huv
    have hm2 := h hm
    simpa [mem_graphEdges, SimpleGraph.mem_edgeSet] using hm2

private lemma card_graphEdges {n : ℕ} (G : SimpleGraph (Fin n)) :
    (graphEdges G).card = G.edgeSet.ncard := by
  classical
  have himg : (Subtype.val '' (graphEdges G : Set (CompleteEdge n))) = G.edgeSet := by
    ext e
    simp only [Set.mem_image, Finset.mem_coe, mem_graphEdges, Subtype.exists]
    constructor
    · rintro ⟨a, _, ha, rfl⟩
      exact ha
    · intro he
      exact ⟨e, G.not_isDiag_of_mem_edgeSet he, he, rfl⟩
  rw [← himg, Set.ncard_image_of_injective _ Subtype.val_injective, Set.ncard_coe_finset]

private lemma card_completeEdge (n : ℕ) :
    (Finset.univ : Finset (CompleteEdge n)).card = n.choose 2 := by
  classical
  have htop : graphEdges (⊤ : SimpleGraph (Fin n)) = Finset.univ := by
    ext ⟨e, he⟩
    simp [mem_graphEdges, SimpleGraph.edgeSet_top, he]
  rw [← htop, card_graphEdges]
  have hfin : (⊤ : SimpleGraph (Fin n)).edgeSet.ncard = (⊤ : SimpleGraph (Fin n)).edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hfin, SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]

private lemma measurableSingletonClass_simpleGraph (n : ℕ) :
    MeasurableSingletonClass (SimpleGraph (Fin n)) := by
  constructor
  intro G
  have hEq : ({G} : Set (SimpleGraph (Fin n))) =
      ⋂ (u : Fin n) (v : Fin n),
        (fun G' : SimpleGraph (Fin n) => G'.Adj u v) ⁻¹' {G.Adj u v} := by
    ext G'
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_preimage]
    constructor
    · rintro rfl u v; rfl
    · intro h
      ext u v
      rw [h u v]
  rw [hEq]
  refine MeasurableSet.iInter fun u => MeasurableSet.iInter fun v => ?_
  have hmeas : Measurable (fun G' : SimpleGraph (Fin n) => G'.Adj u v) :=
    (measurable_pi_apply v).comp ((measurable_pi_apply u).comp SimpleGraph.measurable_adj)
  exact hmeas (MeasurableSet.singleton _)

private lemma measurableSet_simpleGraph {n : ℕ} (S : Set (SimpleGraph (Fin n))) :
    MeasurableSet S := by
  have := measurableSingletonClass_simpleGraph n
  exact Set.Finite.measurableSet (Set.toFinite S)

private lemma binomialRandom_singleton_eq_ofReal {n : ℕ} (p : unitInterval)
    (G : SimpleGraph (Fin n)) :
    SimpleGraph.binomialRandom (Fin n) p {G} =
      ENNReal.ofReal (bernProb Finset.univ (p : ℝ) (graphEdges G)) := by
  rw [SimpleGraph.binomialRandom_singleton]
  have hp0 : 0 ≤ (p : ℝ) := p.2.1
  have hp1 : 0 ≤ 1 - (p : ℝ) := sub_nonneg.2 p.2.2
  simp only [bernProb, Finset.subset_univ, ↓reduceIte, card_graphEdges, card_completeEdge,
    Nat.card_fin]
  rw [ENNReal.ofReal_mul (pow_nonneg hp0 _), ENNReal.ofReal_pow hp0, ENNReal.ofReal_pow hp1]
  congr 1
  · congr 1
    exact (ENNReal.ofReal_eq_coe_nnreal hp0).symm
  · congr 1
    have hsymm : (unitInterval.symm p : ℝ) = 1 - (p : ℝ) := rfl
    rw [← hsymm]
    exact (ENNReal.ofReal_eq_coe_nnreal hp1).symm

private lemma binomialRandom_eq_ofReal_sum {n : ℕ} (p : unitInterval)
    (S : Set (SimpleGraph (Fin n))) :
    SimpleGraph.binomialRandom (Fin n) p S =
      ENNReal.ofReal (∑ G ∈ S.toFinset, bernProb Finset.univ (p : ℝ) (graphEdges G)) := by
  have := measurableSingletonClass_simpleGraph n
  have hS : S = ⋃ G ∈ S.toFinset, ({G} : Set (SimpleGraph (Fin n))) := by
    ext G
    simp
  conv_lhs => rw [hS]
  rw [MeasureTheory.measure_biUnion_finset]
  · simp_rw [binomialRandom_singleton_eq_ofReal]
    rw [ENNReal.ofReal_sum_of_nonneg]
    intro G _
    exact bernProb_nonneg Finset.univ p.2.1 p.2.2 (graphEdges G)
  · intro G₁ _ G₂ _ hne
    exact Set.disjoint_singleton.2 hne
  · intro G _
    exact MeasurableSet.singleton G

private lemma binomialRandom_toReal_eq_sum {n : ℕ} (p : unitInterval)
    (S : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) p S).toReal =
      ∑ G ∈ S.toFinset, bernProb Finset.univ (p : ℝ) (graphEdges G) := by
  rw [binomialRandom_eq_ofReal_sum, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun G _ => bernProb_nonneg Finset.univ p.2.1 p.2.2 (graphEdges G)

private lemma binomialRandom_toReal_eq_sum_filter {n : ℕ} (p : unitInterval)
    (S : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) p S).toReal =
      ∑ G ∈ Finset.univ.filter (fun G => G ∈ S),
        bernProb Finset.univ (p : ℝ) (graphEdges G) := by
  rw [binomialRandom_toReal_eq_sum]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext G
  simp

private lemma binomialRandom_mono_of_upward {n : ℕ} (p₁ p₂ : unitInterval)
    (hp : (p₁ : ℝ) ≤ (p₂ : ℝ)) (S : Set (SimpleGraph (Fin n)))
    (hup : ∀ G₁ G₂ : SimpleGraph (Fin n), G₁ ≤ G₂ → G₁ ∈ S → G₂ ∈ S) :
    SimpleGraph.binomialRandom (Fin n) p₁ S ≤ SimpleGraph.binomialRandom (Fin n) p₂ S := by
  classical
  rw [binomialRandom_eq_ofReal_sum, binomialRandom_eq_ofReal_sum]
  apply ENNReal.ofReal_le_ofReal
  have hsum : ∀ q : unitInterval,
      ∑ G ∈ S.toFinset, bernProb Finset.univ (q : ℝ) (graphEdges G) =
      ∑ Y ∈ (Finset.univ : Finset (CompleteEdge n)).powerset.filter (fun Y => graphOfEdges Y ∈ S),
        bernProb Finset.univ (q : ℝ) Y := by
    intro q
    refine Finset.sum_nbij graphEdges ?_ ?_ ?_ ?_
    · intro G hG
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        graphOfEdges_graphEdges]
      exact Set.mem_toFinset.1 hG
    · intro G₁ _ G₂ _ h
      exact (graphEdgesEquiv n).injective h
    · intro Y hY
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and] at hY
      exact ⟨graphOfEdges Y, Set.mem_toFinset.2 hY, graphEdges_graphOfEdges Y⟩
    · intro G _; rfl
  rw [hsum p₁, hsum p₂]
  refine sum_bernProb_filter_mono Finset.univ (fun Y => graphOfEdges Y ∈ S) ?_ p₁.2.1 hp p₂.2.2
  intro W₁ W₂ hsub _ hW₁
  apply hup (graphOfEdges W₁) (graphOfEdges W₂) _ hW₁
  rw [graphEdges_le_iff, graphEdges_graphOfEdges, graphEdges_graphOfEdges]
  exact hsub

private lemma binomialRandom_two_round {n : ℕ} (p₁ pStar : unitInterval)
    (hrel : (pStar : ℝ) = 1 - (1 - (p₁ : ℝ)) * (1 - (p₁ : ℝ)))
    (S : Set (SimpleGraph (Fin n))) :
    (SimpleGraph.binomialRandom (Fin n) pStar S).toReal =
      ∑ G₁ : SimpleGraph (Fin n),
        bernProb Finset.univ (p₁ : ℝ) (graphEdges G₁) *
          (∑ G₂ ∈ Finset.univ.filter (fun G₂ : SimpleGraph (Fin n) => G₁ ⊔ G₂ ∈ S),
            bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂)) := by
  classical
  rw [binomialRandom_toReal_eq_sum]
  let f : Finset (CompleteEdge n) → ℝ := fun U => if graphOfEdges U ∈ S then 1 else 0
  have hLHS :
      ∑ G ∈ S.toFinset, bernProb Finset.univ (pStar : ℝ) (graphEdges G) =
      ∑ U ∈ (Finset.univ : Finset (CompleteEdge n)).powerset,
        bernProb Finset.univ (pStar : ℝ) U * f U := by
    have hfilt :
        ∑ U ∈ (Finset.univ : Finset (CompleteEdge n)).powerset,
          bernProb Finset.univ (pStar : ℝ) U * f U =
        ∑ U ∈ (Finset.univ : Finset (CompleteEdge n)).powerset.filter (fun U => graphOfEdges U ∈ S),
          bernProb Finset.univ (pStar : ℝ) U := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun U _ => ?_
      simp [f]
    rw [hfilt]
    refine Finset.sum_nbij graphEdges ?_ ?_ ?_ ?_
    · intro G hG
      simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and,
        graphOfEdges_graphEdges]
      exact Set.mem_toFinset.1 hG
    · intro G₁ _ G₂ _ h
      exact (graphEdgesEquiv n).injective h
    · intro Y hY
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
        true_and] at hY
      exact ⟨graphOfEdges Y, Set.mem_toFinset.2 hY, graphEdges_graphOfEdges Y⟩
    · intro G _; rfl
  rw [hLHS, hrel, ← bernProb_union_conv Finset.univ (p₁ : ℝ) (p₁ : ℝ) f]
  have hpow : (Finset.univ : Finset (CompleteEdge n)).powerset = Finset.univ := by
    ext U; simp
  rw [hpow]
  rw [← Equiv.sum_comp (graphEdgesEquiv n)]
  refine Finset.sum_congr rfl fun G₁ _ => ?_
  rw [← Equiv.sum_comp (graphEdgesEquiv n), Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun G₂ _ => ?_
  change bernProb Finset.univ (p₁ : ℝ) (graphEdges G₁) *
      bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂) *
      f (graphEdges G₁ ∪ graphEdges G₂) =
    if G₁ ⊔ G₂ ∈ S then
      bernProb Finset.univ (p₁ : ℝ) (graphEdges G₁) * bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂)
    else 0
  rw [← graphEdges_sup, show f (graphEdges (G₁ ⊔ G₂)) = if G₁ ⊔ G₂ ∈ S then 1 else 0 by
    simp [f, graphOfEdges_graphEdges]]
  split_ifs <;> ring

private lemma sum_bernProb_graphEdges {n : ℕ} (p : ℝ) :
    ∑ G : SimpleGraph (Fin n), bernProb Finset.univ p (graphEdges G) = 1 := by
  have h1 := sum_bernProb (Finset.univ : Finset (CompleteEdge n)) p
  have hpow : (Finset.univ : Finset (CompleteEdge n)).powerset = Finset.univ := by
    ext U; simp
  rw [hpow] at h1
  rw [← h1]
  exact Equiv.sum_comp (graphEdgesEquiv n) (fun U => bernProb Finset.univ p U)

end BinomialBridge

/-! ## Section 2: Fragment Hypergraph Equivalence and Bounded-Degree Counting -/

section FragmentAndCounting

private lemma universalFor_upward {n : ℕ} {Δ : ℕ} {lam : ℝ}
    {G₁ G₂ : SimpleGraph (Fin n)} (hle : G₁ ≤ G₂)
    (hU : UniversalFor G₁ Δ lam) : UniversalFor G₂ Δ lam :=
  fun H hdeg hdens => (hU H hdeg hdens).trans (SimpleGraph.IsContained.of_le hle)

private lemma isContained_sup_iff {n : ℕ} (H G₁ G₂ : SimpleGraph (Fin n)) :
    SimpleGraph.IsContained H (G₁ ⊔ G₂) ↔
      ∃ σ : Equiv.Perm (Fin n),
        (Finset.univ.filter fun e : CompleteEdge n =>
          Sym2.map σ.symm e.1 ∈ H.edgeSet ∧ e.1 ∉ G₁.edgeSet) ⊆ graphEdges G₂ := by
  classical
  constructor
  · rintro ⟨f⟩
    let σ : Equiv.Perm (Fin n) :=
      Equiv.ofBijective f (Finite.injective_iff_bijective.1 f.injective)
    refine ⟨σ, fun e he => ?_⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at he
    rw [mem_graphEdges]
    rcases e with ⟨e, hnd⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadjH : H.Adj (σ.symm u) (σ.symm v) := by
        simpa [SimpleGraph.mem_edgeSet] using he.1
      have hadjSup : (G₁ ⊔ G₂).Adj (f (σ.symm u)) (f (σ.symm v)) := f.toHom.map_rel hadjH
      have hfu : f (σ.symm u) = u := σ.apply_symm_apply u
      have hfv : f (σ.symm v) = v := σ.apply_symm_apply v
      rw [hfu, hfv] at hadjSup
      rcases hadjSup with h1 | h2
      · exact False.elim (he.2 (by simpa [SimpleGraph.mem_edgeSet] using h1))
      · simpa [SimpleGraph.mem_edgeSet] using h2
  · rintro ⟨σ, hsub⟩
    refine ⟨⟨⟨σ, ?_⟩, σ.injective⟩⟩
    intro a b hab
    have hne : σ a ≠ σ b := fun h => H.ne_of_adj hab (σ.injective h)
    have hnd : ¬ (s(σ a, σ b) : Sym2 (Fin n)).IsDiag := by
      simpa [Sym2.mk_isDiag_iff] using hne
    by_cases h1 : (s(σ a, σ b) : Sym2 (Fin n)) ∈ G₁.edgeSet
    · exact Or.inl (by simpa [SimpleGraph.mem_edgeSet] using h1)
    · have hmem : (⟨s(σ a, σ b), hnd⟩ : CompleteEdge n) ∈
          Finset.univ.filter (fun e : CompleteEdge n =>
            Sym2.map σ.symm e.1 ∈ H.edgeSet ∧ e.1 ∉ G₁.edgeSet) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨by simpa [SimpleGraph.mem_edgeSet] using hab, h1⟩
      have h2 := hsub hmem
      rw [mem_graphEdges] at h2
      exact Or.inr (by simpa [SimpleGraph.mem_edgeSet] using h2)

private lemma not_isContained_sup_iff_mem_indepSets {n : ℕ} (H G₁ G₂ : SimpleGraph (Fin n)) :
    ¬ SimpleGraph.IsContained H (G₁ ⊔ G₂) ↔
      graphEdges G₂ ∈ indepSets Finset.univ (fragmentHypergraph H G₁) := by
  classical
  rw [isContained_sup_iff, mem_indepSets]
  simp only [Finset.subset_univ, true_and, fragmentHypergraph, Finset.mem_image,
    Finset.mem_univ, true_and, not_exists, forall_exists_index, forall_apply_eq_imp_iff]

private lemma fragmentHypergraph_isHypergraphOn {n : ℕ} (H G₁ : SimpleGraph (Fin n))
    (hnot : ¬ SimpleGraph.IsContained H G₁) :
    IsHypergraphOn Finset.univ (fragmentHypergraph H G₁) := by
  classical
  intro E hE
  refine ⟨?_, Finset.subset_univ E⟩
  rw [Finset.nonempty_iff_ne_empty]
  intro hEmpty
  rcases Finset.mem_image.1 hE with ⟨σ, _, rfl⟩
  apply hnot
  have hsub : (Finset.univ.filter fun e : CompleteEdge n =>
      Sym2.map σ.symm e.1 ∈ H.edgeSet ∧ e.1 ∉ G₁.edgeSet) ⊆ graphEdges (⊥ : SimpleGraph (Fin n)) := by
    rw [hEmpty]
    exact Finset.empty_subset _
  have hsup := (isContained_sup_iff H G₁ ⊥).2 ⟨σ, hsub⟩
  simpa using hsup

private lemma card_mem_fragmentHypergraph_le {n : ℕ} (H G₁ : SimpleGraph (Fin n))
    {E : Finset (CompleteEdge n)} (hE : E ∈ fragmentHypergraph H G₁) :
    E.card ≤ H.edgeSet.ncard := by
  classical
  rw [← card_graphEdges H]
  rcases Finset.mem_image.1 hE with ⟨σ, _, rfl⟩
  let g : CompleteEdge n → CompleteEdge n := fun e =>
    ⟨Sym2.map σ.symm e.1, by
      rcases e with ⟨e, hnd⟩
      induction e using Sym2.ind with
      | _ u v =>
        simp only [Sym2.map_mk, Sym2.mk_isDiag_iff] at hnd ⊢
        exact fun h => hnd (σ.symm.injective h)⟩
  have hmaps : Set.MapsTo g
      (↑(Finset.univ.filter fun e : CompleteEdge n =>
        Sym2.map σ.symm e.1 ∈ H.edgeSet ∧ e.1 ∉ G₁.edgeSet))
      (↑(graphEdges H)) := by
    intro e he
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at he
    simp only [Finset.mem_coe, mem_graphEdges, g]
    exact he.1
  have hinj : Set.InjOn g
      (↑(Finset.univ.filter fun e : CompleteEdge n =>
        Sym2.map σ.symm e.1 ∈ H.edgeSet ∧ e.1 ∉ G₁.edgeSet)) := by
    intro e₁ _ e₂ _ heq
    have hval : Sym2.map σ.symm e₁.1 = Sym2.map σ.symm e₂.1 := congrArg Subtype.val heq
    apply Subtype.ext
    have h1 := congrArg (Sym2.map σ) hval
    simpa [Sym2.map_map] using h1
  exact Finset.card_le_card_of_injOn g hmaps hinj

private lemma one_le_edgeSet_ncard_of_not_isContained {n : ℕ} (H G₁ : SimpleGraph (Fin n))
    (hnot : ¬ SimpleGraph.IsContained H G₁) :
    1 ≤ H.edgeSet.ncard := by
  by_contra hlt
  have h0 : H.edgeSet.ncard = 0 := by omega
  rw [← card_graphEdges H, Finset.card_eq_zero] at h0
  have hH : H = ⊥ := by
    rw [← graphOfEdges_graphEdges H, h0]
    ext u v
    simp [graphOfEdges]
  rw [hH] at hnot
  exact hnot (SimpleGraph.IsContained.of_le bot_le)

private lemma edgeSet_ncard_le_of_maxDegreeLE {n Δ : ℕ} (H : SimpleGraph (Fin n))
    (hdeg : MaxDegreeLE H Δ) :
    H.edgeSet.ncard ≤ Δ * n / 2 := by
  classical
  have h2 : 2 * H.edgeFinset.card ≤ Δ * n := by
    rw [← SimpleGraph.sum_degrees_eq_twice_card_edges]
    calc ∑ v : Fin n, H.degree v
        ≤ ∑ _v : Fin n, Δ := by
          refine Finset.sum_le_sum fun v _ => ?_
          have hd : H.degree v = (H.neighborSet v).ncard := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset,
              SimpleGraph.coe_neighborFinset]
          rw [hd]
          exact hdeg v
      _ = n * Δ := by simp
      _ = Δ * n := Nat.mul_comm n Δ
  have hcard : H.edgeSet.ncard = H.edgeFinset.card := by
    rw [← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]
  rw [hcard]
  omega

private lemma card_maxDegreeLE_le_exp {n Δ : ℕ} (hn3 : 3 ≤ n) (hnΔ : Δ + 1 ≤ n) :
    ((Finset.univ.filter (fun H : SimpleGraph (Fin n) => MaxDegreeLE H Δ)).card : ℝ) ≤
      Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) := by
  classical
  set k := Δ * n / 2
  have hcard_le : (Finset.univ.filter (fun H : SimpleGraph (Fin n) => MaxDegreeLE H Δ)).card ≤
      binomLe (n.choose 2) k := by
    calc (Finset.univ.filter (fun H : SimpleGraph (Fin n) => MaxDegreeLE H Δ)).card
        ≤ ((Finset.univ : Finset (CompleteEdge n)).powerset.filter fun S => S.card ≤ k).card :=
          Finset.card_le_card_of_injOn graphEdges
            (fun H hH => by
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hH
              simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ,
                true_and, card_graphEdges]
              exact edgeSet_ncard_le_of_maxDegreeLE H hH)
            (fun _ _ _ _ h => (graphEdgesEquiv n).injective h)
      _ = binomLe (Finset.univ : Finset (CompleteEdge n)).card k :=
          card_powerset_filter_le Finset.univ k
      _ = binomLe (n.choose 2) k := by rw [card_completeEdge]
  have hchoose_le : n.choose 2 ≤ n ^ 2 := by
    rw [Nat.choose_two_right]
    have h1 : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left n (Nat.sub_le n 1)
    have h2 : n * n = n ^ 2 := (sq n).symm
    omega
  have hbinom_le : binomLe (n.choose 2) k ≤ (k + 1) * (n ^ 2) ^ k := by
    unfold binomLe
    calc ∑ b ∈ Finset.range (k + 1), (n.choose 2).choose b
        ≤ ∑ _b ∈ Finset.range (k + 1), (n ^ 2) ^ k := by
          refine Finset.sum_le_sum fun b hb => ?_
          have hbk : b ≤ k := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
          calc (n.choose 2).choose b
              ≤ (n.choose 2) ^ b := Nat.choose_le_pow (n.choose 2) b
            _ ≤ (n ^ 2) ^ b := Nat.pow_le_pow_left hchoose_le b
            _ ≤ (n ^ 2) ^ k := Nat.pow_le_pow_right (by positivity) hbk
      _ = (k + 1) * (n ^ 2) ^ k := by simp
  have hk_bound : k + 1 ≤ n ^ n := by
    have hk1 : k + 1 ≤ n ^ 2 := by
      have hΔn : Δ * n ≤ (n - 1) * n := Nat.mul_le_mul_right n (by omega)
      have hsq : (n - 1) * n + n = n ^ 2 := by
        zify [show 1 ≤ n by omega]; ring
      omega
    exact hk1.trans (Nat.pow_le_pow_right (by omega) (by omega : 2 ≤ n))
  have h2k_le : 2 * k ≤ Δ * n := Nat.mul_div_le (Δ * n) 2
  have hnat_bound : (Finset.univ.filter (fun H : SimpleGraph (Fin n) => MaxDegreeLE H Δ)).card ≤
      n ^ ((Δ + 1) * n) := by
    calc (Finset.univ.filter (fun H : SimpleGraph (Fin n) => MaxDegreeLE H Δ)).card
        ≤ (k + 1) * (n ^ 2) ^ k := hcard_le.trans hbinom_le
      _ = (k + 1) * n ^ (2 * k) := by rw [← pow_mul]
      _ ≤ n ^ n * n ^ (Δ * n) :=
          Nat.mul_le_mul hk_bound (Nat.pow_le_pow_right (by omega) h2k_le)
      _ = n ^ (n + Δ * n) := (pow_add n n (Δ * n)).symm
      _ = n ^ ((Δ + 1) * n) := by ring_nf
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  calc ((Finset.univ.filter (fun H : SimpleGraph (Fin n) => MaxDegreeLE H Δ)).card : ℝ)
      ≤ ((n ^ ((Δ + 1) * n) : ℕ) : ℝ) := by exact_mod_cast hnat_bound
    _ = (n : ℝ) ^ ((Δ + 1) * n) := by push_cast; rfl
    _ = Real.exp ((((Δ + 1) * n : ℕ) : ℝ) * Real.log (n : ℝ)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos hn_pos, mul_comm]
    _ = Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) := by push_cast; rfl

end FragmentAndCounting

/-! ## Section 3: Asymptotic Estimates and `InCMMRFamily` Verification -/

section AsymptoticsAndCMMR

private lemma inCMMRFamily_of_oneDensity {n Δ : ℕ} {lam ε' p₁ : ℝ}
    (hlam : 1 ≤ lam) (hε' : 0 < ε') (hn : 2 ≤ n)
    (hp₁ : (n : ℝ) ^ (-(1 / lam) + 9 * ε') ≤ p₁)
    {H : SimpleGraph (Fin n)} (hdeg : MaxDegreeLE H Δ) (hdens : HasOneDensityLE H lam) :
    InCMMRFamily H Δ p₁ (n : ℝ) ε' := by
  refine ⟨hdeg, fun F hFe => ?_⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  -- Any subgraph with at least one edge has at least 2 vertices.
  have hFv : 2 ≤ F.verts.ncard := by
    have hne : F.edgeSet.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
    rcases hne with ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have hadj : F.Adj u v := by simpa [SimpleGraph.Subgraph.mem_edgeSet] using he
      have huv : u ≠ v := H.ne_of_adj (F.adj_sub hadj)
      have hu : u ∈ F.verts := F.edge_vert hadj
      have hv : v ∈ F.verts := F.edge_vert (F.symm.symm _ _ hadj)
      have hsub : ({u, v} : Set (Fin n)) ⊆ F.verts := by
        intro x hx
        rcases hx with rfl | rfl
        · exact hu
        · exact hv
      have hpair : ({u, v} : Set (Fin n)).ncard = 2 := Set.ncard_pair huv
      rw [← hpair]
      exact Set.ncard_le_ncard hsub (Set.toFinite F.verts)
  have hdensF := hdens F hFv
  have hFv_sub : (0 : ℝ) < (F.verts.ncard : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (F.verts.ncard : ℝ) := by exact_mod_cast hFv
    linarith
  have hlam0 : (0 : ℝ) < lam := by linarith
  have hve : 1 + (F.edgeSet.ncard : ℝ) / lam ≤ (F.verts.ncard : ℝ) := by
    have h1 : (F.edgeSet.ncard : ℝ) ≤ lam * ((F.verts.ncard : ℝ) - 1) :=
      (div_le_iff₀ hFv_sub).1 hdensF
    have h2 : (F.edgeSet.ncard : ℝ) / lam ≤ (F.verts.ncard : ℝ) - 1 :=
      (div_le_iff₀ hlam0).2 (by linarith)
    linarith
  set e := F.edgeSet.ncard
  set v := F.verts.ncard
  have hp₁_nonneg : 0 ≤ (n : ℝ) ^ (-(1 / lam) + 9 * ε') := Real.rpow_nonneg hn0.le _
  calc ((n : ℝ) ^ ε') ^ (8 * e) * (n : ℝ)
      = (n : ℝ) ^ (ε' * ((8 * e : ℕ) : ℝ)) * (n : ℝ) ^ (1 : ℝ) := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ ε'), ← Real.rpow_mul hn0.le, Real.rpow_one]
    _ = (n : ℝ) ^ (8 * ε' * (e : ℝ) + 1) := by
          rw [← Real.rpow_add hn0]; congr 1; push_cast; ring
    _ ≤ (n : ℝ) ^ (9 * ε' * (e : ℝ) + 1) := by
          apply Real.rpow_le_rpow_of_exponent_le hn1
          have he0 : (0 : ℝ) ≤ (e : ℝ) := Nat.cast_nonneg e
          nlinarith
    _ = (n : ℝ) ^ (1 + (e : ℝ) / lam) * (n : ℝ) ^ ((-(1 / lam) + 9 * ε') * (e : ℝ)) := by
          rw [← Real.rpow_add hn0]; congr 1; field_simp; ring
    _ ≤ (n : ℝ) ^ (v : ℝ) * ((n : ℝ) ^ (-(1 / lam) + 9 * ε')) ^ e := by
          rw [← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul hn0.le]
          exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hn1 hve)
            (Real.rpow_nonneg hn0.le _)
    _ ≤ (n : ℝ) ^ v * p₁ ^ e := by
          rw [Real.rpow_natCast]
          exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp₁_nonneg hp₁ e) (pow_nonneg hn0.le _)

private lemma eventually_polylog_le_rpow {c : ℝ} (hc : 0 < c) :
    ∀ᶠ n : ℕ in Filter.atTop,
      400000 * (Real.log ((n : ℝ) ^ 2)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ 2) ≤
        (n : ℝ) ^ (3 * c) := by
  have hlo : Filter.Tendsto (fun x : ℝ => Real.log x / x ^ c) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hc).tendsto_div_nhds_zero
  have hlo_nat : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ c) Filter.atTop (nhds 0) :=
    hlo.comp tendsto_natCast_atTop_atTop
  have hcub : Filter.Tendsto (fun n : ℕ => (Real.log (n : ℝ) / (n : ℝ) ^ c) ^ 3) Filter.atTop (nhds 0) := by
    simpa using hlo_nat.pow 3
  have hev1 : ∀ᶠ n : ℕ in Filter.atTop, (Real.log (n : ℝ) / (n : ℝ) ^ c) ^ 3 ≤ 1 / 4800000 :=
    hcub.eventually (Iic_mem_nhds (by norm_num))
  filter_upwards [hev1, Filter.eventually_ge_atTop 3] with n hle hn3
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hlog1 : (1 : ℝ) ≤ Real.log (n : ℝ) := by
    have : Real.exp 1 ≤ (n : ℝ) := by
      have he3 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
      have h3n : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
      linarith
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) this
  have hlog_sq : Real.log ((n : ℝ) ^ 2) = 2 * Real.log (n : ℝ) := by
    rw [Real.log_pow]; ring
  have hlog_esq : Real.log (Real.exp 1 * (n : ℝ) ^ 2) ≤ 3 * Real.log (n : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (pow_pos hn0 2).ne', Real.log_exp, hlog_sq]
    linarith
  have hrpow_pos : 0 < ((n : ℝ) ^ c) ^ 3 := pow_pos (Real.rpow_pos_of_pos hn0 c) 3
  have hpow3 : ((n : ℝ) ^ c) ^ 3 = (n : ℝ) ^ (3 * c) := by
    rw [← Real.rpow_natCast ((n : ℝ) ^ c), ← Real.rpow_mul hn0.le]
    congr 1; push_cast; ring
  have hcube_bound : 4800000 * (Real.log (n : ℝ)) ^ 3 ≤ (n : ℝ) ^ (3 * c) := by
    rw [div_pow, div_le_iff₀ hrpow_pos] at hle
    rw [← hpow3]
    linarith
  have hlog_nonneg : 0 ≤ Real.log (n : ℝ) := by linarith
  calc 400000 * (Real.log ((n : ℝ) ^ 2)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ 2)
      = 400000 * (2 * Real.log (n : ℝ)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ 2) := by rw [hlog_sq]
    _ ≤ 400000 * (2 * Real.log (n : ℝ)) ^ 2 * (3 * Real.log (n : ℝ)) := by
        exact mul_le_mul_of_nonneg_left hlog_esq (by positivity)
    _ = 4800000 * (Real.log (n : ℝ)) ^ 3 := by ring
    _ ≤ (n : ℝ) ^ (3 * c) := hcube_bound

private lemma tendsto_union_bound_exp {Δ : ℕ} {α : ℝ} (hα : 0 < α) :
    Filter.Tendsto
      (fun n : ℕ =>
        Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) - (2 / 3) * (n : ℝ) ^ (1 + α)))
      Filter.atTop (nhds 0) := by
  refine Real.tendsto_exp_atBot.comp ?_
  have hlo : Filter.Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ) ^ α) Filter.atTop (nhds 0) :=
    (isLittleO_log_rpow_atTop hα).tendsto_div_nhds_zero.comp tendsto_natCast_atTop_atTop
  have hΔpos : (0 : ℝ) < (Δ : ℝ) + 1 := by positivity
  have hev : ∀ᶠ n : ℕ in Filter.atTop,
      Real.log (n : ℝ) / (n : ℝ) ^ α ≤ (1 / 3) / ((Δ : ℝ) + 1) :=
    hlo.eventually (Iic_mem_nhds (by positivity))
  have hlin : Filter.Tendsto (fun n : ℕ => -(1 / 3 : ℝ) * (n : ℝ)) Filter.atTop Filter.atBot := by
    have h1 : Filter.Tendsto (fun n : ℕ => (1 / 3 : ℝ) * (n : ℝ)) Filter.atTop Filter.atTop :=
      Filter.Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
    exact (Filter.tendsto_neg_atTop_atBot.comp h1).congr fun n => by simp [neg_mul]
  refine Filter.tendsto_atBot_mono' Filter.atTop ?_ hlin
  filter_upwards [hev, Filter.eventually_ge_atTop 1] with n hle hn1
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  have hn1r : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hna_pos : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 α
  have hna_ge1 : (1 : ℝ) ≤ (n : ℝ) ^ α := Real.one_le_rpow hn1r hα.le
  have hlog_le : ((Δ : ℝ) + 1) * Real.log (n : ℝ) ≤ (1 / 3) * (n : ℝ) ^ α := by
    rw [div_le_iff₀ hna_pos] at hle
    have hmul := mul_le_mul_of_nonneg_left hle hΔpos.le
    have hcancel : ((Δ : ℝ) + 1) * ((1 / 3) / ((Δ : ℝ) + 1) * (n : ℝ) ^ α) =
        (1 / 3) * (n : ℝ) ^ α := by field_simp
    linarith
  have hrpow_split : (n : ℝ) ^ (1 + α) = (n : ℝ) * (n : ℝ) ^ α := by
    rw [Real.rpow_add hn0, Real.rpow_one]
  rw [hrpow_split]
  nlinarith

end AsymptoticsAndCMMR

/-! ## Section 4: Per-Graph Second-Round Exposure & Per-$n$ Union Bound -/

section SecondRoundAndUnion

/-- Second-round exposure for a single target graph `H` and good first-round graph `G₁`:
combines `polylog_cover_probability_ineq_exp` with the cover-weight lower bound on `E_good`. -/
private lemma second_round_per_graph_le
    {n Δ : ℕ} {lam ε' : ℝ} (hlam : 1 ≤ lam) (hε' : 0 < ε') (hn2 : 2 ≤ n)
    (p₁ : unitInterval) (hp1_pos : 0 < (p₁ : ℝ)) (hp1_lt1 : (p₁ : ℝ) < 1)
    (hp1_lower : (n : ℝ) ^ (-(1 / lam) + 9 * ε') ≤ (p₁ : ℝ))
    (hgap : 400000 * (Real.log ((n : ℝ) ^ 2)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ 2) ≤
      (n : ℝ) ^ (3 * (2 * ε')))
    {G₁ H : SimpleGraph (Fin n)}
    (hG₁_good : ∀ H' : SimpleGraph (Fin n),
      InCMMRFamily H' Δ (p₁ : ℝ) (n : ℝ) ε' →
      ∀ 𝒞 : Finset (Finset (CompleteEdge n)),
        IsCover 𝒞 (fragmentHypergraph H' G₁) →
        (n : ℝ) ^ (-ε') * (n : ℝ) ≤ coverWeight ((p₁ : ℝ) / ((n : ℝ) ^ ε') ^ 6) 𝒞)
    (hdeg : MaxDegreeLE H Δ) (hdens : HasOneDensityLE H lam) :
    (∑ G₂ ∈ Finset.univ.filter (fun G₂ : SimpleGraph (Fin n) =>
        ¬ SimpleGraph.IsContained H (G₁ ⊔ G₂)),
      bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂)) ≤
    Real.exp (-(2 / 3) * (n : ℝ) ^ (1 + 5 * ε')) := by
  have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
  by_cases hcont : SimpleGraph.IsContained H G₁
  · have hempty : Finset.univ.filter (fun G₂ : SimpleGraph (Fin n) =>
        ¬ SimpleGraph.IsContained H (G₁ ⊔ G₂)) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro G₂ _
      exact not_not.2 (hcont.trans (SimpleGraph.IsContained.of_le le_sup_left))
    rw [hempty, Finset.sum_empty]
    exact (Real.exp_pos _).le
  · have hindep_eq :
        (∑ G₂ ∈ Finset.univ.filter (fun G₂ : SimpleGraph (Fin n) =>
            ¬ SimpleGraph.IsContained H (G₁ ⊔ G₂)),
          bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂)) =
        indepProb Finset.univ (fragmentHypergraph H G₁) (p₁ : ℝ) := by
      unfold indepProb
      refine Finset.sum_nbij graphEdges ?_ ?_ ?_ ?_
      · intro G₂ hG₂
        rw [Finset.mem_filter] at hG₂
        exact (not_isContained_sup_iff_mem_indepSets H G₁ G₂).1 hG₂.2
      · intro G₂ _ G₂' _ h
        exact (graphEdgesEquiv n).injective h
      · intro Y hY
        have hG₂ : ¬ SimpleGraph.IsContained H (G₁ ⊔ graphOfEdges Y) := by
          rw [not_isContained_sup_iff_mem_indepSets, graphEdges_graphOfEdges]
          exact hY
        exact ⟨graphOfEdges Y, Finset.mem_filter.2 ⟨Finset.mem_univ _, hG₂⟩,
          graphEdges_graphOfEdges Y⟩
      · intro G₂ _; rfl
    rw [hindep_eq]
    have hℱ : IsHypergraphOn Finset.univ (fragmentHypergraph H G₁) :=
      fragmentHypergraph_isHypergraphOn H G₁ hcont
    have hr1 : 1 ≤ H.edgeSet.ncard :=
      one_le_edgeSet_ncard_of_not_isContained H G₁ hcont
    have hbound : ∀ E ∈ fragmentHypergraph H G₁, E.card ≤ H.edgeSet.ncard :=
      fun E hE => card_mem_fragmentHypergraph_le H G₁ hE
    set qn : ℝ := (p₁ : ℝ) / ((n : ℝ) ^ ε') ^ 6
    have hpow6 : ((n : ℝ) ^ ε') ^ 6 = (n : ℝ) ^ (6 * ε') := by
      rw [← Real.rpow_natCast ((n : ℝ) ^ ε'), ← Real.rpow_mul hn0.le]
      congr 1; push_cast; ring
    have hqn_pos : 0 < qn := div_pos hp1_pos (pow_pos (Real.rpow_pos_of_pos hn0 ε') 6)
    have hch_le : n.choose 2 ≤ n ^ 2 := by
      rw [Nat.choose_two_right]
      have := Nat.mul_le_mul_left n (Nat.sub_le n 1)
      have hsq : n * n = n ^ 2 := (sq n).symm
      omega
    have hN_le : ((max 2 (activeVerts (fragmentHypergraph H G₁)).card : ℕ) : ℝ) ≤ (n : ℝ) ^ 2 := by
      have hact_le : (activeVerts (fragmentHypergraph H G₁)).card ≤ n.choose 2 := by
        calc (activeVerts (fragmentHypergraph H G₁)).card
            ≤ (Finset.univ : Finset (CompleteEdge n)).card :=
              Finset.card_le_card (Finset.subset_univ _)
          _ = n.choose 2 := card_completeEdge n
      have hmax_le : max 2 (activeVerts (fragmentHypergraph H G₁)).card ≤ n ^ 2 :=
        max_le (by nlinarith) (hact_le.trans hch_le)
      exact_mod_cast hmax_le
    have hr_le : (H.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 := by
      have h1 : H.edgeSet.ncard ≤ n.choose 2 := by
        rw [← card_graphEdges H, ← card_completeEdge n]
        exact Finset.card_le_card (Finset.subset_univ _)
      exact_mod_cast h1.trans hch_le
    have hN_pos : (0 : ℝ) < ((max 2 (activeVerts (fragmentHypergraph H G₁)).card : ℕ) : ℝ) := by
      have : 2 ≤ max 2 (activeVerts (fragmentHypergraph H G₁)).card := le_max_left _ _
      exact_mod_cast (by omega : 0 < max 2 (activeVerts (fragmentHypergraph H G₁)).card)
    have hN_ge1 : (1 : ℝ) ≤ ((max 2 (activeVerts (fragmentHypergraph H G₁)).card : ℕ) : ℝ) := by
      have : 2 ≤ max 2 (activeVerts (fragmentHypergraph H G₁)).card := le_max_left _ _
      exact_mod_cast (by omega : 1 ≤ max 2 (activeVerts (fragmentHypergraph H G₁)).card)
    have hr_pos : (0 : ℝ) < (H.edgeSet.ncard : ℝ) := by
      exact_mod_cast (by omega : 0 < H.edgeSet.ncard)
    have hgap_inst :
        min (30 * (H.edgeSet.ncard : ℝ))
          (400000 * (Real.log ((max 2 (activeVerts (fragmentHypergraph H G₁)).card : ℕ) : ℝ)) ^ 2 *
            Real.log (Real.exp 1 * (H.edgeSet.ncard : ℝ))) * qn ≤ (p₁ : ℝ) := by
      have hlogN : Real.log ((max 2 (activeVerts (fragmentHypergraph H G₁)).card : ℕ) : ℝ) ≤
          Real.log ((n : ℝ) ^ 2) := Real.log_le_log hN_pos hN_le
      have hlogN_nonneg : 0 ≤ Real.log ((max 2 (activeVerts (fragmentHypergraph H G₁)).card : ℕ) : ℝ) :=
        Real.log_nonneg hN_ge1
      have hlogr : Real.log (Real.exp 1 * (H.edgeSet.ncard : ℝ)) ≤
          Real.log (Real.exp 1 * (n : ℝ) ^ 2) :=
        Real.log_le_log (mul_pos (Real.exp_pos 1) hr_pos)
          (mul_le_mul_of_nonneg_left hr_le (Real.exp_pos 1).le)
      have hlogr_nonneg : 0 ≤ Real.log (Real.exp 1 * (H.edgeSet.ncard : ℝ)) := by
        apply Real.log_nonneg
        have h1 : (1 : ℝ) ≤ (H.edgeSet.ncard : ℝ) := by exact_mod_cast hr1
        have he1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
        nlinarith
      have hpoly_le :
          400000 * (Real.log ((max 2 (activeVerts (fragmentHypergraph H G₁)).card : ℕ) : ℝ)) ^ 2 *
            Real.log (Real.exp 1 * (H.edgeSet.ncard : ℝ)) ≤ (n : ℝ) ^ (6 * ε') := by
        calc _ ≤ 400000 * (Real.log ((n : ℝ) ^ 2)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ 2) := by
              apply mul_le_mul
              · apply mul_le_mul_of_nonneg_left
                · exact pow_le_pow_left₀ hlogN_nonneg hlogN 2
                · norm_num
              · exact hlogr
              · exact hlogr_nonneg
              · positivity
          _ ≤ (n : ℝ) ^ (3 * (2 * ε')) := hgap
          _ = (n : ℝ) ^ (6 * ε') := by congr 1; ring
      calc min (30 * (H.edgeSet.ncard : ℝ))
            (400000 * (Real.log ((max 2 (activeVerts (fragmentHypergraph H G₁)).card : ℕ) : ℝ)) ^ 2 *
              Real.log (Real.exp 1 * (H.edgeSet.ncard : ℝ))) * qn
          ≤ (400000 * (Real.log ((max 2 (activeVerts (fragmentHypergraph H G₁)).card : ℕ) : ℝ)) ^ 2 *
              Real.log (Real.exp 1 * (H.edgeSet.ncard : ℝ))) * qn :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) hqn_pos.le
        _ ≤ (n : ℝ) ^ (6 * ε') * qn := mul_le_mul_of_nonneg_right hpoly_le hqn_pos.le
        _ = (p₁ : ℝ) := by
            simp only [qn, hpow6]
            have hne : (n : ℝ) ^ (6 * ε') ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
            field_simp
    have hthm := polylog_cover_probability_ineq_exp Finset.univ (fragmentHypergraph H G₁)
      hℱ H.edgeSet.ncard hr1 hbound qn (p₁ : ℝ) hqn_pos hp1_pos hp1_lt1 hgap_inst
    have htau_ge : (n : ℝ) ^ (-ε') * (n : ℝ) ≤
        minCoverWeight Finset.univ (fragmentHypergraph H G₁) qn := by
      rcases exists_minCoverWeight qn hℱ with ⟨𝒞, _, h𝒞, hEq⟩
      rw [← hEq]
      exact hG₁_good H (inCMMRFamily_of_oneDensity hlam hε' hn2 hp1_lower hdeg hdens) 𝒞 h𝒞
    refine hthm.trans (Real.exp_le_exp.2 ?_)
    have hratio : 2 * (p₁ : ℝ) / (3 * qn) = (2 / 3) * (n : ℝ) ^ (6 * ε') := by
      simp only [qn, hpow6]
      have hpne : (p₁ : ℝ) ≠ 0 := hp1_pos.ne'
      have hne : (n : ℝ) ^ (6 * ε') ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
      field_simp
    have hexp_prod :
        (2 / 3) * (n : ℝ) ^ (6 * ε') * ((n : ℝ) ^ (-ε') * (n : ℝ)) =
          (2 / 3) * (n : ℝ) ^ (1 + 5 * ε') := by
      have h1 : (n : ℝ) ^ (6 * ε') * (n : ℝ) ^ (-ε') * (n : ℝ) = (n : ℝ) ^ (1 + 5 * ε') := by
        rw [← Real.rpow_add hn0, ← Real.rpow_add_one hn0.ne']
        congr 1; ring
      linarith [mul_assoc (2 / 3 : ℝ) ((n : ℝ) ^ (6 * ε')) ((n : ℝ) ^ (-ε') * (n : ℝ)),
        mul_assoc ((n : ℝ) ^ (6 * ε')) ((n : ℝ) ^ (-ε')) (n : ℝ), h1]
    have hprod_le :
        (2 / 3) * (n : ℝ) ^ (1 + 5 * ε') ≤
          (2 * (p₁ : ℝ) / (3 * qn)) *
            minCoverWeight Finset.univ (fragmentHypergraph H G₁) qn := by
      rw [hratio, ← hexp_prod]
      exact mul_le_mul_of_nonneg_left htau_ge (by positivity)
    linarith

/-- Per-$n$ two-round union bound on failure of universality at density `pStar`. -/
private lemma badEvent_toReal_le_union
    {n Δ : ℕ} {lam ε' : ℝ} (hlam : 1 ≤ lam) (hε' : 0 < ε')
    (hn3 : 3 ≤ n) (hnΔ : Δ + 1 ≤ n)
    (p₁ pStar : unitInterval)
    (hrel : (pStar : ℝ) = 1 - (1 - (p₁ : ℝ)) * (1 - (p₁ : ℝ)))
    (hp1_pos : 0 < (p₁ : ℝ)) (hp1_lt1 : (p₁ : ℝ) < 1)
    (hp1_lower : (n : ℝ) ^ (-(1 / lam) + 9 * ε') ≤ (p₁ : ℝ))
    (hgap : 400000 * (Real.log ((n : ℝ) ^ 2)) ^ 2 * Real.log (Real.exp 1 * (n : ℝ) ^ 2) ≤
      (n : ℝ) ^ (3 * (2 * ε')))
    (E_good : Set (SimpleGraph (Fin n)))
    (hE_good : ∀ G₁ ∈ E_good, ∀ H' : SimpleGraph (Fin n),
      InCMMRFamily H' Δ (p₁ : ℝ) (n : ℝ) ε' →
      ∀ 𝒞 : Finset (Finset (CompleteEdge n)),
        IsCover 𝒞 (fragmentHypergraph H' G₁) →
        (n : ℝ) ^ (-ε') * (n : ℝ) ≤ coverWeight ((p₁ : ℝ) / ((n : ℝ) ^ ε') ^ 6) 𝒞) :
    (SimpleGraph.binomialRandom (Fin n) pStar
        {G : SimpleGraph (Fin n) | ¬ UniversalFor G Δ lam}).toReal ≤
      (1 - (SimpleGraph.binomialRandom (Fin n) p₁ E_good).toReal) +
        Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) -
          (2 / 3) * (n : ℝ) ^ (1 + 5 * ε')) := by
  have hn2 : 2 ≤ n := by omega
  let bad : Set (SimpleGraph (Fin n)) := {G : SimpleGraph (Fin n) | ¬ UniversalFor G Δ lam}
  rw [binomialRandom_two_round p₁ pStar hrel bad]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun G₁ : SimpleGraph (Fin n) => G₁ ∈ E_good)]
  rw [add_comm]
  apply add_le_add
  · have hcompl_sum :
        1 - (SimpleGraph.binomialRandom (Fin n) p₁ E_good).toReal =
          ∑ G₁ ∈ Finset.univ.filter (fun G₁ : SimpleGraph (Fin n) => G₁ ∉ E_good),
            bernProb Finset.univ (p₁ : ℝ) (graphEdges G₁) := by
      have hcompl_eq :
          (SimpleGraph.binomialRandom (Fin n) p₁ E_goodᶜ).toReal =
            1 - (SimpleGraph.binomialRandom (Fin n) p₁ E_good).toReal := by
        rw [MeasureTheory.prob_compl_eq_one_sub (measurableSet_simpleGraph E_good),
          ENNReal.toReal_sub_of_le (MeasureTheory.prob_le_one) ENNReal.one_ne_top,
          ENNReal.toReal_one]
      rw [← hcompl_eq, binomialRandom_toReal_eq_sum_filter]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext G₁; simp
    rw [hcompl_sum]
    refine Finset.sum_le_sum fun G₁ _ => ?_
    have hinner_le1 :
        (∑ G₂ ∈ Finset.univ.filter (fun G₂ => G₁ ⊔ G₂ ∈ bad),
          bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂)) ≤ 1 := by
      calc _ ≤ ∑ G₂ : SimpleGraph (Fin n), bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              (fun G₂ _ _ => bernProb_nonneg Finset.univ p₁.2.1 p₁.2.2 (graphEdges G₂))
        _ = 1 := sum_bernProb_graphEdges (p₁ : ℝ)
    have h1 : bernProb Finset.univ (p₁ : ℝ) (graphEdges G₁) *
        (∑ G₂ ∈ Finset.univ.filter (fun G₂ => G₁ ⊔ G₂ ∈ bad),
          bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂)) ≤
        bernProb Finset.univ (p₁ : ℝ) (graphEdges G₁) := by
      simpa [mul_one] using mul_le_mul_of_nonneg_left hinner_le1
        (bernProb_nonneg Finset.univ p₁.2.1 p₁.2.2 (graphEdges G₁))
    convert h1 using 3
    ext G₂; simp
  · set B : ℝ := Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) -
      (2 / 3) * (n : ℝ) ^ (1 + 5 * ε'))
    have hB_nonneg : 0 ≤ B := (Real.exp_pos _).le
    have hgood_inner : ∀ G₁ ∈ Finset.univ.filter (fun G₁ : SimpleGraph (Fin n) => G₁ ∈ E_good),
        (∑ G₂ ∈ Finset.univ.filter (fun G₂ : SimpleGraph (Fin n) => G₁ ⊔ G₂ ∈ bad),
          bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂)) ≤ B := by
      intro G₁ hG₁
      have hG₁_good := hE_good G₁ (Finset.mem_filter.1 hG₁).2
      let 𝒰 : Finset (SimpleGraph (Fin n)) :=
        Finset.univ.filter fun H => MaxDegreeLE H Δ ∧ HasOneDensityLE H lam
      have hsub_union :
          Finset.univ.filter (fun G₂ : SimpleGraph (Fin n) => G₁ ⊔ G₂ ∈ bad) ⊆
            𝒰.biUnion (fun H => Finset.univ.filter fun G₂ : SimpleGraph (Fin n) =>
              ¬ SimpleGraph.IsContained H (G₁ ⊔ G₂)) := by
        intro G₂ hG₂
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, bad, Set.mem_ofPred_eq,
          UniversalFor, not_forall] at hG₂
        rcases hG₂ with ⟨H, hdeg, hdens, hnot⟩
        exact Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨Finset.mem_univ _, hdeg, hdens⟩,
          Finset.mem_filter.2 ⟨Finset.mem_univ _, hnot⟩⟩
      have hbiUnion_le : ∀ (s : Finset (SimpleGraph (Fin n)))
          (t : SimpleGraph (Fin n) → Finset (SimpleGraph (Fin n))),
          ∑ G₂ ∈ s.biUnion t, bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂) ≤
            ∑ H ∈ s, ∑ G₂ ∈ t H, bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂) := by
        intro s t
        induction s using Finset.induction_on with
        | empty => simp
        | @insert a s ha ih =>
          rw [Finset.biUnion_insert, Finset.sum_insert ha, ← Finset.union_sdiff_self_eq_union,
            Finset.sum_union Finset.disjoint_sdiff]
          have hsdiff :
              ∑ G₂ ∈ s.biUnion t \ t a, bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂) ≤
                ∑ G₂ ∈ s.biUnion t, bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂) :=
            Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
              (fun G₂ _ _ => bernProb_nonneg Finset.univ p₁.2.1 p₁.2.2 (graphEdges G₂))
          exact add_le_add le_rfl (hsdiff.trans ih)
      calc (∑ G₂ ∈ Finset.univ.filter (fun G₂ : SimpleGraph (Fin n) => G₁ ⊔ G₂ ∈ bad),
              bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂))
          ≤ ∑ G₂ ∈ 𝒰.biUnion (fun H => Finset.univ.filter fun G₂ : SimpleGraph (Fin n) =>
              ¬ SimpleGraph.IsContained H (G₁ ⊔ G₂)),
              bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_union
              (fun G₂ _ _ => bernProb_nonneg Finset.univ p₁.2.1 p₁.2.2 (graphEdges G₂))
        _ ≤ ∑ H ∈ 𝒰, ∑ G₂ ∈ Finset.univ.filter (fun G₂ : SimpleGraph (Fin n) =>
              ¬ SimpleGraph.IsContained H (G₁ ⊔ G₂)),
              bernProb Finset.univ (p₁ : ℝ) (graphEdges G₂) :=
            hbiUnion_le 𝒰 _
        _ ≤ ∑ _H ∈ 𝒰, Real.exp (-(2 / 3) * (n : ℝ) ^ (1 + 5 * ε')) := by
            refine Finset.sum_le_sum fun H hH => ?_
            rcases (Finset.mem_filter.1 hH).2 with ⟨hdeg, hdens⟩
            exact second_round_per_graph_le hlam hε' hn2 p₁ hp1_pos hp1_lt1 hp1_lower hgap
              hG₁_good hdeg hdens
        _ = (𝒰.card : ℝ) * Real.exp (-(2 / 3) * (n : ℝ) ^ (1 + 5 * ε')) := by simp
        _ ≤ ((Finset.univ.filter (fun H : SimpleGraph (Fin n) => MaxDegreeLE H Δ)).card : ℝ) *
              Real.exp (-(2 / 3) * (n : ℝ) ^ (1 + 5 * ε')) := by
            apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
            have h𝒰_sub : 𝒰 ⊆ Finset.univ.filter (fun H : SimpleGraph (Fin n) => MaxDegreeLE H Δ) := by
              intro H hH
              exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (Finset.mem_filter.1 hH).2.1⟩
            exact_mod_cast Finset.card_le_card h𝒰_sub
        _ ≤ Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ)) *
              Real.exp (-(2 / 3) * (n : ℝ) ^ (1 + 5 * ε')) :=
            mul_le_mul_of_nonneg_right (card_maxDegreeLE_le_exp hn3 hnΔ) (Real.exp_pos _).le
        _ = B := by
            rw [← Real.exp_add]
            congr 1; ring
    refine le_trans (Finset.sum_le_sum fun G₁ hG₁ =>
      mul_le_mul_of_nonneg_left (by
        convert hgood_inner G₁ hG₁ using 2
        ext G₂; simp)
        (bernProb_nonneg Finset.univ p₁.2.1 p₁.2.2 (graphEdges G₁))) ?_
    calc (∑ G₁ ∈ Finset.univ.filter (fun G₁ : SimpleGraph (Fin n) => G₁ ∈ E_good),
            bernProb Finset.univ (p₁ : ℝ) (graphEdges G₁) * B)
        = (∑ G₁ ∈ Finset.univ.filter (fun G₁ : SimpleGraph (Fin n) => G₁ ∈ E_good),
            bernProb Finset.univ (p₁ : ℝ) (graphEdges G₁)) * B :=
          (Finset.sum_mul _ _ _).symm
      _ ≤ 1 * B := by
          apply mul_le_mul_of_nonneg_right _ hB_nonneg
          calc ∑ G₁ ∈ Finset.univ.filter (fun G₁ : SimpleGraph (Fin n) => G₁ ∈ E_good),
                bernProb Finset.univ (p₁ : ℝ) (graphEdges G₁)
              ≤ ∑ G₁ : SimpleGraph (Fin n), bernProb Finset.univ (p₁ : ℝ) (graphEdges G₁) :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
                  (fun G₁ _ _ => bernProb_nonneg Finset.univ p₁.2.1 p₁.2.2 (graphEdges G₁))
            _ = 1 := sum_bernProb_graphEdges (p₁ : ℝ)
      _ = B := one_mul B

end SecondRoundAndUnion

/-! ## Section 5: Main Theorem (`main_target_proof`) -/

/-- Section 5.1 proof of Conjecture 5.1 (`main_target`) conditional on `CMMRCoverWeightLowerBound`. -/
theorem main_target_proof
    (hCMMR : CMMRCoverWeightLowerBound)
    (Δ : ℕ) (hΔ : 2 ≤ Δ) (lam : ℝ) (hlam : 1 ≤ lam) (ε : ℝ) (hε : 0 < ε)
    (p : ℕ → unitInterval)
    (hp : ∀ᶠ (n : ℕ) in Filter.atTop, min (1 : ℝ) ((n : ℝ) ^ (-(1 / lam) + ε)) ≤ (p n : ℝ)) :
    Filter.Tendsto
      (fun n : ℕ =>
        SimpleGraph.binomialRandom (Fin n) (p n)
          {G : SimpleGraph (Fin n) | UniversalFor G Δ lam})
      Filter.atTop (nhds 1) := by
  -- Step 1: Monotone density normalization and exact two-round coupling.
  have hlam_pos : (0 : ℝ) < lam := by linarith
  set ε₀ : ℝ := min ε (1 / (2 * lam))
  have hε₀_pos : 0 < ε₀ := lt_min hε (by positivity)
  have hε₀_le_ε : ε₀ ≤ ε := min_le_left _ _
  have hε₀_le_half : ε₀ ≤ 1 / (2 * lam) := min_le_right _ _
  have hexp_le : -(1 / lam) + ε₀ ≤ -(1 / (2 * lam)) := by
    have : 1 / lam = 2 * (1 / (2 * lam)) := by field_simp
    linarith
  have hexp_neg : -(1 / lam) + ε₀ < 0 :=
    lt_of_le_of_lt hexp_le (neg_lt_zero.2 (by positivity))
  set ε' : ℝ := ε₀ / 10
  have hε'_pos : 0 < ε' := by positivity
  have hε'_le1 : ε' ≤ 1 := by
    have : 1 / (2 * lam) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    dsimp only [ε']
    linarith
  have hpStar_mem : ∀ n : ℕ, (if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0) ∈ unitInterval := by
    intro n
    split_ifs with hn
    · have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
      refine ⟨Real.rpow_nonneg (by positivity) _, ?_⟩
      exact Real.rpow_le_one_of_one_le_of_nonpos hn1.le hexp_neg.le
    · exact ⟨le_rfl, zero_le_one⟩
  let pStar : ℕ → unitInterval := fun n => ⟨if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0, hpStar_mem n⟩
  have hpOne_mem : ∀ n : ℕ, 1 - Real.sqrt (1 - (pStar n : ℝ)) ∈ unitInterval := by
    intro n
    have h0 : 0 ≤ (pStar n : ℝ) := (pStar n).2.1
    have h1 : (pStar n : ℝ) ≤ 1 := (pStar n).2.2
    have hsq1 : Real.sqrt (1 - (pStar n : ℝ)) ≤ 1 := by
      rw [Real.sqrt_le_one]; linarith
    have hsq0 : 0 ≤ Real.sqrt (1 - (pStar n : ℝ)) := Real.sqrt_nonneg _
    exact ⟨by linarith, by linarith⟩
  let pOne : ℕ → unitInterval := fun n => ⟨1 - Real.sqrt (1 - (pStar n : ℝ)), hpOne_mem n⟩
  have hrel : ∀ n : ℕ, (pStar n : ℝ) = 1 - (1 - (pOne n : ℝ)) * (1 - (pOne n : ℝ)) := by
    intro n
    have h1 : 0 ≤ 1 - (pStar n : ℝ) := sub_nonneg.2 (pStar n).2.2
    change (pStar n : ℝ) = 1 - (1 - (1 - Real.sqrt (1 - (pStar n : ℝ)))) *
      (1 - (1 - Real.sqrt (1 - (pStar n : ℝ))))
    ring_nf
    rw [Real.sq_sqrt h1]
    ring
  have hpOne_bounds : ∀ n : ℕ, (pStar n : ℝ) / 2 ≤ (pOne n : ℝ) ∧ (pOne n : ℝ) ≤ (pStar n : ℝ) := by
    intro n
    have hr := hrel n
    have h0 : 0 ≤ (pOne n : ℝ) := (pOne n).2.1
    have h1 : (pOne n : ℝ) ≤ 1 := (pOne n).2.2
    constructor <;> nlinarith
  have hpStar_pos : ∀ n : ℕ, 2 ≤ n → 0 < (pStar n : ℝ) := by
    intro n hn
    change 0 < if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0
    simp only [hn, ↓reduceIte]
    exact Real.rpow_pos_of_pos (by positivity) _
  have hpStar_lt1 : ∀ n : ℕ, 2 ≤ n → (pStar n : ℝ) < 1 := by
    intro n hn
    change (if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0) < 1
    simp only [hn, ↓reduceIte]
    have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 1 < n)
    exact Real.rpow_lt_one_of_one_lt_of_neg hn1 hexp_neg
  have hpOne_pos : ∀ᶠ n : ℕ in Filter.atTop, 0 < (pOne n : ℝ) := by
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    linarith [hpStar_pos n hn, (hpOne_bounds n).1]
  have hpOne_lt1 : ∀ n : ℕ, 2 ≤ n → (pOne n : ℝ) < 1 := by
    intro n hn
    exact lt_of_le_of_lt (hpOne_bounds n).2 (hpStar_lt1 n hn)
  have hpOne_tendsto : Filter.Tendsto (fun n : ℕ => (pOne n : ℝ)) Filter.atTop (nhds 0) := by
    have htop : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 / (2 * lam)))) Filter.atTop (nhds 0) :=
      (tendsto_rpow_neg_atTop (by positivity : (0 : ℝ) < 1 / (2 * lam))).comp tendsto_natCast_atTop_atTop
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds htop
      (Filter.Eventually.of_forall fun n => (pOne n).2.1) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    calc (pOne n : ℝ)
        ≤ (pStar n : ℝ) := (hpOne_bounds n).2
      _ = (n : ℝ) ^ (-(1 / lam) + ε₀) := by simp [pStar, hn]
      _ ≤ (n : ℝ) ^ (-(1 / (2 * lam))) := Real.rpow_le_rpow_of_exponent_le hn1 hexp_le
  have hpStar_le_p : ∀ᶠ n : ℕ in Filter.atTop, (pStar n : ℝ) ≤ (p n : ℝ) := by
    filter_upwards [hp, Filter.eventually_ge_atTop 2] with n hpn hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hle1 : (pStar n : ℝ) ≤ 1 := (pStar n).2.2
    have hle2 : (pStar n : ℝ) ≤ (n : ℝ) ^ (-(1 / lam) + ε) := by
      change (if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0) ≤ _
      simp only [hn, ↓reduceIte]
      exact Real.rpow_le_rpow_of_exponent_le hn1 (by linarith)
    exact (le_min hle1 hle2).trans hpn
  -- Step 2: Apply hCMMR to obtain E_good with Pr_{G₁ ~ G(n, p₁)}(E_good) → 1.
  let m : ℕ → ℝ := fun n => (n : ℝ)
  let δ : ℕ → ℝ := fun n => (n : ℝ) ^ (-ε')
  have hm_ge : ∀ᶠ n : ℕ in Filter.atTop, (n : ℝ) ≤ m n := Filter.Eventually.of_forall fun _ => le_rfl
  have hm_div : Filter.Tendsto (fun n : ℕ => m n / ((n : ℝ) ^ 2)) Filter.atTop (nhds 0) := by
    have hinv : Filter.Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    simp only [m]
    field_simp
  have hδ_nonneg : ∀ᶠ n : ℕ in Filter.atTop, 0 ≤ δ n :=
    Filter.Eventually.of_forall fun n => Real.rpow_nonneg (Nat.cast_nonneg n) _
  have hδ_tendsto : Filter.Tendsto δ Filter.atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hε'_pos).comp tendsto_natCast_atTop_atTop
  let E_good : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n =>
    {G : SimpleGraph (Fin n) |
      ∀ H : SimpleGraph (Fin n),
        InCMMRFamily H Δ (pOne n : ℝ) (m n) ε' →
        ∀ 𝒞 : Finset (Finset (CompleteEdge n)),
          IsCover 𝒞 (fragmentHypergraph H G) →
          δ n * m n ≤ coverWeight ((pOne n : ℝ) / ((n : ℝ) ^ ε') ^ 6) 𝒞}
  have hgood_tendsto :
      Filter.Tendsto (fun n : ℕ => SimpleGraph.binomialRandom (Fin n) (pOne n) (E_good n))
        Filter.atTop (nhds 1) :=
    hCMMR Δ hΔ ε' hε'_pos hε'_le1 pOne hpOne_pos hpOne_tendsto m hm_ge hm_div δ hδ_nonneg hδ_tendsto
  have hgood_toReal_tendsto :
      Filter.Tendsto (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n) (pOne n) (E_good n)).toReal)
        Filter.atTop (nhds 1) := by
    simpa [Function.comp_def] using (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp hgood_tendsto
  -- Step 3: Eventual two-round union bound via `badEvent_toReal_le_union`.
  have hpow_ge2 : ∀ᶠ n : ℕ in Filter.atTop, (2 : ℝ) ≤ (n : ℝ) ^ ε' := by
    have ht : Filter.Tendsto (fun n : ℕ => (n : ℝ) ^ ε') Filter.atTop Filter.atTop :=
      (tendsto_rpow_atTop hε'_pos).comp tendsto_natCast_atTop_atTop
    exact ht.eventually (Filter.eventually_ge_atTop 2)
  have hpolylog := eventually_polylog_le_rpow (c := 2 * ε') (by positivity)
  let badEvent : ∀ n : ℕ, Set (SimpleGraph (Fin n)) := fun n =>
    {G : SimpleGraph (Fin n) | ¬ UniversalFor G Δ lam}
  have hbad_le : ∀ᶠ n : ℕ in Filter.atTop,
      (SimpleGraph.binomialRandom (Fin n) (pStar n) (badEvent n)).toReal ≤
        (1 - (SimpleGraph.binomialRandom (Fin n) (pOne n) (E_good n)).toReal) +
          Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) -
            (2 / 3) * (n : ℝ) ^ (1 + 5 * ε')) := by
    filter_upwards [hpow_ge2, hpolylog, Filter.eventually_ge_atTop (max 3 (Δ + 1))] with n h2 hgap hnmax
    have hn3 : 3 ≤ n := le_trans (le_max_left _ _) hnmax
    have hnΔ : Δ + 1 ≤ n := le_trans (le_max_right _ _) hnmax
    have hn2 : 2 ≤ n := by omega
    have hn0 : (0 : ℝ) < (n : ℝ) := by positivity
    have hp1_pos : 0 < (pOne n : ℝ) := by linarith [hpStar_pos n hn2, (hpOne_bounds n).1]
    have hp1_lower : (n : ℝ) ^ (-(1 / lam) + 9 * ε') ≤ (pOne n : ℝ) := by
      have hsplit : (pStar n : ℝ) = (n : ℝ) ^ ε' * (n : ℝ) ^ (-(1 / lam) + 9 * ε') := by
        change (if 2 ≤ n then (n : ℝ) ^ (-(1 / lam) + ε₀) else 0) = _
        simp only [hn2, ↓reduceIte]
        rw [← Real.rpow_add hn0]
        congr 1; simp only [ε']; ring
      have hhalf : (1 : ℝ) ≤ (n : ℝ) ^ ε' / 2 := by linarith
      calc (n : ℝ) ^ (-(1 / lam) + 9 * ε')
          = 1 * (n : ℝ) ^ (-(1 / lam) + 9 * ε') := (one_mul _).symm
        _ ≤ ((n : ℝ) ^ ε' / 2) * (n : ℝ) ^ (-(1 / lam) + 9 * ε') :=
            mul_le_mul_of_nonneg_right hhalf (Real.rpow_nonneg hn0.le _)
        _ = (pStar n : ℝ) / 2 := by rw [hsplit]; ring
        _ ≤ (pOne n : ℝ) := (hpOne_bounds n).1
    exact badEvent_toReal_le_union hlam hε'_pos hn3 hnΔ (pOne n) (pStar n) (hrel n)
      hp1_pos (hpOne_lt1 n hn2) hp1_lower hgap (E_good n) (fun G₁ hG₁ => hG₁)
  -- Step 4: Conclude Pr_{G ~ G(n, p(n))}(UniversalFor G Δ lam) → 1 in ℝ≥0∞.
  have hrhs_tendsto :
      Filter.Tendsto
        (fun n : ℕ =>
          (1 - (SimpleGraph.binomialRandom (Fin n) (pOne n) (E_good n)).toReal) +
            Real.exp (((Δ : ℝ) + 1) * (n : ℝ) * Real.log (n : ℝ) -
              (2 / 3) * (n : ℝ) ^ (1 + 5 * ε')))
        Filter.atTop (nhds 0) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ => 1 - (SimpleGraph.binomialRandom (Fin n) (pOne n) (E_good n)).toReal)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hgood_toReal_tendsto
    have h2 := tendsto_union_bound_exp (Δ := Δ) (α := 5 * ε') (by positivity)
    simpa using h1.add h2
  have hbad_toReal_tendsto :
      Filter.Tendsto
        (fun n : ℕ => (SimpleGraph.binomialRandom (Fin n) (pStar n) (badEvent n)).toReal)
        Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs_tendsto
      (Filter.Eventually.of_forall fun _ => ENNReal.toReal_nonneg) hbad_le
  have hstar_tendsto :
      Filter.Tendsto
        (fun n : ℕ =>
          SimpleGraph.binomialRandom (Fin n) (pStar n)
            {G : SimpleGraph (Fin n) | UniversalFor G Δ lam})
        Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto
        (fun n : ℕ =>
          ENNReal.ofReal (1 - (SimpleGraph.binomialRandom (Fin n) (pStar n) (badEvent n)).toReal))
        Filter.atTop (nhds 1) := by
      simpa using ENNReal.tendsto_ofReal
        ((tendsto_const_nhds (x := (1 : ℝ))).sub hbad_toReal_tendsto)
    refine h1.congr fun n => ?_
    have hcompl :
        SimpleGraph.binomialRandom (Fin n) (pStar n) (badEvent n) =
          1 - SimpleGraph.binomialRandom (Fin n) (pStar n)
            {G : SimpleGraph (Fin n) | UniversalFor G Δ lam} := by
      change SimpleGraph.binomialRandom (Fin n) (pStar n)
          {G : SimpleGraph (Fin n) | UniversalFor G Δ lam}ᶜ = _
      exact MeasureTheory.prob_compl_eq_one_sub (measurableSet_simpleGraph _)
    have hle1 : SimpleGraph.binomialRandom (Fin n) (pStar n)
        {G : SimpleGraph (Fin n) | UniversalFor G Δ lam} ≤ 1 := MeasureTheory.prob_le_one
    have hne_top : SimpleGraph.binomialRandom (Fin n) (pStar n)
        {G : SimpleGraph (Fin n) | UniversalFor G Δ lam} ≠ ⊤ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hle1
    rw [hcompl, ENNReal.toReal_sub_of_le hle1 ENNReal.one_ne_top, ENNReal.toReal_one,
      sub_sub_cancel, ENNReal.ofReal_toReal hne_top]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hstar_tendsto tendsto_const_nhds ?_
    (Filter.Eventually.of_forall fun _ => MeasureTheory.prob_le_one)
  filter_upwards [hpStar_le_p] with n hle
  exact binomialRandom_mono_of_upward (pStar n) (p n) hle
    {G : SimpleGraph (Fin n) | UniversalFor G Δ lam}
    (fun _ _ hG hU => universalFor_upward hG hU)

end OneDensityUniversality
