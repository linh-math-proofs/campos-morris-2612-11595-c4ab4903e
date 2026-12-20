module

public import Thinning

/-!
# CliffSwitching: Local-Degree Unified Cliff Switching and Uniform Large-Subset $c$-Badness

Formalizes Section 3, Lemmas 3.1 and 3.2:
- Residual top-window families `gRemStar`, `kAStar`, `fTop`, `cCliff`, `fSurvStar`.
- Lemma 3.1 (`unified_cliff_switching_bound`, `fullEdge_cliff_switching_bound`):
  local-degree unified $c$-cliff switching bound (with both global $\binom{|V|}{\le j}$
  and local-degree $\Delta(\mathcal{G}_{\mathrm{rem}})\binom{k_i - 1}{\le j}$ bounds,
  absorbing full-edge routable sets $I = F$ and proper-subset cliffs $I \subsetneq F$)
  and its prefactor-$1$ specialization to full edges $\mathcal{F}_{\mathrm{top}} \cap \mathcal{C}_{\mathrm{cliff}}$.
- Lemma 3.2 (`uniform_c_badness`): every proper subset $J \subsetneq F$ of size $|J| \ge k_{i+1}$
  for $F \in \mathcal{F}_{\mathrm{surv}}^*(A)$ lies in $\mathcal{I}(\mathcal{H}_A)$ and is $c$-bad.
-/

@[expose] public section

namespace OneDensityUniversality

open scoped BigOperators

section CliffDefsAndBounds

variable {α : Type*} [DecidableEq α]

/-- $\mathcal{G}_{\mathrm{rem}, A}^* = \operatorname{Min}\{E \setminus A : E \in \mathcal{G}_{\mathrm{rem}}, (E \setminus A) \cap S_{\mathcal{H}}(A) = \emptyset\}$. -/
def gRemStar (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α)) (A : Finset α) :
    Finset (Finset α) :=
  minFamily ((𝒢_rem.image (· \ A)).filter fun G => Disjoint G (blockedSet V ℋ A))

/-- $\mathcal{K}_A^* = \{F \in \mathcal{H}_A : \exists G \in \mathcal{G}_{\mathrm{rem}, A}^*, F \subseteq G\}$. -/
def kAStar (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α)) (A : Finset α) :
    Finset (Finset α) :=
  (thinRemHyp ℋ A).filter fun F => ∃ G ∈ gRemStar V ℋ 𝒢_rem A, F ⊆ G

/-- $\mathcal{F}_{\mathrm{top}}(A) = \{F \in \mathcal{K}_A^* : |F| > k_{i+1}\}$. -/
def fTop (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α)) (k_next : ℕ) (A : Finset α) :
    Finset (Finset α) :=
  (kAStar V ℋ 𝒢_rem A).filter fun F => k_next < F.card

/-- The Unified Cliff Family $\mathcal{C}_{\mathrm{cliff}}(A)$ absorbing both full-edge
routable sets $I = F \in \mathcal{F}_{\mathrm{top}}(A)$ and proper-subset cliffs $I \subsetneq F$. -/
noncomputable def cCliff (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α))
    (k_next : ℕ) (ρ γ c : ℝ) (A : Finset α) : Finset (Finset α) :=
  open Classical in
  (thinRemVerts V ℋ A).powerset.filter fun I =>
    k_next < I.card ∧
    (∃ F ∈ fTop V ℋ 𝒢_rem k_next A, I ⊆ F) ∧
    hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) I <
      (c * thinNextDensity ρ γ) ^ I.card ∧
    ∃ v ∈ I, (c * thinNextDensity ρ γ) ^ (I.card - 1) ≤
      hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) (I.erase v)

/-- Surviving top-window hyperedges
$\mathcal{F}_{\mathrm{surv}}^*(A) = \{F \in \mathcal{F}_{\mathrm{top}}(A) : \neg\exists I \in \mathcal{C}_{\mathrm{cliff}}(A), I \subseteq F\}$. -/
noncomputable def fSurvStar (V : Finset α) (ℋ 𝒢_rem : Finset (Finset α))
    (k_next : ℕ) (ρ γ c : ℝ) (A : Finset α) : Finset (Finset α) :=
  open Classical in
  (fTop V ℋ 𝒢_rem k_next A).filter fun F =>
    ∀ I ∈ cCliff V ℋ 𝒢_rem k_next ρ γ c A, ¬ I ⊆ F

/-! ## Private Helper Lemmas (Subset-Uniqueness, Conditioning, & Thinning) -/

/-- Any proper subset of a hyperedge in an antichain is an independent set. -/
private lemma ssubset_mem_indepSets_of_antichain
    {V : Finset α} {ℋ : Finset (Finset α)} {F J : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hF : F ∈ ℋ) (hJ : J ⊂ F) :
    J ∈ indepSets V ℋ := by
  rw [mem_indepSets]
  refine ⟨hJ.subset.trans (hℋ.1 F hF).2, fun E hE hEJ => ?_⟩
  have hEF : E = F := hℋ.2 E hE F hF (hEJ.trans hJ.subset)
  subst hEF
  exact hJ.not_subset hEJ

/-- Extract a canonical parent hyperedge `E' ∈ 𝒢_rem` whose residual `E' \ A` lies in
`gRemStar V ℋ 𝒢_rem A` and contains `I`. -/
private lemma exists_parent_of_subset_fTop
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_next : ℕ} {A I : Finset α}
    (hTop : ∃ F ∈ fTop V ℋ 𝒢_rem k_next A, I ⊆ F) :
    ∃ E' ∈ 𝒢_rem, E' \ A ∈ gRemStar V ℋ 𝒢_rem A ∧ I ⊆ E' \ A := by
  rcases hTop with ⟨F, hF, hIF⟩
  have hFkA : F ∈ kAStar V ℋ 𝒢_rem A := (Finset.mem_filter.1 hF).1
  rcases (Finset.mem_filter.1 hFkA).2 with ⟨G, hG, hFG⟩
  have hGmem : G ∈ (𝒢_rem.image (· \ A)).filter fun G => Disjoint G (blockedSet V ℋ A) :=
    minFamily_subset _ hG
  rcases Finset.mem_image.1 (Finset.mem_filter.1 hGmem).1 with ⟨E', hE', rfl⟩
  exact ⟨E', hE', hG, hIF.trans hFG⟩

/-- Step 1 of Lemma 3.1: half-direction of global `(Z_I, T_diff)` subset-uniqueness. -/
private lemma global_pair_subset_of_eq
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)}
    {A₁ I₁ E₁' A₂ I₂ E₂' : Finset α}
    (hG₁ : E₁' \ A₁ ∈ gRemStar V ℋ 𝒢_rem A₁) (hI₁ : I₁ ⊆ E₁' \ A₁)
    (hE₂ : E₂' ∈ 𝒢_rem)
    (hZ : A₁ ∪ I₁ = A₂ ∪ I₂) (hT : E₁' \ I₁ = E₂' \ I₂) :
    I₁ ⊆ I₂ := by
  have hsub : E₂' \ A₁ ⊆ E₁' \ A₁ := by
    intro x hx
    rw [Finset.mem_sdiff] at hx ⊢
    rcases hx with ⟨hxE₂, hxA₁⟩
    by_cases hxI₂ : x ∈ I₂
    · have hxU : x ∈ A₁ ∪ I₁ := hZ ▸ Finset.mem_union_right A₂ hxI₂
      have hxI₁ : x ∈ I₁ := (Finset.mem_union.1 hxU).resolve_left hxA₁
      exact Finset.mem_sdiff.1 (hI₁ hxI₁)
    · have hxT : x ∈ E₁' \ I₁ := hT ▸ Finset.mem_sdiff.2 ⟨hxE₂, hxI₂⟩
      exact ⟨(Finset.mem_sdiff.1 hxT).1, hxA₁⟩
  have hG₁_filt : E₁' \ A₁ ∈ (𝒢_rem.image (· \ A₁)).filter (fun G => Disjoint G (blockedSet V ℋ A₁)) :=
    minFamily_subset _ hG₁
  have hdisj₁ : Disjoint (E₁' \ A₁) (blockedSet V ℋ A₁) := (Finset.mem_filter.1 hG₁_filt).2
  have hG₂_filt : E₂' \ A₁ ∈ (𝒢_rem.image (· \ A₁)).filter (fun G => Disjoint G (blockedSet V ℋ A₁)) :=
    Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hE₂, hdisj₁.mono_left hsub⟩
  have hEq : E₂' \ A₁ = E₁' \ A₁ := (Finset.mem_filter.1 hG₁).2 (E₂' \ A₁) hG₂_filt hsub
  intro x hxI₁
  have hxE₂ : x ∈ E₂' := (Finset.mem_sdiff.1 (hEq.symm ▸ hI₁ hxI₁)).1
  by_contra hxI₂
  have hxT : x ∈ E₁' \ I₁ := hT ▸ Finset.mem_sdiff.2 ⟨hxE₂, hxI₂⟩
  exact (Finset.mem_sdiff.1 hxT).2 hxI₁

/-- Step 1 of Lemma 3.1: global injectivity of `(A, I) ↦ (A ∪ I, E' \ I)`. -/
private lemma global_pair_injective
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)}
    {A₁ I₁ E₁' A₂ I₂ E₂' : Finset α}
    (hE₁ : E₁' ∈ 𝒢_rem) (hG₁ : E₁' \ A₁ ∈ gRemStar V ℋ 𝒢_rem A₁) (hI₁ : I₁ ⊆ E₁' \ A₁)
    (hE₂ : E₂' ∈ 𝒢_rem) (hG₂ : E₂' \ A₂ ∈ gRemStar V ℋ 𝒢_rem A₂) (hI₂ : I₂ ⊆ E₂' \ A₂)
    (hZ : A₁ ∪ I₁ = A₂ ∪ I₂) (hT : E₁' \ I₁ = E₂' \ I₂) :
    A₁ = A₂ ∧ I₁ = I₂ := by
  have hI : I₁ = I₂ :=
    Finset.Subset.antisymm
      (global_pair_subset_of_eq hG₁ hI₁ hE₂ hZ hT)
      (global_pair_subset_of_eq hG₂ hI₂ hE₁ hZ.symm hT.symm)
  have hdisj₁ : Disjoint A₁ I₁ := Finset.disjoint_left.2 fun x hxA hxI =>
    (Finset.mem_sdiff.1 (hI₁ hxI)).2 hxA
  have hdisj₂ : Disjoint A₂ I₂ := Finset.disjoint_left.2 fun x hxA hxI =>
    (Finset.mem_sdiff.1 (hI₂ hxI)).2 hxA
  have hA : A₁ = A₂ := by
    calc A₁ = (A₁ ∪ I₁) \ I₁ := (Finset.union_sdiff_cancel_right hdisj₁).symm
      _ = (A₂ ∪ I₂) \ I₂ := by rw [hZ, hI]
      _ = A₂ := Finset.union_sdiff_cancel_right hdisj₂
  exact ⟨hA, hI⟩

/-- Any hyperedge of `ℋ₀` has zero hard-core marginal probability. -/
private lemma hcMarg_eq_zero_of_mem
    {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {ρ₀ : ℝ} {F : Finset α}
    (hF : F ∈ ℋ₀) :
    hcMarg V₀ ℋ₀ ρ₀ F = 0 := by
  unfold hcMarg
  have hemp : (indepSets V₀ ℋ₀).filter (F ⊆ ·) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro R hR
    rcases Finset.mem_filter.1 hR with ⟨hR_indep, hFR⟩
    exact (mem_indepSets.1 hR_indep).2 F hF hFR
  rw [hemp, Finset.sum_empty]

/-- Monotonicity of `binomLe n j` in `n`. -/
private lemma binomLe_mono_left {n₁ n₂ j : ℕ} (hle : n₁ ≤ n₂) :
    binomLe n₁ j ≤ binomLe n₂ j :=
  Finset.sum_le_sum fun b _ => Nat.choose_le_choose b hle

/-- Conditioned vertex-blocking probability identity for hard-core independent sets containing
`I \ {v}`: `Pr(I \ {v} ⊆ R ∧ v ∈ U(R)) = p_{I \ {v}} - p_I / ρ₀`. -/
private lemma sum_hcProb_blocked_containing
    {V₀ : Finset α} {ℋ₀ : Finset (Finset α)} {ρ₀ : ℝ} {I : Finset α} {v : α}
    (h0 : 0 < ρ₀) (h1 : ρ₀ < 1) (hvV₀ : v ∈ V₀) (hv : v ∈ I) :
    ∑ R ∈ (indepSets V₀ ℋ₀).filter (fun R => I.erase v ⊆ R ∧ v ∈ blockedSet V₀ ℋ₀ R),
      hcProb V₀ ℋ₀ ρ₀ R =
    hcMarg V₀ ℋ₀ ρ₀ (I.erase v) - hcMarg V₀ ℋ₀ ρ₀ I / ρ₀ := by
  let J := I.erase v
  have hvJ : v ∉ J := Finset.notMem_erase v I
  have hInsJ : insert v J = I := Finset.insert_erase hv
  let S := (indepSets V₀ ℋ₀).filter (J ⊆ ·)
  let S₁ := S.filter (fun R => v ∈ R)
  let S₂ := S.filter (fun R => v ∉ R ∧ insert v R ∈ indepSets V₀ ℋ₀)
  let S₃ := S.filter (fun R => v ∉ R ∧ insert v R ∉ indepSets V₀ ℋ₀)
  have hS₁_eq : S₁ = (indepSets V₀ ℋ₀).filter (I ⊆ ·) := by
    ext R
    simp only [S₁, S, Finset.mem_filter, and_assoc]
    constructor
    · rintro ⟨hR, hJR, hvR⟩
      exact ⟨hR, hInsJ ▸ Finset.insert_subset hvR hJR⟩
    · rintro ⟨hR, hIR⟩
      exact ⟨hR, (Finset.erase_subset v I).trans hIR, hIR hv⟩
  have hS₃_eq : S₃ = (indepSets V₀ ℋ₀).filter (fun R => J ⊆ R ∧ v ∈ blockedSet V₀ ℋ₀ R) := by
    ext R
    simp only [S₃, S, blockedSet, Finset.mem_filter, Finset.mem_sdiff, and_assoc]
    exact ⟨fun ⟨hR, hJR, hvR, hnot⟩ => ⟨hR, hJR, hvV₀, hvR, hnot⟩,
      fun ⟨hR, hJR, _, hvR, hnot⟩ => ⟨hR, hJR, hvR, hnot⟩⟩
  have hsum_part : ∑ R ∈ S, hcProb V₀ ℋ₀ ρ₀ R =
      (∑ R ∈ S₁, hcProb V₀ ℋ₀ ρ₀ R) + (∑ R ∈ S₂, hcProb V₀ ℋ₀ ρ₀ R) +
      (∑ R ∈ S₃, hcProb V₀ ℋ₀ ρ₀ R) := by
    have hsplit1 : ∑ R ∈ S, hcProb V₀ ℋ₀ ρ₀ R =
        (∑ R ∈ S₁, hcProb V₀ ℋ₀ ρ₀ R) + ∑ R ∈ S.filter (fun R => v ∉ R), hcProb V₀ ℋ₀ ρ₀ R :=
      (Finset.sum_filter_add_sum_filter_not S (fun R => v ∈ R) (hcProb V₀ ℋ₀ ρ₀)).symm
    have hsplit2 : ∑ R ∈ S.filter (fun R => v ∉ R), hcProb V₀ ℋ₀ ρ₀ R =
        (∑ R ∈ S₂, hcProb V₀ ℋ₀ ρ₀ R) + (∑ R ∈ S₃, hcProb V₀ ℋ₀ ρ₀ R) := by
      have h := (Finset.sum_filter_add_sum_filter_not (S.filter (fun R => v ∉ R))
        (fun R => insert v R ∈ indepSets V₀ ℋ₀) (hcProb V₀ ℋ₀ ρ₀)).symm
      simpa only [S₂, S₃, Finset.filter_filter] using h
    linarith [hsplit1, hsplit2]
  have hS₁_val : ∑ R ∈ S₁, hcProb V₀ ℋ₀ ρ₀ R = hcMarg V₀ ℋ₀ ρ₀ I := by
    rw [hS₁_eq]; rfl
  have hS₂_val : activity ρ₀ * ∑ R ∈ S₂, hcProb V₀ ℋ₀ ρ₀ R = hcMarg V₀ ℋ₀ ρ₀ I := by
    rw [Finset.mul_sum, ← hS₁_val]
    refine Finset.sum_bij (fun R _ => insert v R) ?_ ?_ ?_ ?_
    · intro R hR
      rcases Finset.mem_filter.1 hR with ⟨hRS, _, hins⟩
      exact Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hins,
        (Finset.mem_filter.1 hRS).2.trans (Finset.subset_insert v R)⟩, Finset.mem_insert_self v R⟩
    · intro R₁ hR₁ R₂ hR₂ heq
      have hv1 : v ∉ R₁ := (Finset.mem_filter.1 hR₁).2.1
      have hv2 : v ∉ R₂ := (Finset.mem_filter.1 hR₂).2.1
      have := congrArg (fun t => t.erase v) heq
      simpa [Finset.erase_insert hv1, Finset.erase_insert hv2] using this
    · intro R' hR'
      rcases Finset.mem_filter.1 hR' with ⟨hR'S, hvR'⟩
      rcases Finset.mem_filter.1 hR'S with ⟨hR'_indep, hJR'⟩
      refine ⟨R'.erase v, Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨?_, ?_⟩,
        Finset.notMem_erase v R', ?_⟩, Finset.insert_erase hvR'⟩
      · exact indepSets_downward hR'_indep (Finset.erase_subset v R')
      · exact Finset.subset_erase.2 ⟨hJR', hvJ⟩
      · rwa [Finset.insert_erase hvR']
    · intro R hR
      rcases Finset.mem_filter.1 hR with ⟨hRS, hvR, hins⟩
      have hR_indep : R ∈ indepSets V₀ ℋ₀ := (Finset.mem_filter.1 hRS).1
      simp only [hcProb, hR_indep, hins, ↓reduceIte, Finset.card_insert_of_notMem hvR, pow_succ]
      ring
  have hact_ne : activity ρ₀ ≠ 0 := (activity_pos h0 h1).ne'
  have hρ_ne : ρ₀ ≠ 0 := h0.ne'
  have h1ρ_ne : 1 - ρ₀ ≠ 0 := (sub_pos.2 h1).ne'
  have hS₂_eq : ∑ R ∈ S₂, hcProb V₀ ℋ₀ ρ₀ R = hcMarg V₀ ℋ₀ ρ₀ I * ((1 - ρ₀) / ρ₀) := by
    have hdiv : ∑ R ∈ S₂, hcProb V₀ ℋ₀ ρ₀ R = hcMarg V₀ ℋ₀ ρ₀ I / activity ρ₀ :=
      eq_div_of_mul_eq hact_ne (by rw [mul_comm]; exact hS₂_val)
    rw [hdiv, activity]
    field_simp [hρ_ne, h1ρ_ne]
  have hS_val : ∑ R ∈ S, hcProb V₀ ℋ₀ ρ₀ R = hcMarg V₀ ℋ₀ ρ₀ J := rfl
  rw [← hS₃_eq]
  have hcomb : hcMarg V₀ ℋ₀ ρ₀ I + hcMarg V₀ ℋ₀ ρ₀ I * ((1 - ρ₀) / ρ₀) =
      hcMarg V₀ ℋ₀ ρ₀ I / ρ₀ := by
    field_simp [hρ_ne]
    ring
  linarith [hsum_part, hS_val, hS₁_val, hS₂_eq, hcomb]

/-- Joint thinning weight of independent sets `Y* ⊇ A*` blocking vertex `v`. -/
private noncomputable def cliffWeight (V : Finset α) (ℋ : Finset (Finset α))
    (ρ γ : ℝ) (Astar : Finset α) (v : α) : ℝ :=
  ∑ Ystar ∈ (indepSets V ℋ).filter (fun Ystar => Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar),
    hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)

private lemma cliffWeight_nonneg {V : Finset α} {ℋ : Finset (Finset α)} {ρ γ : ℝ}
    (hℋ : IsHypergraphOn V ℋ) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (Astar : Finset α) (v : α) :
    0 ≤ cliffWeight V ℋ ρ γ Astar v :=
  Finset.sum_nonneg fun Ystar _ =>
    mul_nonneg (mul_nonneg (hcProb_nonneg hℋ hρ0 hρ1 Ystar) (pow_nonneg hγ0.le _))
      (pow_nonneg (sub_pos.2 hγ1).le _)

/-- Summing `cliffWeight V ℋ ρ γ Astar v` over all `A* ∈ indepSets V ℋ` and `v ∈ V` recovers
`expectedBlocked V ℋ ρ`. -/
private lemma sum_cliffWeight_eq_expectedBlocked (V : Finset α) (ℋ : Finset (Finset α)) (ρ γ : ℝ) :
    ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V, cliffWeight V ℋ ρ γ Astar v = expectedBlocked V ℋ ρ := by
  simp only [cliffWeight]
  have h1 : ∀ Astar ∈ indepSets V ℋ, ∀ v ∈ V,
      (∑ Ystar ∈ (indepSets V ℋ).filter (fun Ystar => Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar),
        hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)) =
      ∑ Ystar ∈ indepSets V ℋ,
        if Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar then
          hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
        else 0 := fun _ _ _ _ => Finset.sum_filter _ _
  calc ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V,
        ∑ Ystar ∈ (indepSets V ℋ).filter (fun Ystar => Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar),
          hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
      = ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V, ∑ Ystar ∈ indepSets V ℋ,
          if Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar then
            hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
          else 0 :=
        Finset.sum_congr rfl fun Astar hA => Finset.sum_congr rfl fun v hv => h1 Astar hA v hv
    _ = ∑ Astar ∈ indepSets V ℋ, ∑ Ystar ∈ indepSets V ℋ, ∑ v ∈ V,
          if Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar then
            hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
          else 0 :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ Ystar ∈ indepSets V ℋ, ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V,
          if Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar then
            hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
          else 0 := Finset.sum_comm
    _ = ∑ Ystar ∈ indepSets V ℋ, hcProb V ℋ ρ Ystar * (blockedSet V ℋ Ystar).card := by
        refine Finset.sum_congr rfl fun Ystar hYstar => ?_
        have hinner_v : ∀ Astar ∈ indepSets V ℋ,
            (∑ v ∈ V, if Astar ⊆ Ystar ∧ v ∈ blockedSet V ℋ Ystar then
              hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)
            else 0) =
            if Astar ⊆ Ystar then
              (hcProb V ℋ ρ Ystar * (blockedSet V ℋ Ystar).card) * bernProb Ystar γ Astar
            else 0 := by
          intro Astar _
          by_cases hsub : Astar ⊆ Ystar
          · simp only [hsub, true_and, ↓reduceIte, bernProb, ← Finset.sum_filter]
            have hfilt : V.filter (· ∈ blockedSet V ℋ Ystar) = blockedSet V ℋ Ystar := by
              ext v
              simp only [Finset.mem_filter, and_iff_right_iff_imp]
              exact fun hv => blockedSet_subset V ℋ Ystar hv
            rw [hfilt, Finset.sum_const, nsmul_eq_mul]
            ring
          · simp [hsub]
        rw [Finset.sum_congr rfl hinner_v, ← Finset.sum_filter]
        have hfiltA : (indepSets V ℋ).filter (· ⊆ Ystar) = Ystar.powerset := by
          ext Astar
          simp only [Finset.mem_filter, Finset.mem_powerset]
          exact ⟨fun h => h.2, fun h => ⟨indepSets_downward hYstar h, h⟩⟩
        rw [hfiltA, ← Finset.mul_sum, sum_bernProb Ystar γ, mul_one]
    _ = expectedBlocked V ℋ ρ := rfl

/-- Pointwise switching inequality for a single unified $c$-cliff `(A, I)` with
chosen witness `v ∈ I` and conditioned blocking lower bound parameter `θ > 0`. -/
private lemma cliff_pointwise_bound
    {V : Finset α} {ℋ : Finset (Finset α)} {m : ℕ} {ρ γ c q θ : ℝ}
    {A I : Finset α} {v : α}
    (hℋ : IsAntichainOn V ℋ) (hm1 : 1 ≤ m)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc0 : 0 < c) (hq : 0 < q) (hθ0 : 0 < θ)
    (hA : A ∈ indepSets V ℋ)
    (hIVA : I ⊆ thinRemVerts V ℋ A)
    (hIcard : I.card = m) (hvI : v ∈ I)
    (hblk_diff : θ * (c * thinNextDensity ρ γ) ^ (m - 1) ≤
      hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) (I.erase v) -
      hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) I /
        thinNextDensity ρ γ) :
    thinLaw V ℋ ρ γ A * q ^ m ≤
      ((1 / θ) * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q) *
        cliffWeight V ℋ ρ γ (A ∪ I.erase v) v := by
  set ρ' := thinNextDensity ρ γ
  set K := (1 / θ) * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q
  set J := I.erase v
  set Astar := A ∪ J
  have h1γρ : 0 < 1 - γ * ρ := by nlinarith
  have h1γ : 0 < 1 - γ := sub_pos.2 hγ1
  have hρ'0 : 0 < ρ' := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  have hρ'1 : ρ' < 1 := thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1
  have hK0 : 0 ≤ K := by positivity
  have hJcard : J.card = m - 1 := by rw [Finset.card_erase_of_mem hvI, hIcard]
  have hdisjAJ : Disjoint A J := Finset.disjoint_left.2 fun x hxA hxJ =>
    (Finset.mem_sdiff.1 (hIVA (Finset.erase_subset _ _ hxJ))).2 (Finset.mem_union_left _ hxA)
  -- Step A: lower bound the conditioned blocking probability in `ℋ_A`.
  have hblk_id := sum_hcProb_blocked_containing (ℋ₀ := thinRemHyp ℋ A) hρ'0 hρ'1 (hIVA hvI) hvI
  have hblk_ge : θ * (c * ρ') ^ (m - 1) ≤
      ∑ R ∈ (indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A)).filter
          (fun R => J ⊆ R ∧ v ∈ blockedSet (thinRemVerts V ℋ A) (thinRemHyp ℋ A) R),
        hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ρ' R := by
    rw [hblk_id]
    exact hblk_diff
  -- Step B: rewrite the sum via `thin_joint_factorization` and map `R ↦ A ∪ R` into `cliffWeight`.
  let Rset := (indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A)).filter
    (fun R => J ⊆ R ∧ v ∈ blockedSet (thinRemVerts V ℋ A) (thinRemHyp ℋ A) R)
  have hsum_le : thinLaw V ℋ ρ γ A *
      (∑ R ∈ Rset, hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ρ' R) ≤
      ((1 - γ) / γ) ^ (m - 1) * cliffWeight V ℋ ρ γ Astar v := by
    rw [Finset.mul_sum]
    have hterm : ∀ R ∈ Rset,
        thinLaw V ℋ ρ γ A * hcProb (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ρ' R =
        ((1 - γ) / γ) ^ (m - 1) *
          (hcProb V ℋ ρ (A ∪ R) * γ ^ Astar.card * (1 - γ) ^ ((A ∪ R).card - Astar.card)) := by
      intro R hR
      rcases Finset.mem_filter.1 hR with ⟨hRindep, hJR, _⟩
      have hdisjAR : Disjoint A R := Finset.disjoint_left.2 fun x hxA hxR =>
        (Finset.mem_sdiff.1 ((mem_indepSets.1 hRindep).1 hxR)).2 (Finset.mem_union_left _ hxA)
      have hfact := thin_joint_factorization hℋ hρ0 hρ1 hγ0 hγ1 hA hRindep
      have hcardAR : (A ∪ R).card = A.card + R.card := Finset.card_union_of_disjoint hdisjAR
      have hcardAstar : Astar.card = A.card + (m - 1) := by
        rw [Finset.card_union_of_disjoint hdisjAJ, hJcard]
      have hJleR : m - 1 ≤ R.card := hJcard ▸ Finset.card_le_card hJR
      have hsub_eq : (A ∪ R).card - Astar.card = R.card - (m - 1) := by omega
      have hpow_split : (1 - γ) ^ R.card = (1 - γ) ^ (m - 1) * (1 - γ) ^ (R.card - (m - 1)) := by
        rw [← pow_add, Nat.add_sub_of_le hJleR]
      rw [← hfact, hsub_eq, hcardAstar, hpow_split, pow_add, div_pow]
      field_simp [hγ0.ne']
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hinjR : Set.InjOn (fun R => A ∪ R) Rset := by
      intro R₁ hR₁ R₂ hR₂ heq
      dsimp only at heq
      have hdisj₁ : Disjoint A R₁ := Finset.disjoint_left.2 fun x hxA hxR =>
        (Finset.mem_sdiff.1 ((mem_indepSets.1 (Finset.mem_filter.1 hR₁).1).1 hxR)).2
          (Finset.mem_union_left _ hxA)
      have hdisj₂ : Disjoint A R₂ := Finset.disjoint_left.2 fun x hxA hxR =>
        (Finset.mem_sdiff.1 ((mem_indepSets.1 (Finset.mem_filter.1 hR₂).1).1 hxR)).2
          (Finset.mem_union_left _ hxA)
      calc R₁ = (A ∪ R₁) \ A := (Finset.union_sdiff_cancel_left hdisj₁).symm
        _ = (A ∪ R₂) \ A := by rw [heq]
        _ = R₂ := Finset.union_sdiff_cancel_left hdisj₂
    rw [← Finset.sum_image (f := fun Ystar =>
      hcProb V ℋ ρ Ystar * γ ^ Astar.card * (1 - γ) ^ (Ystar.card - Astar.card)) hinjR]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
    · intro Ystar hYstar
      rcases Finset.mem_image.1 hYstar with ⟨R, hR, rfl⟩
      rcases Finset.mem_filter.1 hR with ⟨hRindep, hJR, hvBlkR⟩
      have hdisjAR : Disjoint A R := Finset.disjoint_left.2 fun x hxA hxR =>
        (Finset.mem_sdiff.1 ((mem_indepSets.1 hRindep).1 hxR)).2 (Finset.mem_union_left _ hxA)
      refine Finset.mem_filter.2 ⟨(indepSets_thin_iff hℋ hA hdisjAR).2 hRindep,
        Finset.union_subset_union_right hJR, ?_⟩
      rw [(blockedSet_thin_decomp hℋ hA hRindep).2]
      exact Finset.mem_union_right _ hvBlkR
    · intro Ystar _ _
      exact mul_nonneg (mul_nonneg (hcProb_nonneg hℋ.1 hρ0 hρ1 Ystar) (pow_nonneg hγ0.le _))
        (pow_nonneg h1γ.le _)
  have hlaw_nonneg : 0 ≤ thinLaw V ℋ ρ γ A := thinLaw_nonneg hℋ.1 hρ0 hρ1 hγ0 hγ1 A
  have hcomb : thinLaw V ℋ ρ γ A * (θ * (c * ρ') ^ (m - 1)) ≤
      ((1 - γ) / γ) ^ (m - 1) * cliffWeight V ℋ ρ γ Astar v :=
    (mul_le_mul_of_nonneg_left hblk_ge hlaw_nonneg).trans hsum_le
  -- Step C: combine the algebra factor.
  have hfac : K * (θ * (c * ρ') ^ (m - 1)) = q ^ m * ((1 - γ) / γ) ^ (m - 1) := by
    have hbase : ((1 - γ * ρ) / (c * γ * (ρ / q))) * (c * ρ') = q * ((1 - γ) / γ) := by
      simp only [ρ', thinNextDensity]
      field_simp [h1γρ.ne', h1γ.ne', hc0.ne', hγ0.ne', hρ0.ne', hq.ne']
    calc K * (θ * (c * ρ') ^ (m - 1))
        = (((1 - γ * ρ) / (c * γ * (ρ / q))) * (c * ρ')) ^ (m - 1) * q := by
          simp only [K, mul_pow]
          field_simp [hθ0.ne']
      _ = (q * ((1 - γ) / γ)) ^ (m - 1) * q := by rw [hbase]
      _ = (q ^ (m - 1) * q) * ((1 - γ) / γ) ^ (m - 1) := by rw [mul_pow]; ring
      _ = q ^ m * ((1 - γ) / γ) ^ (m - 1) := by rw [← pow_succ, Nat.sub_add_cancel hm1]
  have hpow_pos : 0 < ((1 - γ) / γ) ^ (m - 1) := by positivity
  have hmul : (thinLaw V ℋ ρ γ A * q ^ m) * ((1 - γ) / γ) ^ (m - 1) ≤
      (K * cliffWeight V ℋ ρ γ Astar v) * ((1 - γ) / γ) ^ (m - 1) := by
    have h1 : (thinLaw V ℋ ρ γ A * q ^ m) * ((1 - γ) / γ) ^ (m - 1) =
        (thinLaw V ℋ ρ γ A * (θ * (c * ρ') ^ (m - 1))) * K := by
      calc (thinLaw V ℋ ρ γ A * q ^ m) * ((1 - γ) / γ) ^ (m - 1)
          = thinLaw V ℋ ρ γ A * (q ^ m * ((1 - γ) / γ) ^ (m - 1)) := by ring
        _ = thinLaw V ℋ ρ γ A * (K * (θ * (c * ρ') ^ (m - 1))) := by rw [hfac]
        _ = (thinLaw V ℋ ρ γ A * (θ * (c * ρ') ^ (m - 1))) * K := by ring
    rw [h1]
    calc (thinLaw V ℋ ρ γ A * (θ * (c * ρ') ^ (m - 1))) * K
        ≤ (((1 - γ) / γ) ^ (m - 1) * cliffWeight V ℋ ρ γ Astar v) * K :=
          mul_le_mul_of_nonneg_right hcomb hK0
      _ = (K * cliffWeight V ℋ ρ γ Astar v) * ((1 - γ) / γ) ^ (m - 1) := by ring
  exact le_of_mul_le_mul_right hmul hpow_pos

/-- Shared fiberwise local-degree cliff-switching core parameterized by subfamily `𝒞 ⊆ cCliff`
and conditioned blocking lower-bound factor `θ > 0`. -/
private lemma cliff_switching_core
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_cur k_next j : ℕ}
    {ρ γ c q θ : ℝ} {𝒞 : Finset α → Finset (Finset α)}
    (hℋ : IsAntichainOn V ℋ) (h𝒢sub : 𝒢_rem ⊆ ℋ)
    (hrank : ∀ E ∈ 𝒢_rem, E.card ≤ k_cur)
    (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur)
    (hj : j ≤ k_cur - k_next - 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc0 : 0 < c) (hq : 0 < q) (hθ0 : 0 < θ)
    (h𝒞_sub : ∀ A ∈ indepSets V ℋ, 𝒞 A ⊆ cCliff V ℋ 𝒢_rem k_next ρ γ c A)
    (h𝒞_blk : ∀ A ∈ indepSets V ℋ, ∀ I ∈ 𝒞 A, ∀ v ∈ I,
      (c * thinNextDensity ρ γ) ^ (I.card - 1) ≤
        hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) (I.erase v) →
      θ * (c * thinNextDensity ρ γ) ^ (I.card - 1) ≤
        hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) (I.erase v) -
        hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) I /
          thinNextDensity ρ γ) :
    ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
      coverWeight q ((𝒞 A).filter fun I => I.card = k_cur - j) ≤
    (1 / θ) *
      min (binomLe V.card j : ℝ) ((maxDeg 𝒢_rem : ℝ) * (binomLe (k_cur - 1) j : ℝ)) *
      ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1) * q *
      expectedBlocked V ℋ ρ := by
  classical
  set m := k_cur - j
  set ρ' := thinNextDensity ρ γ
  set K := (1 / θ) * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q
  set B := min (binomLe V.card j : ℝ) ((maxDeg 𝒢_rem : ℝ) * (binomLe (k_cur - 1) j : ℝ))
  have hm1 : 1 ≤ m := by omega
  have h1γρ : 0 < 1 - γ * ρ := by nlinarith
  have hK0 : 0 ≤ K := by positivity
  have hB0 : 0 ≤ B := le_min (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  let dom : Finset (Σ _ : Finset α, Finset α) :=
    (indepSets V ℋ).sigma fun A => (𝒞 A).filter fun I => I.card = m
  have hpick : ∀ p ∈ dom,
      ∃ (v : α) (E' : Finset α),
        v ∈ p.2 ∧
        (c * ρ') ^ (m - 1) ≤ hcMarg (thinRemVerts V ℋ p.1) (thinRemHyp ℋ p.1) ρ' (p.2.erase v) ∧
        E' ∈ 𝒢_rem ∧ E' \ p.1 ∈ gRemStar V ℋ 𝒢_rem p.1 ∧ p.2 ⊆ E' \ p.1 := by
    intro p hp
    rcases Finset.mem_sigma.1 hp with ⟨hA, hIfilt⟩
    rcases Finset.mem_filter.1 hIfilt with ⟨hI𝒞, hIcard⟩
    have hIcliff := h𝒞_sub p.1 hA hI𝒞
    rcases Finset.mem_filter.1 hIcliff with ⟨_, _, hItop, _, ⟨v, hvI, hv_ge⟩⟩
    rcases exists_parent_of_subset_fTop hItop with ⟨E', hE', hG, hsub⟩
    exact ⟨v, E', hvI, hIcard ▸ hv_ge, hE', hG, hsub⟩
  have hLHS : ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
      coverWeight q ((𝒞 A).filter fun I => I.card = m) =
      ∑ p ∈ dom, thinLaw V ℋ ρ γ p.1 * q ^ m := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun A _ => ?_
    unfold coverWeight
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI => ?_
    rw [(Finset.mem_filter.1 hI).2]
  by_cases hdom : dom.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.1 hdom] at hLHS
    rw [hLHS, Finset.sum_empty]
    have hexp_nonneg : 0 ≤ expectedBlocked V ℋ ρ := expectedBlocked_nonneg hℋ.1 hρ0 hρ1
    have hRHS_nonneg : 0 ≤ K * B * expectedBlocked V ℋ ρ :=
      mul_nonneg (mul_nonneg hK0 hB0) hexp_nonneg
    have hEq : (1 / θ) * B * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q *
        expectedBlocked V ℋ ρ = K * B * expectedBlocked V ℋ ρ := by
      simp only [K]; ring
    linarith
  have : Nonempty α := ⟨(hpick hdom.choose hdom.choose_spec).choose⟩
  let vOf (p : Σ _ : Finset α, Finset α) : α :=
    if h : p ∈ dom then (hpick p h).choose else Classical.arbitrary α
  let EOf (p : Σ _ : Finset α, Finset α) : Finset α :=
    if h : p ∈ dom then (hpick p h).choose_spec.choose else ∅
  let φ₁ (p : Σ _ : Finset α, Finset α) : Finset α × α :=
    (p.1 ∪ p.2.erase (vOf p), vOf p)
  have hφ₁_mem : ∀ p ∈ dom, φ₁ p ∈ (indepSets V ℋ) ×ˢ V := by
    intro p hp
    have hspec := (hpick p hp).choose_spec.choose_spec
    have hv_eq : vOf p = (hpick p hp).choose := by simp only [vOf, hp, ↓reduceDIte]
    rcases hspec with ⟨hvI, _, _, _, _⟩
    rw [← hv_eq] at hvI
    rcases Finset.mem_sigma.1 hp with ⟨hA, hIfilt⟩
    have hI𝒞 : p.2 ∈ 𝒞 p.1 := (Finset.mem_filter.1 hIfilt).1
    have hIcliff := h𝒞_sub p.1 hA hI𝒞
    rcases Finset.mem_filter.1 hIcliff with ⟨hIpow, _, ⟨F, hFtop, hIF⟩, _, _⟩
    have hIVA : p.2 ⊆ thinRemVerts V ℋ p.1 := Finset.mem_powerset.1 hIpow
    have hFhyp : F ∈ thinRemHyp ℋ p.1 := (Finset.mem_filter.1 (Finset.mem_filter.1 hFtop).1).1
    have hℋA : IsAntichainOn (thinRemVerts V ℋ p.1) (thinRemHyp ℋ p.1) :=
      thinRemHyp_isAntichainOn hℋ hA
    have hJssubF : p.2.erase (vOf p) ⊂ F :=
      Finset.ssubset_of_ssubset_of_subset (Finset.erase_ssubset hvI) hIF
    have hJindep : p.2.erase (vOf p) ∈ indepSets (thinRemVerts V ℋ p.1) (thinRemHyp ℋ p.1) :=
      ssubset_mem_indepSets_of_antichain hℋA hFhyp hJssubF
    have hdisjAJ : Disjoint p.1 (p.2.erase (vOf p)) := Finset.disjoint_left.2 fun x hxA hxJ =>
      (Finset.mem_sdiff.1 (hIVA (Finset.erase_subset _ _ hxJ))).2 (Finset.mem_union_left _ hxA)
    have hAstar : p.1 ∪ p.2.erase (vOf p) ∈ indepSets V ℋ :=
      (indepSets_thin_iff hℋ hA hdisjAJ).2 hJindep
    have hvV : vOf p ∈ V := (Finset.mem_sdiff.1 (hIVA hvI)).1
    exact Finset.mem_product.2 ⟨hAstar, hvV⟩
  have hfiber_bound : ∀ av ∈ (indepSets V ℋ) ×ˢ V,
      ∑ p ∈ dom.filter (fun p => φ₁ p = av), thinLaw V ℋ ρ γ p.1 * q ^ m ≤
      B * (K * cliffWeight V ℋ ρ γ av.1 av.2) := by
    intro av _
    let fib := dom.filter (fun p => φ₁ p = av)
    -- Pointwise bound on the fiber.
    have hpt : ∀ p ∈ fib, thinLaw V ℋ ρ γ p.1 * q ^ m ≤ K * cliffWeight V ℋ ρ γ av.1 av.2 := by
      intro p hp
      rcases Finset.mem_filter.1 hp with ⟨hpdom, hφeq⟩
      have hspec := (hpick p hpdom).choose_spec.choose_spec
      have hv_eq : vOf p = (hpick p hpdom).choose := by simp only [vOf, hpdom, ↓reduceDIte]
      rcases hspec with ⟨hvI, hv_ge, _, _, _⟩
      rw [← hv_eq] at hvI hv_ge
      rcases Finset.mem_sigma.1 hpdom with ⟨hA, hIfilt⟩
      rcases Finset.mem_filter.1 hIfilt with ⟨hI𝒞, hIcard⟩
      have hIVA : p.2 ⊆ thinRemVerts V ℋ p.1 :=
        Finset.mem_powerset.1 (Finset.mem_filter.1 (h𝒞_sub p.1 hA hI𝒞)).1
      have hblk_diff := h𝒞_blk p.1 hA p.2 hI𝒞 (vOf p) hvI (hIcard.symm ▸ hv_ge)
      rw [hIcard] at hblk_diff
      have hbound := cliff_pointwise_bound hℋ hm1 hρ0 hρ1 hγ0 hγ1 hc0 hq hθ0 hA hIVA hIcard hvI hblk_diff
      have hAstar_eq : p.1 ∪ p.2.erase (vOf p) = av.1 := congrArg Prod.fst hφeq
      have hv_av : vOf p = av.2 := congrArg Prod.snd hφeq
      rwa [hAstar_eq, hv_av] at hbound
    -- Cardinality bound on the fiber via `p ↦ EOf p \ p.2`.
    let ψ (p : Σ _ : Finset α, Finset α) : Finset α := EOf p \ p.2
    have hψ_inj : Set.InjOn ψ fib := by
      intro p₁ hp₁ p₂ hp₂ heq
      rcases Finset.mem_filter.1 (Finset.mem_coe.1 hp₁) with ⟨hp₁dom, hφ₁eq⟩
      rcases Finset.mem_filter.1 (Finset.mem_coe.1 hp₂) with ⟨hp₂dom, hφ₂eq⟩
      have hspec₁ := (hpick p₁ hp₁dom).choose_spec.choose_spec
      have hspec₂ := (hpick p₂ hp₂dom).choose_spec.choose_spec
      have hv₁ : vOf p₁ = (hpick p₁ hp₁dom).choose := by simp only [vOf, hp₁dom, ↓reduceDIte]
      have hE₁ : EOf p₁ = (hpick p₁ hp₁dom).choose_spec.choose := by simp only [EOf, hp₁dom, ↓reduceDIte]
      have hv₂ : vOf p₂ = (hpick p₂ hp₂dom).choose := by simp only [vOf, hp₂dom, ↓reduceDIte]
      have hE₂ : EOf p₂ = (hpick p₂ hp₂dom).choose_spec.choose := by simp only [EOf, hp₂dom, ↓reduceDIte]
      rcases hspec₁ with ⟨hvI₁, _, hE₁', hG₁, hsub₁⟩
      rcases hspec₂ with ⟨hvI₂, _, hE₂', hG₂, hsub₂⟩
      rw [← hv₁] at hvI₁; rw [← hE₁] at hE₁' hG₁ hsub₁
      rw [← hv₂] at hvI₂; rw [← hE₂] at hE₂' hG₂ hsub₂
      have hφeq : φ₁ p₁ = φ₁ p₂ := hφ₁eq.trans hφ₂eq.symm
      have hAstar_eq : p₁.1 ∪ p₁.2.erase (vOf p₁) = p₂.1 ∪ p₂.2.erase (vOf p₂) :=
        congrArg Prod.fst hφeq
      have hv_eq : vOf p₁ = vOf p₂ := congrArg Prod.snd hφeq
      have hZ : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := by
        calc p₁.1 ∪ p₁.2 = insert (vOf p₁) (p₁.1 ∪ p₁.2.erase (vOf p₁)) := by
              rw [← Finset.union_insert, Finset.insert_erase hvI₁]
          _ = insert (vOf p₂) (p₂.1 ∪ p₂.2.erase (vOf p₂)) := by rw [hAstar_eq, hv_eq]
          _ = p₂.1 ∪ p₂.2 := by rw [← Finset.union_insert, Finset.insert_erase hvI₂]
      rcases global_pair_injective hE₁' hG₁ hsub₁ hE₂' hG₂ hsub₂ hZ heq with ⟨hAeq, hIeq⟩
      cases p₁; cases p₂; simp only at hAeq hIeq; subst hAeq; subst hIeq; rfl
    have hcard_eq : fib.card = (fib.image ψ).card := (Finset.card_image_of_injOn hψ_inj).symm
    have hfib_global : fib.card ≤ binomLe V.card j := by
      rw [hcard_eq, ← card_powerset_filter_le V j]
      refine Finset.card_le_card fun T hT => ?_
      rcases Finset.mem_image.1 hT with ⟨p, hp, rfl⟩
      rcases Finset.mem_filter.1 hp with ⟨hpdom, _⟩
      have hspec := (hpick p hpdom).choose_spec.choose_spec
      have hE_eq : EOf p = (hpick p hpdom).choose_spec.choose := by simp only [EOf, hpdom, ↓reduceDIte]
      rcases hspec with ⟨_, _, hE', _, hIsub⟩
      rw [← hE_eq] at hE' hIsub
      have hIcard : p.2.card = m := (Finset.mem_filter.1 (Finset.mem_sigma.1 hpdom).2).2
      have hIsubE : p.2 ⊆ EOf p := hIsub.trans Finset.sdiff_subset
      have hEV : EOf p ⊆ V := (hℋ.1 (EOf p) (h𝒢sub hE')).2
      have hEcard : (EOf p).card ≤ k_cur := hrank (EOf p) hE'
      have hTcard : (ψ p).card = (EOf p).card - p.2.card := Finset.card_sdiff_of_subset hIsubE
      exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.sdiff_subset.trans hEV), by omega⟩
    have hfib_local : fib.card ≤ maxDeg 𝒢_rem * binomLe (k_cur - 1) j := by
      rw [hcard_eq]
      let loc := (𝒢_rem.filter (av.2 ∈ ·)).biUnion
        (fun E' => (E'.erase av.2).powerset.filter (fun T => T.card ≤ j))
      have hsub_loc : fib.image ψ ⊆ loc := by
        intro T hT
        rcases Finset.mem_image.1 hT with ⟨p, hp, rfl⟩
        rcases Finset.mem_filter.1 hp with ⟨hpdom, hφeq⟩
        have hspec := (hpick p hpdom).choose_spec.choose_spec
        have hv_eq : vOf p = (hpick p hpdom).choose := by simp only [vOf, hpdom, ↓reduceDIte]
        have hE_eq : EOf p = (hpick p hpdom).choose_spec.choose := by simp only [EOf, hpdom, ↓reduceDIte]
        rcases hspec with ⟨hvI, _, hE', _, hIsub⟩
        rw [← hv_eq] at hvI
        rw [← hE_eq] at hE' hIsub
        have hv_av : vOf p = av.2 := congrArg Prod.snd hφeq
        rw [hv_av] at hvI
        have hIcard : p.2.card = m := (Finset.mem_filter.1 (Finset.mem_sigma.1 hpdom).2).2
        have hIsubE : p.2 ⊆ EOf p := hIsub.trans Finset.sdiff_subset
        have hEcard : (EOf p).card ≤ k_cur := hrank (EOf p) hE'
        have hTcard : (ψ p).card = (EOf p).card - p.2.card := Finset.card_sdiff_of_subset hIsubE
        refine Finset.mem_biUnion.2 ⟨EOf p, Finset.mem_filter.2 ⟨hE', hIsubE hvI⟩, ?_⟩
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 ?_, by omega⟩
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxE, hxI⟩
        exact Finset.mem_erase.2 ⟨fun hxeq => hxI (hxeq ▸ hvI), hxE⟩
      calc (fib.image ψ).card
          ≤ loc.card := Finset.card_le_card hsub_loc
        _ ≤ ∑ E' ∈ 𝒢_rem.filter (av.2 ∈ ·),
              ((E'.erase av.2).powerset.filter (fun T => T.card ≤ j)).card :=
            Finset.card_biUnion_le
        _ = ∑ E' ∈ 𝒢_rem.filter (av.2 ∈ ·), binomLe (E'.erase av.2).card j :=
            Finset.sum_congr rfl fun E' _ => card_powerset_filter_le (E'.erase av.2) j
        _ ≤ ∑ _E' ∈ 𝒢_rem.filter (av.2 ∈ ·), binomLe (k_cur - 1) j := by
            refine Finset.sum_le_sum fun E' hE' => ?_
            rcases Finset.mem_filter.1 hE' with ⟨hE'𝒢, hvE'⟩
            have hE'card : (E'.erase av.2).card ≤ k_cur - 1 := by
              rw [Finset.card_erase_of_mem hvE']
              have := hrank E' hE'𝒢
              omega
            exact binomLe_mono_left hE'card
        _ = vertexDeg 𝒢_rem av.2 * binomLe (k_cur - 1) j := by
            simp [vertexDeg]
        _ ≤ maxDeg 𝒢_rem * binomLe (k_cur - 1) j :=
            Nat.mul_le_mul_right _ (vertexDeg_le_maxDeg 𝒢_rem av.2)
    have hfib_le_B : (fib.card : ℝ) ≤ B := by
      refine le_min (Nat.cast_le.2 hfib_global) ?_
      exact_mod_cast hfib_local
    have hwt_nonneg : 0 ≤ K * cliffWeight V ℋ ρ γ av.1 av.2 :=
      mul_nonneg hK0 (cliffWeight_nonneg hℋ.1 hρ0 hρ1 hγ0 hγ1 av.1 av.2)
    calc ∑ p ∈ fib, thinLaw V ℋ ρ γ p.1 * q ^ m
        ≤ ∑ _p ∈ fib, K * cliffWeight V ℋ ρ γ av.1 av.2 := Finset.sum_le_sum hpt
      _ = (fib.card : ℝ) * (K * cliffWeight V ℋ ρ γ av.1 av.2) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ B * (K * cliffWeight V ℋ ρ γ av.1 av.2) :=
          mul_le_mul_of_nonneg_right hfib_le_B hwt_nonneg
  have hmain : ∑ p ∈ dom, thinLaw V ℋ ρ γ p.1 * q ^ m ≤
      ∑ av ∈ (indepSets V ℋ) ×ˢ V, B * (K * cliffWeight V ℋ ρ γ av.1 av.2) := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := dom) (t := (indepSets V ℋ) ×ˢ V) (g := φ₁)
      hφ₁_mem (fun p => thinLaw V ℋ ρ γ p.1 * q ^ m)]
    exact Finset.sum_le_sum hfiber_bound
  have hRHS : ∑ av ∈ (indepSets V ℋ) ×ˢ V, B * (K * cliffWeight V ℋ ρ γ av.1 av.2) =
      (1 / θ) * B * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q *
      expectedBlocked V ℋ ρ := by
    rw [Finset.sum_product]
    calc ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V, B * (K * cliffWeight V ℋ ρ γ Astar v)
        = (B * K) * ∑ Astar ∈ indepSets V ℋ, ∑ v ∈ V, cliffWeight V ℋ ρ γ Astar v := by
          simp only [← mul_assoc, ← Finset.mul_sum]
      _ = (B * K) * expectedBlocked V ℋ ρ := by rw [sum_cliffWeight_eq_expectedBlocked]
      _ = (1 / θ) * B * ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (m - 1) * q *
          expectedBlocked V ℋ ρ := by simp only [K]; ring
  rw [hLHS]
  exact hmain.trans_eq hRHS

/-- Lemma 3.1 (Local-Degree Unified Cliff Switching Bound):
for every $0 \le j \le k_i - k_{i+1} - 1$,
$$\mathbb{E}_{A \sim \nu_\gamma}[w_q(\mathcal{C}_{\mathrm{cliff}}^{(k_i - j)}(A))]
  \le \frac{1}{1 - c} \min\Bigl(\binom{|V|}{\le j},\; \Delta(\mathcal{G}_{\mathrm{rem}})
    \binom{k_i - 1}{\le j}\Bigr) \Bigl(\frac{1 - \gamma\rho}{c \gamma L}\Bigr)^{k_i - j - 1}
    q B_\rho(\mathcal{H}).$$ -/
theorem unified_cliff_switching_bound
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_cur k_next j : ℕ}
    {ρ γ c q : ℝ}
    (hℋ : IsAntichainOn V ℋ) (h𝒢sub : 𝒢_rem ⊆ ℋ)
    (hrank : ∀ E ∈ 𝒢_rem, E.card ≤ k_cur)
    (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur)
    (hj : j ≤ k_cur - k_next - 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hq : 0 < q) :
    ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
      coverWeight q ((cCliff V ℋ 𝒢_rem k_next ρ γ c A).filter fun I => I.card = k_cur - j) ≤
    (1 / (1 - c)) *
      min (binomLe V.card j : ℝ) ((maxDeg 𝒢_rem : ℝ) * (binomLe (k_cur - 1) j : ℝ)) *
      ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1) * q *
      expectedBlocked V ℋ ρ := by
  refine cliff_switching_core hℋ h𝒢sub hrank hk1 hklt hj hρ0 hρ1 hγ0 hγ1 hc0 hq (sub_pos.2 hc1)
    (fun _ _ => Finset.Subset.refl _) ?_
  intro A _ I hI v hvI hv_ge
  have hIbad : hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) I <
      (c * thinNextDensity ρ γ) ^ I.card := (Finset.mem_filter.1 hI).2.2.2.1
  have hρ'0 : 0 < thinNextDensity ρ γ := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  have hIpos : 1 ≤ I.card := Finset.one_le_card.2 ⟨v, hvI⟩
  have hdiv_lt : hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) I /
      thinNextDensity ρ γ < c * (c * thinNextDensity ρ γ) ^ (I.card - 1) := by
    have hpow : (c * thinNextDensity ρ γ) ^ I.card / thinNextDensity ρ γ =
        c * (c * thinNextDensity ρ γ) ^ (I.card - 1) := by
      have hm_eq : I.card = (I.card - 1) + 1 := (Nat.sub_add_cancel hIpos).symm
      conv_lhs => rw [hm_eq, pow_succ]
      field_simp [hρ'0.ne']
    rw [← hpow]
    exact div_lt_div_of_pos_right hIbad hρ'0
  linarith

/-- Lemma 3.1 (Full-Edge Specialization — Prefactor $1$ instead of $\frac{1}{1 - c}$):
for the full-edge subset $\mathcal{F}_{\mathrm{top}}(A) \cap \mathcal{C}_{\mathrm{cliff}}(A)$,
the prefactor $\frac{1}{1 - c}$ drops to $1$. -/
theorem fullEdge_cliff_switching_bound
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_cur k_next j : ℕ}
    {ρ γ c q : ℝ}
    (hℋ : IsAntichainOn V ℋ) (h𝒢sub : 𝒢_rem ⊆ ℋ)
    (hrank : ∀ E ∈ 𝒢_rem, E.card ≤ k_cur)
    (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur)
    (hj : j ≤ k_cur - k_next - 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc0 : 0 < c) (hc1 : c < 1) (hq : 0 < q) :
    ∑ A ∈ indepSets V ℋ, thinLaw V ℋ ρ γ A *
      coverWeight q
        ((fTop V ℋ 𝒢_rem k_next A ∩ cCliff V ℋ 𝒢_rem k_next ρ γ c A).filter fun I =>
          I.card = k_cur - j) ≤
    min (binomLe V.card j : ℝ) ((maxDeg 𝒢_rem : ℝ) * (binomLe (k_cur - 1) j : ℝ)) *
      ((1 - γ * ρ) / (c * γ * (ρ / q))) ^ (k_cur - j - 1) * q *
      expectedBlocked V ℋ ρ := by
  have _ := hc1
  have h := cliff_switching_core
    (𝒞 := fun A => fTop V ℋ 𝒢_rem k_next A ∩ cCliff V ℋ 𝒢_rem k_next ρ γ c A) (θ := 1)
    hℋ h𝒢sub hrank hk1 hklt hj hρ0 hρ1 hγ0 hγ1 hc0 hq one_pos
    (fun _ _ => Finset.inter_subset_right) ?_
  · simpa only [one_div_one, one_mul] using h
  · intro A _ I hI v _ hv_ge
    have hItop : I ∈ fTop V ℋ 𝒢_rem k_next A := (Finset.mem_inter.1 hI).1
    have hIhyp : I ∈ thinRemHyp ℋ A := (Finset.mem_filter.1 (Finset.mem_filter.1 hItop).1).1
    rw [hcMarg_eq_zero_of_mem hIhyp, zero_div, sub_zero, one_mul]
    exact hv_ge

/-- Lemma 3.2 (Uniform $c$-Badness of All Large Proper Subsets). -/
theorem uniform_c_badness
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_next : ℕ} {ρ γ c : ℝ}
    {A F J : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hA : A ∈ indepSets V ℋ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hc0 : 0 < c)
    (hF : F ∈ fSurvStar V ℋ 𝒢_rem k_next ρ γ c A)
    (hJsub : J ⊂ F) (hJcard : k_next ≤ J.card) :
    J ∈ indepSets (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ∧
    hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) J <
      (c * thinNextDensity ρ γ) ^ J.card := by
  classical
  rcases Finset.mem_filter.1 hF with ⟨hFtop, hFnoCliff⟩
  have hFhyp : F ∈ thinRemHyp ℋ A := (Finset.mem_filter.1 (Finset.mem_filter.1 hFtop).1).1
  have hℋA : IsAntichainOn (thinRemVerts V ℋ A) (thinRemHyp ℋ A) :=
    thinRemHyp_isAntichainOn hℋ hA
  refine ⟨ssubset_mem_indepSets_of_antichain hℋA hFhyp hJsub, ?_⟩
  by_contra hnot
  push Not at hnot
  set ρ' := thinNextDensity ρ γ
  have hρ'0 : 0 < ρ' := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  let 𝒮 := F.powerset.filter fun K =>
    J ⊆ K ∧ hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ρ' K < (c * ρ') ^ K.card
  have hF_mem : F ∈ 𝒮 := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.Subset.refl F), hJsub.subset, ?_⟩
    rw [hcMarg_eq_zero_of_mem hFhyp]
    positivity
  rcases Finset.exists_min_image 𝒮 Finset.card ⟨F, hF_mem⟩ with ⟨Istar, hIstar_mem, hIstar_min⟩
  rcases Finset.mem_filter.1 hIstar_mem with ⟨hIstar_pow, hJIstar, hIstar_bad⟩
  have hIstarF : Istar ⊆ F := Finset.mem_powerset.1 hIstar_pow
  have hne : Istar ≠ J := by
    intro heq
    rw [heq] at hIstar_bad
    exact not_lt_of_ge hnot hIstar_bad
  have hJssubI : J ⊂ Istar := Finset.ssubset_iff_subset_ne.2 ⟨hJIstar, hne.symm⟩
  have hIstar_gt : k_next < Istar.card := lt_of_le_of_lt hJcard (Finset.card_lt_card hJssubI)
  rcases Finset.exists_of_ssubset hJssubI with ⟨v, hvI, hvJ⟩
  have hErase_not_mem : Istar.erase v ∉ 𝒮 := by
    intro hmem
    have hle := hIstar_min (Istar.erase v) hmem
    have hlt := Finset.card_erase_lt_of_mem hvI
    omega
  have hErase_ge : (c * ρ') ^ (Istar.card - 1) ≤
      hcMarg (thinRemVerts V ℋ A) (thinRemHyp ℋ A) ρ' (Istar.erase v) := by
    by_contra hlt
    push Not at hlt
    rw [← Finset.card_erase_of_mem hvI] at hlt
    exact hErase_not_mem (Finset.mem_filter.2
      ⟨Finset.mem_powerset.2 ((Finset.erase_subset v Istar).trans hIstarF),
        Finset.subset_erase.2 ⟨hJIstar, hvJ⟩, hlt⟩)
  have hIstar_cliff : Istar ∈ cCliff V ℋ 𝒢_rem k_next ρ γ c A := by
    refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (hIstarF.trans (hℋA.1 F hFhyp).2),
      hIstar_gt, ⟨F, hFtop, hIstarF⟩, hIstar_bad, ⟨v, hvI, hErase_ge⟩⟩
  exact hFnoCliff Istar hIstar_cliff hIstarF

end CliffDefsAndBounds

end OneDensityUniversality
