module

public import HardCore
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# SmallEdge: Small-Edge Single-Density, Halved Multiplier, and Padé Q7.1 Inequalities

Formalizes Lemma 2.2(1)–(2):
- `smallEdge_pointwise_bound`: the exact $\Omega_1 \leftrightarrow \Omega_2$ bijection yielding
  $\tau_q(\mathcal{G}) \le e^{(r_0 - 1) q / \lambda_t} q B_t(\mathcal{G})$.
- `smallEdge_rank_one`, `smallEdge_halved_bound`, `smallEdge_mult_bound`: Lemma 2.2(2)(a),
  the exact rank-$1$ bound and sharpened halved small-edge multiplier $M(K_{\mathrm{sr}})$.
- `smallEdgeMult_100_lt`, `smallEdgeMult_30_lt`, `smallEdge_linear_5r`, `smallEdge_eps_bound`,
  `smallEdgeMult_eps_lt`: explicit numerical and $\varepsilon$-parameterized specializations.
- `smallEdge_pade_q71_bound`: Lemma 2.2(2)(b), the constant-$1$ $[0/1]$-Padé antiderivative
  bound for Question 7.1.
-/

@[expose] public section

namespace OneDensityUniversality

open scoped BigOperators

section SmallEdgeBounds

variable {α : Type*} [DecidableEq α]

/-! ## Private Helpers for the $\Omega_1 \leftrightarrow \Omega_2$ Bijection and Algebra -/

/-- The common intersection $T_{\mathcal{G}}(Z) = \{v \in V : \forall E \in \mathcal{G},\, E \subseteq Z \to v \in E\}$
of all hyperedges of `𝒢` contained in `Z`. -/
private def commonInter (V : Finset α) (𝒢 : Finset (Finset α)) (Z : Finset α) : Finset α :=
  V.filter fun v => ∀ E ∈ 𝒢, E ⊆ Z → v ∈ E

/-- Minimal residual hypergraph $\mathcal{K}(Y) = \operatorname{Min}\{E \setminus Y : E \in \mathcal{G}\}$. -/
private def residualMin (𝒢 : Finset (Finset α)) (Y : Finset α) : Finset (Finset α) :=
  minFamily (𝒢.image (· \ Y))

private lemma residualMin_isCover {V : Finset α} {𝒢 : Finset (Finset α)} {Y : Finset α}
    (hY : Y ∈ indepSets V 𝒢) : IsCover (residualMin 𝒢 Y) 𝒢 := by
  intro E hE
  have hmem : E \ Y ∈ 𝒢.image (· \ Y) := Finset.mem_image_of_mem _ hE
  rcases exists_mem_minFamily_subset hmem with ⟨B, hB, hBE⟩
  rcases Finset.mem_image.1 (minFamily_subset _ hB) with ⟨E', hE', rfl⟩
  have hne : (E' \ Y).Nonempty := Finset.sdiff_nonempty.2 ((mem_indepSets.1 hY).2 E' hE')
  exact ⟨E' \ Y, hB, hne, hBE.trans Finset.sdiff_subset⟩

private lemma commonInter_card_le {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ}
    (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀) {Z : Finset α}
    (hZ : Z ∈ V.powerset \ indepSets V 𝒢) :
    (commonInter V 𝒢 Z).card ≤ r₀ := by
  rcases Finset.mem_sdiff.1 hZ with ⟨hZpow, hZni⟩
  have hZV : Z ⊆ V := Finset.mem_powerset.1 hZpow
  rw [mem_indepSets] at hZni
  push Not at hZni
  rcases hZni hZV with ⟨E₀, hE₀, hE₀Z⟩
  have hsub : commonInter V 𝒢 Z ⊆ E₀ := by
    intro v hv
    exact (Finset.mem_filter.1 hv).2 E₀ hE₀ hE₀Z
  exact (Finset.card_le_card hsub).trans (hbound E₀ hE₀)

private lemma card_pos_of_mem_sdiff_indepSets {V : Finset α} {𝒢 : Finset (Finset α)}
    (h𝒢 : IsHypergraphOn V 𝒢) {Z : Finset α} (hZ : Z ∈ V.powerset \ indepSets V 𝒢) :
    1 ≤ Z.card := by
  rcases Finset.mem_sdiff.1 hZ with ⟨hZpow, hZni⟩
  have hZV : Z ⊆ V := Finset.mem_powerset.1 hZpow
  rw [mem_indepSets] at hZni
  push Not at hZni
  rcases hZni hZV with ⟨E₀, hE₀, hE₀Z⟩
  exact Finset.card_pos.2 ((h𝒢 E₀ hE₀).1.mono hE₀Z)

private lemma mem_blockedSet_iff_singleton_mem_residualMin
    {V : Finset α} {𝒢 : Finset (Finset α)} (h𝒢 : IsHypergraphOn V 𝒢)
    {Y : Finset α} (hY : Y ∈ indepSets V 𝒢) {u : α} :
    u ∈ blockedSet V 𝒢 Y ↔ {u} ∈ residualMin 𝒢 Y := by
  have hYV : Y ⊆ V := (mem_indepSets.1 hY).1
  have hYind : ∀ E ∈ 𝒢, ¬ E ⊆ Y := (mem_indepSets.1 hY).2
  constructor
  · intro hu
    rcases Finset.mem_filter.1 hu with ⟨huVY, hni⟩
    rcases Finset.mem_sdiff.1 huVY with ⟨huV, huY⟩
    rw [mem_indepSets] at hni
    push Not at hni
    rcases hni (Finset.insert_subset huV hYV) with ⟨E, hE, hEins⟩
    have hEne : (E \ Y).Nonempty := Finset.sdiff_nonempty.2 (hYind E hE)
    have hEsub : E \ Y ⊆ {u} := by
      intro x hx
      rcases Finset.mem_sdiff.1 hx with ⟨hxE, hxY⟩
      rcases Finset.mem_insert.1 (hEins hxE) with rfl | hxY'
      · exact Finset.mem_singleton_self x
      · exact absurd hxY' hxY
    have hEeq : E \ Y = {u} := by
      rcases hEne with ⟨x, hx⟩
      have hxu : x = u := Finset.mem_singleton.1 (hEsub hx)
      subst hxu
      exact Finset.Subset.antisymm hEsub (Finset.singleton_subset_iff.2 hx)
    refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨E, hE, hEeq⟩, ?_⟩
    intro B' hB' hB'sub
    rcases Finset.mem_image.1 hB' with ⟨E', hE', rfl⟩
    rcases Finset.sdiff_nonempty.2 (hYind E' hE') with ⟨x, hx⟩
    have hxu : x = u := Finset.mem_singleton.1 (hB'sub hx)
    subst hxu
    exact Finset.Subset.antisymm hB'sub (Finset.singleton_subset_iff.2 hx)
  · intro hu
    rcases Finset.mem_image.1 (minFamily_subset _ hu) with ⟨E, hE, hEeq⟩
    have huE : u ∈ E \ Y := by rw [hEeq]; exact Finset.mem_singleton_self u
    rcases Finset.mem_sdiff.1 huE with ⟨huE', huY⟩
    refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨(h𝒢 E hE).2 huE', huY⟩, ?_⟩
    intro hins
    apply (mem_indepSets.1 hins).2 E hE
    intro x hx
    by_cases hxY : x ∈ Y
    · exact Finset.mem_insert_of_mem hxY
    · have : x ∈ E \ Y := Finset.mem_sdiff.2 ⟨hx, hxY⟩
      rw [hEeq, Finset.mem_singleton] at this
      rw [this]
      exact Finset.mem_insert_self u Y

private lemma sum_powerset_pow_card (S : Finset α) (x : ℝ) :
    ∑ B ∈ S.powerset, x ^ B.card = (1 + x) ^ S.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have himg : ∑ B ∈ s.powerset, x ^ (insert a B).card = x * ∑ B ∈ s.powerset, x ^ B.card := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun B hB => ?_
        have haB : a ∉ B := fun h => ha (Finset.mem_powerset.1 hB h)
        rw [Finset.card_insert_of_notMem haB, pow_succ']
      rw [himg, ih, Finset.card_insert_of_notMem ha, pow_succ]
      ring
    · intro B₁ hB₁ B₂ hB₂ heq
      have ha1 : a ∉ B₁ := fun h => ha (Finset.mem_powerset.1 hB₁ h)
      have ha2 : a ∉ B₂ := fun h => ha (Finset.mem_powerset.1 hB₂ h)
      have := congrArg (fun t => t.erase a) heq
      simpa [Finset.erase_insert ha1, Finset.erase_insert ha2] using this
    · rw [Finset.disjoint_left]
      intro B hB₁ hB₂
      rcases Finset.mem_image.1 hB₂ with ⟨C, _, rfl⟩
      exact ha (Finset.mem_powerset.1 hB₁ (Finset.mem_insert_self a C))

private lemma sum_powerset_erase_empty_pow_card (S : Finset α) (x : ℝ) :
    ∑ B ∈ S.powerset.erase ∅, x ^ B.card = (1 + x) ^ S.card - 1 := by
  rw [Finset.sum_erase_eq_sub (Finset.empty_mem_powerset S), sum_powerset_pow_card]
  simp

private lemma one_add_pow_sub_one_le {x : ℝ} {τ r₀ : ℕ}
    (hx : 0 < x) (hr₀ : 1 ≤ r₀) (hτ : τ ≤ r₀) :
    (1 + x) ^ τ - 1 ≤ (τ : ℝ) * x * Real.exp (((r₀ : ℝ) - 1) * x) := by
  cases τ with
  | zero => simp
  | succ k =>
    have hgeom : (1 + x) ^ (k + 1) - 1 = x * ∑ i ∈ Finset.range (k + 1), (1 + x) ^ i := by
      have h := geom_sum_mul (1 + x) (k + 1)
      linarith
    have h1x : 1 ≤ 1 + x := by linarith
    have hsum : ∑ i ∈ Finset.range (k + 1), (1 + x) ^ i ≤
        ((k + 1 : ℕ) : ℝ) * (1 + x) ^ (r₀ - 1) := by
      calc ∑ i ∈ Finset.range (k + 1), (1 + x) ^ i
          ≤ ∑ _i ∈ Finset.range (k + 1), (1 + x) ^ (r₀ - 1) := by
            refine Finset.sum_le_sum fun i hi => ?_
            have hi' : i ≤ r₀ - 1 := by
              have := Finset.mem_range.1 hi
              omega
            exact pow_le_pow_right₀ h1x hi'
        _ = ((k + 1 : ℕ) : ℝ) * (1 + x) ^ (r₀ - 1) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hexp : (1 + x) ^ (r₀ - 1) ≤ Real.exp (((r₀ : ℝ) - 1) * x) := by
      have h1 : 1 + x ≤ Real.exp x := by linarith [Real.add_one_le_exp x]
      calc (1 + x) ^ (r₀ - 1)
          ≤ (Real.exp x) ^ (r₀ - 1) := pow_le_pow_left₀ (by linarith) h1 _
        _ = Real.exp (((r₀ - 1 : ℕ) : ℝ) * x) := (Real.exp_nat_mul x (r₀ - 1)).symm
        _ = Real.exp (((r₀ : ℝ) - 1) * x) := by rw [Nat.cast_sub hr₀, Nat.cast_one]
    calc (1 + x) ^ (k + 1) - 1
        = x * ∑ i ∈ Finset.range (k + 1), (1 + x) ^ i := hgeom
      _ ≤ x * (((k + 1 : ℕ) : ℝ) * (1 + x) ^ (r₀ - 1)) :=
          mul_le_mul_of_nonneg_left hsum hx.le
      _ ≤ x * (((k + 1 : ℕ) : ℝ) * Real.exp (((r₀ : ℝ) - 1) * x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hexp (Nat.cast_nonneg _)) hx.le
      _ = ((k + 1 : ℕ) : ℝ) * x * Real.exp (((r₀ : ℝ) - 1) * x) := by ring

private lemma hcPartition_mul_expectedBlocked_eq
    {V : Finset α} {𝒢 : Finset (Finset α)} {t : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (ht0 : 0 < t) (ht1 : t < 1) :
    hcPartition V 𝒢 t * expectedBlocked V 𝒢 t =
      ∑ Z ∈ V.powerset \ indepSets V 𝒢,
        ((commonInter V 𝒢 Z).card : ℝ) * (activity t) ^ (Z.card - 1) := by
  have hZne : hcPartition V 𝒢 t ≠ 0 := (hcPartition_pos h𝒢 ht0 ht1).ne'
  have hlhs : hcPartition V 𝒢 t * expectedBlocked V 𝒢 t =
      ∑ p ∈ (indepSets V 𝒢).sigma (fun Y => blockedSet V 𝒢 Y), (activity t) ^ p.1.card := by
    rw [expectedBlocked, Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul, hcProb, ite_eq_left hY]
    field_simp [hZne]
  have hrhs : ∑ Z ∈ V.powerset \ indepSets V 𝒢,
        ((commonInter V 𝒢 Z).card : ℝ) * (activity t) ^ (Z.card - 1) =
      ∑ p ∈ (V.powerset \ indepSets V 𝒢).sigma (fun Z => commonInter V 𝒢 Z),
        (activity t) ^ (p.1.card - 1) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Z _ => ?_
    dsimp only
    rw [Finset.sum_const, nsmul_eq_mul]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ => ⟨insert p.2 p.1, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨Y, u⟩ hp
    rcases Finset.mem_sigma.1 hp with ⟨hY, hu⟩
    have hu_sing : {u} ∈ residualMin 𝒢 Y :=
      (mem_blockedSet_iff_singleton_mem_residualMin h𝒢 hY).1 hu
    rcases Finset.mem_filter.1 hu with ⟨huVY, hni⟩
    rcases Finset.mem_sdiff.1 huVY with ⟨huV, huY⟩
    refine Finset.mem_sigma.2 ⟨?_, ?_⟩
    · exact Finset.mem_sdiff.2
        ⟨Finset.mem_powerset.2 (Finset.insert_subset huV (mem_indepSets.1 hY).1), hni⟩
    · refine Finset.mem_filter.2 ⟨huV, fun E hE hEsub => ?_⟩
      have hEYsub : E \ Y ⊆ {u} := by
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxE, hxY⟩
        rcases Finset.mem_insert.1 (hEsub hxE) with rfl | hxY'
        · exact Finset.mem_singleton_self x
        · exact absurd hxY' hxY
      have hEYeq : E \ Y = {u} :=
        (Finset.mem_filter.1 hu_sing).2 (E \ Y) (Finset.mem_image_of_mem _ hE) hEYsub
      have : u ∈ E \ Y := by rw [hEYeq]; exact Finset.mem_singleton_self u
      exact (Finset.mem_sdiff.1 this).1
  · rintro ⟨Y₁, u₁⟩ hp₁ ⟨Y₂, u₂⟩ hp₂ heq
    have hu1 : u₁ ∉ Y₁ := (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₁).2).1).2
    have hu2 : u₂ ∉ Y₂ := (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp₂).2).1).2
    have h1 : insert u₁ Y₁ = insert u₂ Y₂ := congrArg Sigma.fst heq
    have h2 : u₁ = u₂ := congrArg Sigma.snd heq
    subst h2
    have hY : Y₁ = Y₂ := by
      have := congrArg (fun s => s.erase u₁) h1
      simpa [Finset.erase_insert hu1, Finset.erase_insert hu2] using this
    subst hY
    rfl
  · rintro ⟨Z, u⟩ hq
    rcases Finset.mem_sigma.1 hq with ⟨hZ, hu⟩
    rcases Finset.mem_sdiff.1 hZ with ⟨hZpow, hZni⟩
    have hZV : Z ⊆ V := Finset.mem_powerset.1 hZpow
    rcases Finset.mem_filter.1 hu with ⟨huV, huInter⟩
    have hZex : ∃ E₀ ∈ 𝒢, E₀ ⊆ Z := by
      rw [mem_indepSets] at hZni
      push Not at hZni
      exact hZni hZV
    rcases hZex with ⟨E₀, hE₀, hE₀Z⟩
    have huZ : u ∈ Z := hE₀Z (huInter E₀ hE₀ hE₀Z)
    have hYmem : Z.erase u ∈ indepSets V 𝒢 := by
      rw [mem_indepSets]
      refine ⟨(Finset.erase_subset u Z).trans hZV, fun E hE hEsub => ?_⟩
      have hEZ : E ⊆ Z := hEsub.trans (Finset.erase_subset u Z)
      exact (Finset.notMem_erase u Z) (hEsub (huInter E hE hEZ))
    have hublk : u ∈ blockedSet V 𝒢 (Z.erase u) := by
      refine Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨huV, Finset.notMem_erase u Z⟩, ?_⟩
      rwa [Finset.insert_erase huZ]
    refine ⟨⟨Z.erase u, u⟩, Finset.mem_sigma.2 ⟨hYmem, hublk⟩, ?_⟩
    ext
    · simp [Finset.insert_erase huZ]
    · rfl
  · rintro ⟨Y, u⟩ hp
    have huY : u ∉ Y := (Finset.mem_sdiff.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).1).2
    simp [Finset.card_insert_of_notMem huY]

private lemma hcPartition_mul_avg_coverWeight_eq
    {V : Finset α} {𝒢 : Finset (Finset α)} {q t : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (ht0 : 0 < t) (ht1 : t < 1) :
    hcPartition V 𝒢 t *
        (∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y)) =
      ∑ Z ∈ V.powerset \ indepSets V 𝒢,
        (activity t) ^ Z.card * ((1 + q / activity t) ^ (commonInter V 𝒢 Z).card - 1) := by
  have hZne : hcPartition V 𝒢 t ≠ 0 := (hcPartition_pos h𝒢 ht0 ht1).ne'
  have hact_ne : activity t ≠ 0 := (activity_pos ht0 ht1).ne'
  have hlhs : hcPartition V 𝒢 t *
        (∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y)) =
      ∑ p ∈ (indepSets V 𝒢).sigma (fun Y => residualMin 𝒢 Y),
        (activity t) ^ p.1.card * q ^ p.2.card := by
    rw [Finset.mul_sum, Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Y hY => ?_
    dsimp only
    rw [coverWeight, hcProb, ite_eq_left hY, ← mul_assoc, mul_div_cancel₀ _ hZne, Finset.mul_sum]
  have hrhs : ∑ Z ∈ V.powerset \ indepSets V 𝒢,
        (activity t) ^ Z.card * ((1 + q / activity t) ^ (commonInter V 𝒢 Z).card - 1) =
      ∑ p ∈ (V.powerset \ indepSets V 𝒢).sigma (fun Z => (commonInter V 𝒢 Z).powerset.erase ∅),
        (activity t) ^ p.1.card * (q / activity t) ^ p.2.card := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun Z _ => ?_
    dsimp only
    rw [← Finset.mul_sum, sum_powerset_erase_empty_pow_card]
  rw [hlhs, hrhs]
  refine Finset.sum_bij (fun p _ => ⟨p.1 ∪ p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨Y, B⟩ hp
    rcases Finset.mem_sigma.1 hp with ⟨hY, hB⟩
    dsimp only at hY hB
    rcases Finset.mem_image.1 (minFamily_subset _ hB) with ⟨E₀, hE₀, hE₀eq⟩
    have hBne : B ≠ ∅ := by
      rw [← hE₀eq]
      exact (Finset.sdiff_nonempty.2 ((mem_indepSets.1 hY).2 E₀ hE₀)).ne_empty
    have hBV : B ⊆ V := by
      rw [← hE₀eq]
      exact Finset.sdiff_subset.trans (h𝒢 E₀ hE₀).2
    have hZsub : Y ∪ B ⊆ V := Finset.union_subset (mem_indepSets.1 hY).1 hBV
    have hZni : Y ∪ B ∉ indepSets V 𝒢 := by
      intro hmem
      apply (mem_indepSets.1 hmem).2 E₀ hE₀
      intro x hx
      by_cases hxY : x ∈ Y
      · exact Finset.mem_union_left B hxY
      · exact Finset.mem_union_right Y (hE₀eq ▸ Finset.mem_sdiff.2 ⟨hx, hxY⟩)
    have hBinter : B ⊆ commonInter V 𝒢 (Y ∪ B) := by
      intro v hv
      refine Finset.mem_filter.2 ⟨hBV hv, fun E hE hEsub => ?_⟩
      have hEYsub : E \ Y ⊆ B := by
        intro x hx
        rcases Finset.mem_sdiff.1 hx with ⟨hxE, hxY⟩
        exact (Finset.mem_union.1 (hEsub hxE)).resolve_left hxY
      have hEYeq : E \ Y = B :=
        (Finset.mem_filter.1 hB).2 (E \ Y) (Finset.mem_image_of_mem _ hE) hEYsub
      rw [← hEYeq] at hv
      exact (Finset.mem_sdiff.1 hv).1
    exact Finset.mem_sigma.2
      ⟨Finset.mem_sdiff.2 ⟨Finset.mem_powerset.2 hZsub, hZni⟩,
        Finset.mem_erase.2 ⟨hBne, Finset.mem_powerset.2 hBinter⟩⟩
  · rintro ⟨Y₁, B₁⟩ hp₁ ⟨Y₂, B₂⟩ hp₂ heq
    have hB₁ : B₁ ∈ residualMin 𝒢 Y₁ := (Finset.mem_sigma.1 hp₁).2
    have hB₂ : B₂ ∈ residualMin 𝒢 Y₂ := (Finset.mem_sigma.1 hp₂).2
    rcases Finset.mem_image.1 (minFamily_subset _ hB₁) with ⟨E₁, _, hE₁⟩
    rcases Finset.mem_image.1 (minFamily_subset _ hB₂) with ⟨E₂, _, hE₂⟩
    have hdisj1 : Disjoint Y₁ B₁ := by rw [← hE₁]; exact disjoint_sdiff_self_right
    have hdisj2 : Disjoint Y₂ B₂ := by rw [← hE₂]; exact disjoint_sdiff_self_right
    have h1 : Y₁ ∪ B₁ = Y₂ ∪ B₂ := congrArg Sigma.fst heq
    have h2 : B₁ = B₂ := congrArg Sigma.snd heq
    subst h2
    have hY : Y₁ = Y₂ := by
      have := congrArg (fun s => s \ B₁) h1
      simpa [Finset.union_sdiff_cancel_right hdisj1.symm,
        Finset.union_sdiff_cancel_right hdisj2.symm,
        hdisj1.sdiff_eq_left, hdisj2.sdiff_eq_left] using this
    subst hY
    rfl
  · rintro ⟨Z, B⟩ hq
    rcases Finset.mem_sigma.1 hq with ⟨hZ, hB⟩
    rcases Finset.mem_sdiff.1 hZ with ⟨hZpow, hZni⟩
    have hZV : Z ⊆ V := Finset.mem_powerset.1 hZpow
    rcases Finset.mem_erase.1 hB with ⟨hBne, hBpow⟩
    have hBinter : B ⊆ commonInter V 𝒢 Z := Finset.mem_powerset.1 hBpow
    have hZex : ∃ E₀ ∈ 𝒢, E₀ ⊆ Z := by
      rw [mem_indepSets] at hZni
      push Not at hZni
      exact hZni hZV
    rcases hZex with ⟨E₀, hE₀, hE₀Z⟩
    have hBsubE : ∀ E ∈ 𝒢, E ⊆ Z → B ⊆ E := fun E hE hEZ v hv =>
      (Finset.mem_filter.1 (hBinter hv)).2 E hE hEZ
    have hBZ : B ⊆ Z := (hBsubE E₀ hE₀ hE₀Z).trans hE₀Z
    have hYmem : Z \ B ∈ indepSets V 𝒢 := by
      rw [mem_indepSets]
      refine ⟨Finset.sdiff_subset.trans hZV, fun E hE hEsub => ?_⟩
      have hBE : B ⊆ E := hBsubE E hE (hEsub.trans Finset.sdiff_subset)
      rcases Finset.nonempty_iff_ne_empty.2 hBne with ⟨v, hv⟩
      exact (Finset.mem_sdiff.1 (hEsub (hBE hv))).2 hv
    have hBmin : B ∈ residualMin 𝒢 (Z \ B) := by
      have hE₀eq : E₀ \ (Z \ B) = B := by
        ext v
        simp only [Finset.mem_sdiff, not_and, not_not]
        constructor
        · rintro ⟨hvE₀, h⟩
          exact h (hE₀Z hvE₀)
        · intro hvB
          exact ⟨hBsubE E₀ hE₀ hE₀Z hvB, fun _ => hvB⟩
      refine Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨E₀, hE₀, hE₀eq⟩, ?_⟩
      intro B' hB' hB'sub
      rcases Finset.mem_image.1 hB' with ⟨E₁, hE₁, rfl⟩
      have hE₁Z : E₁ ⊆ Z := by
        intro x hx
        by_cases hxB : x ∈ Z \ B
        · exact Finset.sdiff_subset hxB
        · exact hBZ (hB'sub (Finset.mem_sdiff.2 ⟨hx, hxB⟩))
      have hBE₁ : B ⊆ E₁ := hBsubE E₁ hE₁ hE₁Z
      refine Finset.Subset.antisymm hB'sub ?_
      intro x hxB
      exact Finset.mem_sdiff.2 ⟨hBE₁ hxB, fun hx => (Finset.mem_sdiff.1 hx).2 hxB⟩
    refine ⟨⟨Z \ B, B⟩, Finset.mem_sigma.2 ⟨hYmem, hBmin⟩, ?_⟩
    ext
    · simp [Finset.sdiff_union_of_subset hBZ]
    · rfl
  · rintro ⟨Y, B⟩ hp
    have hB : B ∈ residualMin 𝒢 Y := (Finset.mem_sigma.1 hp).2
    rcases Finset.mem_image.1 (minFamily_subset _ hB) with ⟨E₀, _, hE₀⟩
    have hdisj : Disjoint Y B := by rw [← hE₀]; exact disjoint_sdiff_self_right
    dsimp only
    rw [Finset.card_union_of_disjoint hdisj, pow_add, div_pow]
    field_simp [hact_ne]

/-- Pointwise single-density bound inside Lemma 2.2:
$\tau_q(\mathcal{G}) \le e^{(r_0 - 1) q / \lambda_t} q B_t(\mathcal{G})$. -/
theorem smallEdge_pointwise_bound
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {q t : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hq : 0 < q) (ht0 : 0 < t) (ht1 : t < 1) :
    minCoverWeight V 𝒢 q ≤
      Real.exp (((r₀ : ℝ) - 1) * q / activity t) * q * expectedBlocked V 𝒢 t := by
  have hZpos : 0 < hcPartition V 𝒢 t := hcPartition_pos h𝒢 ht0 ht1
  have hact_pos : 0 < activity t := activity_pos ht0 ht1
  have havg : minCoverWeight V 𝒢 q ≤
      ∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y) :=
    minCoverWeight_le_of_avg (indepSets V 𝒢) (hcProb V 𝒢 t)
      (fun Y _ => hcProb_nonneg h𝒢 ht0 ht1 Y) (sum_hcProb h𝒢 ht0 ht1)
      h𝒢 hq.le (residualMin 𝒢) (fun Y hY _ => residualMin_isCover hY)
  have hmul : hcPartition V 𝒢 t *
        (∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y)) ≤
      Real.exp (((r₀ : ℝ) - 1) * q / activity t) * q *
        (hcPartition V 𝒢 t * expectedBlocked V 𝒢 t) := by
    rw [hcPartition_mul_avg_coverWeight_eq h𝒢 ht0 ht1,
      hcPartition_mul_expectedBlocked_eq h𝒢 ht0 ht1, Finset.mul_sum]
    refine Finset.sum_le_sum fun Z hZ => ?_
    have hτ : (commonInter V 𝒢 Z).card ≤ r₀ := commonInter_card_le hbound hZ
    have hZcard : 1 ≤ Z.card := card_pos_of_mem_sdiff_indepSets h𝒢 hZ
    have halg := one_add_pow_sub_one_le (div_pos hq hact_pos) hr₀ hτ
    have hpow : (activity t) ^ Z.card = (activity t) ^ (Z.card - 1) * activity t := by
      conv_lhs => rw [← Nat.sub_add_cancel hZcard, pow_succ]
    calc (activity t) ^ Z.card * ((1 + q / activity t) ^ (commonInter V 𝒢 Z).card - 1)
        ≤ (activity t) ^ Z.card *
            (((commonInter V 𝒢 Z).card : ℝ) * (q / activity t) *
              Real.exp (((r₀ : ℝ) - 1) * (q / activity t))) :=
          mul_le_mul_of_nonneg_left halg (pow_nonneg hact_pos.le _)
      _ = Real.exp (((r₀ : ℝ) - 1) * q / activity t) * q *
            (((commonInter V 𝒢 Z).card : ℝ) * (activity t) ^ (Z.card - 1)) := by
          rw [hpow, mul_div_assoc]
          field_simp [hact_pos.ne']
  have hdiv : ∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y) ≤
      Real.exp (((r₀ : ℝ) - 1) * q / activity t) * q * expectedBlocked V 𝒢 t := by
    refine le_of_mul_le_mul_left ?_ hZpos
    linarith
  exact havg.trans hdiv

/-! ## Lemma 2.2(2): Sharpened Halved Small-Edge & Constant-1 Question 7.1 Bounds -/

/-! ### Private Algebraic & Calculus Helpers for Lemma 2.2(2) -/

private lemma avg_range_mono_step {a : ℕ → ℝ} (hmono : Monotone a) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ) * (∑ j ∈ Finset.range n, a j) ≤
      (n : ℝ) * (∑ j ∈ Finset.range (n + 1), a j) := by
  rw [Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
  have hle : ∑ j ∈ Finset.range n, a j ≤ (n : ℝ) * a n := by
    calc ∑ j ∈ Finset.range n, a j
        ≤ ∑ _j ∈ Finset.range n, a n :=
          Finset.sum_le_sum fun j hj => hmono (Nat.le_of_lt (Finset.mem_range.1 hj))
      _ = (n : ℝ) * a n := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  linarith

private lemma avg_range_mono {a : ℕ → ℝ} (hmono : Monotone a) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) :
    (∑ j ∈ Finset.range m, a j) / (m : ℝ) ≤ (∑ j ∈ Finset.range n, a j) / (n : ℝ) := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one (hm.trans hmk))
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := Nat.cast_pos.2 (Nat.succ_pos k)
    refine ih.trans ?_
    rw [div_le_div_iff₀ hk_pos hk1_pos]
    have hstep := avg_range_mono_step hmono k
    linarith

private lemma descFactorial_succ_left (r₀ k : ℕ) :
    r₀.descFactorial (k + 1) = r₀ * (r₀ - 1).descFactorial k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ, ih, Nat.descFactorial_succ]
    have hsub : r₀ - (k + 1) = (r₀ - 1) - k := by omega
    rw [hsub]
    ring

private lemma choose_div_le_pow_div_factorial {r₀ k : ℕ} (hr₀ : 1 ≤ r₀) :
    (r₀.choose (k + 1) : ℝ) / (r₀ : ℝ) ≤
      (((r₀ : ℝ) - 1) ^ k) / ((k + 1).factorial : ℝ) := by
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hr₀)
  have hfac_pos : (0 : ℝ) < ((k + 1).factorial : ℝ) := Nat.cast_pos.2 (Nat.factorial_pos _)
  rw [div_le_div_iff₀ hr₀_pos hfac_pos]
  have h1 : (r₀.choose (k + 1) : ℝ) * ((k + 1).factorial : ℝ) =
      ((r₀.descFactorial (k + 1) : ℕ) : ℝ) := by
    have hnat : (k + 1).factorial * r₀.choose (k + 1) = r₀.descFactorial (k + 1) :=
      (Nat.descFactorial_eq_factorial_mul_choose r₀ (k + 1)).symm
    have hcast : (((k + 1).factorial * r₀.choose (k + 1) : ℕ) : ℝ) =
        ((r₀.descFactorial (k + 1) : ℕ) : ℝ) := congrArg Nat.cast hnat
    push_cast at hcast
    linarith
  rw [h1, descFactorial_succ_left, Nat.cast_mul]
  have hle : ((r₀ - 1).descFactorial k : ℝ) ≤ (((r₀ - 1 : ℕ) : ℝ) ^ k) := by
    exact_mod_cast Nat.descFactorial_le_pow (r₀ - 1) k
  rw [Nat.cast_sub hr₀, Nat.cast_one] at hle
  nlinarith

private lemma one_add_pow_sub_one_le_sharp {x : ℝ} {τ r₀ : ℕ}
    (hx : 0 < x) (hr₀ : 2 ≤ r₀) (hτ : τ ≤ r₀) :
    (1 + x) ^ τ - 1 ≤
      (τ : ℝ) * x * ((Real.exp (((r₀ : ℝ) - 1) * x) - 1) / (((r₀ : ℝ) - 1) * x)) := by
  cases τ with
  | zero => simp
  | succ m =>
    set τ := m + 1
    have hτ1 : 1 ≤ τ := Nat.succ_pos m
    have hr₀1 : 1 ≤ r₀ := le_trans (by decide : 1 ≤ 2) hr₀
    have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := Nat.cast_pos.2 (lt_of_lt_of_le Nat.zero_lt_one hr₀1)
    have hr₀m1_pos : (0 : ℝ) < (r₀ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
      linarith
    have hτ_pos : (0 : ℝ) < (τ : ℝ) := Nat.cast_pos.2 hτ1
    have hgeom_τ : (1 + x) ^ τ - 1 = x * ∑ j ∈ Finset.range τ, (1 + x) ^ j := by
      have h := geom_sum_mul (1 + x) τ
      linarith
    have hgeom_r : (1 + x) ^ r₀ - 1 = x * ∑ j ∈ Finset.range r₀, (1 + x) ^ j := by
      have h := geom_sum_mul (1 + x) r₀
      linarith
    have hmono_pow : Monotone (fun j : ℕ => (1 + x) ^ j) := by
      intro i j hij
      exact pow_le_pow_right₀ (by linarith) hij
    have hleft : ((1 + x) ^ τ - 1) / ((τ : ℝ) * x) ≤ ((1 + x) ^ r₀ - 1) / ((r₀ : ℝ) * x) := by
      have h1 : ((1 + x) ^ τ - 1) / ((τ : ℝ) * x) =
          (∑ j ∈ Finset.range τ, (1 + x) ^ j) / (τ : ℝ) := by
        rw [hgeom_τ]; field_simp [hx.ne', hτ_pos.ne']
      have h2 : ((1 + x) ^ r₀ - 1) / ((r₀ : ℝ) * x) =
          (∑ j ∈ Finset.range r₀, (1 + x) ^ j) / (r₀ : ℝ) := by
        rw [hgeom_r]; field_simp [hx.ne', hr₀_pos.ne']
      rw [h1, h2]
      exact avg_range_mono hmono_pow hτ1 hτ
    have hright : ((1 + x) ^ r₀ - 1) / ((r₀ : ℝ) * x) ≤
        (Real.exp (((r₀ : ℝ) - 1) * x) - 1) / (((r₀ : ℝ) - 1) * x) := by
      have hbinom : (1 + x) ^ r₀ - 1 =
          ∑ k ∈ Finset.range r₀, (r₀.choose (k + 1) : ℝ) * x ^ (k + 1) := by
        have hadd := add_pow x 1 r₀
        rw [add_comm] at hadd
        rw [hadd, Finset.sum_range_succ']
        simp only [one_pow, mul_one, pow_zero, Nat.choose_zero_right, Nat.cast_one]
        ring
      have hlhs_eq : ((1 + x) ^ r₀ - 1) / ((r₀ : ℝ) * x) =
          ∑ k ∈ Finset.range r₀, ((r₀.choose (k + 1) : ℝ) / (r₀ : ℝ)) * x ^ k := by
        rw [hbinom, Finset.sum_div]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [pow_succ']
        field_simp [hr₀_pos.ne', hx.ne']
      have hsum_le : ∑ k ∈ Finset.range r₀,
            ((r₀.choose (k + 1) : ℝ) / (r₀ : ℝ)) * x ^ k ≤
          ∑ k ∈ Finset.range r₀,
            (((r₀ : ℝ) - 1) ^ k / ((k + 1).factorial : ℝ)) * x ^ k := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact mul_le_mul_of_nonneg_right (choose_div_le_pow_div_factorial hr₀1) (pow_nonneg hx.le k)
      have hax_pos : 0 < ((r₀ : ℝ) - 1) * x := mul_pos hr₀m1_pos hx
      have htaylor : (((r₀ : ℝ) - 1) * x) *
            (∑ k ∈ Finset.range r₀, (((r₀ : ℝ) - 1) ^ k / ((k + 1).factorial : ℝ)) * x ^ k) ≤
          Real.exp (((r₀ : ℝ) - 1) * x) - 1 := by
        have hexp := Real.sum_le_exp_of_nonneg hax_pos.le (r₀ + 1)
        rw [Finset.sum_range_succ'] at hexp
        simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at hexp
        have hrew : (((r₀ : ℝ) - 1) * x) *
              (∑ k ∈ Finset.range r₀, (((r₀ : ℝ) - 1) ^ k / ((k + 1).factorial : ℝ)) * x ^ k) =
            ∑ k ∈ Finset.range r₀, (((r₀ : ℝ) - 1) * x) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [mul_pow, pow_succ', pow_succ']
          ring
        linarith
      rw [hlhs_eq]
      refine hsum_le.trans ?_
      rw [le_div_iff₀' hax_pos]
      exact htaylor
    have hcomb := hleft.trans hright
    have hτx_pos : 0 < (τ : ℝ) * x := mul_pos hτ_pos hx
    rwa [div_le_iff₀ hτx_pos, mul_comm _ ((τ : ℝ) * x)] at hcomb

private lemma exp_sub_one_mul_add_one_nonneg {w : ℝ} :
    0 ≤ (w - 1) * Real.exp w + 1 := by
  have h1 : -w + 1 ≤ Real.exp (-w) := Real.add_one_le_exp (-w)
  have h2 : (-w + 1) * Real.exp w ≤ Real.exp (-w) * Real.exp w :=
    mul_le_mul_of_nonneg_right h1 (Real.exp_pos w).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  linarith

private lemma monotoneOn_exp_sub_one_div :
    MonotoneOn (fun w : ℝ => (Real.exp w - 1) / w) (Set.Ioi 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ioi 0) ?_ ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id (fun w hw => ne_of_gt hw)
    exact (Real.continuous_exp.sub continuous_const).continuousOn
  · intro w hw
    rw [interior_Ioi] at hw
    have hw_ne : w ≠ 0 := ne_of_gt hw
    exact ((Real.hasDerivAt_exp w).sub_const 1 |>.div (hasDerivAt_id w) hw_ne).differentiableAt.differentiableWithinAt
  · intro w hw
    rw [interior_Ioi] at hw
    have hw_pos : 0 < w := hw
    have hderiv : HasDerivAt (fun t : ℝ => (Real.exp t - 1) / t)
        ((Real.exp w * w - (Real.exp w - 1) * 1) / w ^ 2) w :=
      ((Real.hasDerivAt_exp w).sub_const 1).div (hasDerivAt_id w) hw_pos.ne'
    rw [hderiv.deriv]
    refine div_nonneg ?_ (sq_nonneg w)
    linarith [exp_sub_one_mul_add_one_nonneg (w := w)]

private lemma activity_one_sub_exp_neg (u : ℝ) :
    activity (1 - Real.exp (-u)) = Real.exp u - 1 := by
  unfold activity
  have hsub : 1 - (1 - Real.exp (-u)) = Real.exp (-u) := by ring
  rw [hsub, sub_div, div_self (Real.exp_pos (-u)).ne', one_div, ← Real.exp_neg, neg_neg]

private lemma smallEdge_uDeriv_lower_bound_rank_one
    {V : Finset α} {𝒢 : Finset (Finset α)} {q u : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hbound : ∀ E ∈ 𝒢, E.card ≤ 1)
    (hq : 0 < q) (hu : 0 < u) :
    minCoverWeight V 𝒢 q / q ≤ expectedBlocked V 𝒢 (1 - Real.exp (-u)) := by
  set t := 1 - Real.exp (-u)
  have ht0 : 0 < t := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu))
  have ht1 : t < 1 := sub_lt_self 1 (Real.exp_pos (-u))
  have hZpos : 0 < hcPartition V 𝒢 t := hcPartition_pos h𝒢 ht0 ht1
  have hact_pos : 0 < activity t := activity_pos ht0 ht1
  have havg : minCoverWeight V 𝒢 q ≤
      ∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y) :=
    minCoverWeight_le_of_avg (indepSets V 𝒢) (hcProb V 𝒢 t)
      (fun Y _ => hcProb_nonneg h𝒢 ht0 ht1 Y) (sum_hcProb h𝒢 ht0 ht1)
      h𝒢 hq.le (residualMin 𝒢) (fun Y hY _ => residualMin_isCover hY)
  have hmul : hcPartition V 𝒢 t *
        (∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y)) ≤
      q * (hcPartition V 𝒢 t * expectedBlocked V 𝒢 t) := by
    rw [hcPartition_mul_avg_coverWeight_eq h𝒢 ht0 ht1,
      hcPartition_mul_expectedBlocked_eq h𝒢 ht0 ht1, Finset.mul_sum]
    refine Finset.sum_le_sum fun Z hZ => ?_
    have hτ : (commonInter V 𝒢 Z).card ≤ 1 := commonInter_card_le hbound hZ
    have hZcard : 1 ≤ Z.card := card_pos_of_mem_sdiff_indepSets h𝒢 hZ
    have hpow : (activity t) ^ Z.card = (activity t) ^ (Z.card - 1) * activity t := by
      conv_lhs => rw [← Nat.sub_add_cancel hZcard, pow_succ]
    interval_cases hcard : (commonInter V 𝒢 Z).card
    · simp
    · simp only [pow_one, add_sub_cancel_left, Nat.cast_one, one_mul]
      rw [hpow]
      field_simp [hact_pos.ne']
      exact le_rfl
  have hdiv : minCoverWeight V 𝒢 q ≤ q * expectedBlocked V 𝒢 t := by
    refine havg.trans (le_of_mul_le_mul_left ?_ hZpos)
    linarith
  rwa [div_le_iff₀ hq, mul_comm]

private lemma smallEdge_uDeriv_lower_bound
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {q u : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 2 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hq : 0 < q) (hu : 0 < u) :
    ((((r₀ : ℝ) - 1) * q / u) / (Real.exp (((r₀ : ℝ) - 1) * q / u) - 1)) *
        (minCoverWeight V 𝒢 q / q) ≤
      expectedBlocked V 𝒢 (1 - Real.exp (-u)) := by
  set t := 1 - Real.exp (-u)
  set a := ((r₀ : ℝ) - 1) * q
  have hr₀m1_pos : (0 : ℝ) < (r₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
    linarith
  have ha_pos : 0 < a := mul_pos hr₀m1_pos hq
  have ht0 : 0 < t := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu))
  have ht1 : t < 1 := sub_lt_self 1 (Real.exp_pos (-u))
  have hZpos : 0 < hcPartition V 𝒢 t := hcPartition_pos h𝒢 ht0 ht1
  have hact_pos : 0 < activity t := activity_pos ht0 ht1
  have hact_ge : u ≤ activity t := by
    rw [activity_one_sub_exp_neg]
    linarith [Real.add_one_le_exp u]
  have hw_le : a / activity t ≤ a / u := div_le_div_of_nonneg_left ha_pos.le hu hact_ge
  have hphi_le : (Real.exp (a / activity t) - 1) / (a / activity t) ≤
      (Real.exp (a / u) - 1) / (a / u) :=
    monotoneOn_exp_sub_one_div (div_pos ha_pos hact_pos) (div_pos ha_pos hu) hw_le
  have havg : minCoverWeight V 𝒢 q ≤
      ∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y) :=
    minCoverWeight_le_of_avg (indepSets V 𝒢) (hcProb V 𝒢 t)
      (fun Y _ => hcProb_nonneg h𝒢 ht0 ht1 Y) (sum_hcProb h𝒢 ht0 ht1)
      h𝒢 hq.le (residualMin 𝒢) (fun Y hY _ => residualMin_isCover hY)
  have hmul : hcPartition V 𝒢 t *
        (∑ Y ∈ indepSets V 𝒢, hcProb V 𝒢 t Y * coverWeight q (residualMin 𝒢 Y)) ≤
      ((Real.exp (a / u) - 1) / (a / u)) * q * (hcPartition V 𝒢 t * expectedBlocked V 𝒢 t) := by
    rw [hcPartition_mul_avg_coverWeight_eq h𝒢 ht0 ht1,
      hcPartition_mul_expectedBlocked_eq h𝒢 ht0 ht1, Finset.mul_sum]
    refine Finset.sum_le_sum fun Z hZ => ?_
    have hτ : (commonInter V 𝒢 Z).card ≤ r₀ := commonInter_card_le hbound hZ
    have hZcard : 1 ≤ Z.card := card_pos_of_mem_sdiff_indepSets h𝒢 hZ
    have halg := one_add_pow_sub_one_le_sharp (div_pos hq hact_pos) hr₀ hτ
    have hpow : (activity t) ^ Z.card = (activity t) ^ (Z.card - 1) * activity t := by
      conv_lhs => rw [← Nat.sub_add_cancel hZcard, pow_succ]
    have harg : ((r₀ : ℝ) - 1) * (q / activity t) = a / activity t := by ring
    rw [harg] at halg
    calc (activity t) ^ Z.card * ((1 + q / activity t) ^ (commonInter V 𝒢 Z).card - 1)
        ≤ (activity t) ^ Z.card *
            (((commonInter V 𝒢 Z).card : ℝ) * (q / activity t) *
              ((Real.exp (a / activity t) - 1) / (a / activity t))) :=
          mul_le_mul_of_nonneg_left halg (pow_nonneg hact_pos.le _)
      _ ≤ (activity t) ^ Z.card *
            (((commonInter V 𝒢 Z).card : ℝ) * (q / activity t) *
              ((Real.exp (a / u) - 1) / (a / u))) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hact_pos.le _)
          exact mul_le_mul_of_nonneg_left hphi_le
            (mul_nonneg (Nat.cast_nonneg _) (div_pos hq hact_pos).le)
      _ = ((Real.exp (a / u) - 1) / (a / u)) * q *
            (((commonInter V 𝒢 Z).card : ℝ) * (activity t) ^ (Z.card - 1)) := by
          rw [hpow]
          field_simp [hact_pos.ne']
  have hdiv : minCoverWeight V 𝒢 q ≤
      ((Real.exp (a / u) - 1) / (a / u)) * q * expectedBlocked V 𝒢 t := by
    refine havg.trans (le_of_mul_le_mul_left ?_ hZpos)
    linarith
  have hau_pos : 0 < a / u := div_pos ha_pos hu
  have hexp_sub_pos : 0 < Real.exp (a / u) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hau_pos)
  have hcoef_pos : 0 < (a / u) / (Real.exp (a / u) - 1) := div_pos hau_pos hexp_sub_pos
  have h1 : ((a / u) / (Real.exp (a / u) - 1)) * (minCoverWeight V 𝒢 q / q) ≤
      ((a / u) / (Real.exp (a / u) - 1)) *
        ((((Real.exp (a / u) - 1) / (a / u)) * q * expectedBlocked V 𝒢 t) / q) :=
    mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hdiv hq.le) hcoef_pos.le
  have hsimp : ((a / u) / (Real.exp (a / u) - 1)) *
      ((((Real.exp (a / u) - 1) / (a / u)) * q * expectedBlocked V 𝒢 t) / q) =
      expectedBlocked V 𝒢 t := by
    field_simp [hq.ne', hau_pos.ne', hexp_sub_pos.ne']
  linarith

private lemma negLogIndep_u_eq {V : Finset α} {𝒢 : Finset (Finset α)}
    (h𝒢 : IsHypergraphOn V 𝒢) {u : ℝ} (hu : 0 ≤ u) :
    negLogIndep V 𝒢 (1 - Real.exp (-u)) =
      (V.card : ℝ) * u - Real.log (∑ Y ∈ indepSets V 𝒢, (Real.exp u - 1) ^ Y.card) := by
  have hlt1 : 1 - Real.exp (-u) < 1 := sub_lt_self 1 (Real.exp_pos (-u))
  have hact : 0 ≤ Real.exp u - 1 := by linarith [Real.one_le_exp hu]
  have hZge1 : 1 ≤ ∑ Y ∈ indepSets V 𝒢, (Real.exp u - 1) ^ Y.card := by
    calc (1 : ℝ) = (Real.exp u - 1) ^ (∅ : Finset α).card := by simp
      _ ≤ ∑ Y ∈ indepSets V 𝒢, (Real.exp u - 1) ^ Y.card :=
        Finset.single_le_sum (fun Y _ => pow_nonneg hact Y.card) (empty_mem_indepSets h𝒢)
  have hZpos : 0 < ∑ Y ∈ indepSets V 𝒢, (Real.exp u - 1) ^ Y.card := lt_of_lt_of_le zero_lt_one hZge1
  unfold negLogIndep
  rw [indepProb_eq_mul_hcPartition V 𝒢 hlt1, hcPartition]
  simp only [activity_one_sub_exp_neg]
  have hsub : 1 - (1 - Real.exp (-u)) = Real.exp (-u) := by ring
  rw [hsub, Real.log_mul (pow_pos (Real.exp_pos (-u)) _).ne' hZpos.ne',
    Real.log_pow, Real.log_exp]
  ring

private lemma negLogIndep_zero {V : Finset α} {𝒢 : Finset (Finset α)}
    (h𝒢 : IsHypergraphOn V 𝒢) :
    negLogIndep V 𝒢 0 = 0 := by
  have h0 := negLogIndep_u_eq h𝒢 (le_rfl : (0 : ℝ) ≤ 0)
  simp only [neg_zero, Real.exp_zero, sub_self, mul_zero, zero_sub] at h0
  have hsum : ∑ Y ∈ indepSets V 𝒢, (0 : ℝ) ^ Y.card = 1 := by
    rw [Finset.sum_eq_single ∅]
    · simp
    · intro Y _ hYne
      exact zero_pow (Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hYne)).ne'
    · intro hemp
      exact absurd (empty_mem_indepSets h𝒢) hemp
  rw [h0, hsum, Real.log_one, neg_zero]

private lemma continuousOn_negLogIndep_u {V : Finset α} {𝒢 : Finset (Finset α)}
    (h𝒢 : IsHypergraphOn V 𝒢) :
    ContinuousOn (fun u : ℝ => negLogIndep V 𝒢 (1 - Real.exp (-u))) (Set.Ici 0) := by
  have hcont : ContinuousOn
      (fun u : ℝ => (V.card : ℝ) * u - Real.log (∑ Y ∈ indepSets V 𝒢, (Real.exp u - 1) ^ Y.card))
      (Set.Ici 0) := by
    refine (continuous_const.mul continuous_id).continuousOn.sub ?_
    refine ContinuousOn.log ?_ ?_
    · have hsum_cont : Continuous (fun u : ℝ => ∑ Y ∈ indepSets V 𝒢, (Real.exp u - 1) ^ Y.card) := by
        induction (indepSets V 𝒢) using Finset.induction_on with
        | empty => simpa using continuous_const
        | @insert A s hA ih =>
          have h1 : Continuous (fun u : ℝ => (Real.exp u - 1) ^ A.card) :=
            (Real.continuous_exp.sub continuous_const).pow A.card
          simp_rw [Finset.sum_insert hA]
          exact continuous_add.comp (h1.prodMk ih)
      exact hsum_cont.continuousOn
    · intro u hu
      have hact : 0 ≤ Real.exp u - 1 := by linarith [Real.one_le_exp hu]
      have hge1 : 1 ≤ ∑ Y ∈ indepSets V 𝒢, (Real.exp u - 1) ^ Y.card := by
        calc (1 : ℝ) = (Real.exp u - 1) ^ (∅ : Finset α).card := by simp
          _ ≤ ∑ Y ∈ indepSets V 𝒢, (Real.exp u - 1) ^ Y.card :=
            Finset.single_le_sum (fun Y _ => pow_nonneg hact Y.card) (empty_mem_indepSets h𝒢)
      linarith
  exact hcont.congr fun u hu => negLogIndep_u_eq h𝒢 hu

private lemma one_sub_half_le_div_exp_sub_one {w : ℝ} (hw : 0 < w) :
    1 - w / 2 ≤ w / (Real.exp w - 1) := by
  have hexp_pos : 0 < Real.exp w - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hw)
  rw [le_div_iff₀ hexp_pos]
  suffices hφ : 0 ≤ (w / 2 - 1) * Real.exp w + w / 2 + 1 by linarith
  have hmono : MonotoneOn (fun t : ℝ => (t / 2 - 1) * Real.exp t + t / 2 + 1) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact ((((continuous_id.div_const 2).sub continuous_const).mul Real.continuous_exp).add
        (continuous_id.div_const 2) |>.add continuous_const).continuousOn
    · intro t _
      have hd : HasDerivAt (fun s : ℝ => (s / 2 - 1) * Real.exp s + s / 2 + 1)
          (((1 / 2 : ℝ) * Real.exp t + (t / 2 - 1) * Real.exp t) + 1 / 2) t := by
        have h1 : HasDerivAt (fun s : ℝ => s / 2 - 1) (1 / 2) t :=
          ((hasDerivAt_id t).div_const 2).sub_const 1
        have h2 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
        simpa using ((h1.mul (Real.hasDerivAt_exp t)).add h2).add_const 1
      exact hd.differentiableAt.differentiableWithinAt
    · intro t _
      have hd : HasDerivAt (fun s : ℝ => (s / 2 - 1) * Real.exp s + s / 2 + 1)
          (((1 / 2 : ℝ) * Real.exp t + (t / 2 - 1) * Real.exp t) + 1 / 2) t := by
        have h1 : HasDerivAt (fun s : ℝ => s / 2 - 1) (1 / 2) t :=
          ((hasDerivAt_id t).div_const 2).sub_const 1
        have h2 : HasDerivAt (fun s : ℝ => s / 2) (1 / 2) t := (hasDerivAt_id t).div_const 2
        simpa using ((h1.mul (Real.hasDerivAt_exp t)).add h2).add_const 1
      rw [hd.deriv]
      linarith [exp_sub_one_mul_add_one_nonneg (w := t)]
  have h0 : ((0 : ℝ) / 2 - 1) * Real.exp 0 + 0 / 2 + 1 = 0 := by norm_num
  linarith [hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hw.le hw.le]

private lemma antitoneOn_one_add_log_div :
    AntitoneOn (fun y : ℝ => (1 + Real.log y) / y) (Set.Ici 1) := by
  refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
  · refine ContinuousOn.div ?_ continuousOn_id (fun y hy => ne_of_gt (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.1 hy)))
    exact continuousOn_const.add (Real.continuousOn_log.mono fun y hy => ne_of_gt (lt_of_lt_of_le zero_lt_one (Set.mem_Ici.1 hy)))
  · intro y hy
    rw [interior_Ici] at hy
    have hy1 : 1 < y := hy
    have hy_ne : y ≠ 0 := by linarith
    have hd : HasDerivAt (fun t : ℝ => (1 + Real.log t) / t)
        (((y⁻¹) * y - (1 + Real.log y) * 1) / y ^ 2) y :=
      ((Real.hasDerivAt_log hy_ne).const_add 1).div (hasDerivAt_id y) hy_ne
    exact hd.differentiableAt.differentiableWithinAt
  · intro y hy
    rw [interior_Ici] at hy
    have hy1 : 1 < y := hy
    have hy_ne : y ≠ 0 := by linarith
    have hd : HasDerivAt (fun t : ℝ => (1 + Real.log t) / t)
        (((y⁻¹) * y - (1 + Real.log y) * 1) / y ^ 2) y :=
      ((Real.hasDerivAt_log hy_ne).const_add 1).div (hasDerivAt_id y) hy_ne
    rw [hd.deriv, inv_mul_cancel₀ hy_ne]
    refine div_nonpos_of_nonpos_of_nonneg ?_ (sq_nonneg y)
    have hlog : 0 ≤ Real.log y := Real.log_nonneg hy1.le
    linarith

private lemma one_add_log_div_lt_one {y : ℝ} (hy : 1 < y) :
    (1 + Real.log y) / y < 1 := by
  have hy_pos : 0 < y := by linarith
  rw [div_lt_one hy_pos]
  linarith [Real.log_lt_sub_one_of_pos hy_pos hy.ne']

private lemma one_add_log_div_pos {y : ℝ} (hy : 1 < y) :
    0 < (1 + Real.log y) / y :=
  div_pos (by linarith [Real.log_pos hy]) (by linarith)

private lemma neg_log_one_sub_gt {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ρ < - Real.log (1 - ρ) := by
  have h1 : 1 - ρ < Real.exp (-ρ) := by
    have := Real.add_one_lt_exp (neg_ne_zero.2 hρ0.ne')
    linarith
  have h2 : Real.log (1 - ρ) < Real.log (Real.exp (-ρ)) :=
    Real.log_lt_log (sub_pos.2 hρ1) h1
  rw [Real.log_exp] at h2
  linarith

private lemma log_lt_of_pow_sum_gt {x b : ℝ} {n m : ℕ}
    (hx : 0 < x) (hb : 0 ≤ b) (hm : 0 < m)
    (hgt : x < (∑ k ∈ Finset.range n, (b / (m : ℝ)) ^ k / (k.factorial : ℝ)) ^ m) :
    Real.log x < b := by
  rw [Real.log_lt_iff_lt_exp hx]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 hm
  have hbm_nonneg : 0 ≤ b / (m : ℝ) := div_nonneg hb hm_pos.le
  have hsum_nonneg : 0 ≤ ∑ k ∈ Finset.range n, (b / (m : ℝ)) ^ k / (k.factorial : ℝ) :=
    Finset.sum_nonneg fun k _ => div_nonneg (pow_nonneg hbm_nonneg k) (Nat.cast_nonneg _)
  have hsum_le : ∑ k ∈ Finset.range n, (b / (m : ℝ)) ^ k / (k.factorial : ℝ) ≤
      Real.exp (b / (m : ℝ)) := Real.sum_le_exp_of_nonneg hbm_nonneg n
  have hpow_le : (∑ k ∈ Finset.range n, (b / (m : ℝ)) ^ k / (k.factorial : ℝ)) ^ m ≤
      (Real.exp (b / (m : ℝ))) ^ m := pow_le_pow_left₀ hsum_nonneg hsum_le m
  have hexp_eq : (Real.exp (b / (m : ℝ))) ^ m = Real.exp b := by
    rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm_pos.ne']
  linarith

/-- The $[0/1]$-Padé antiderivative $f_0(a, u) = \frac{a u}{a + u} e^{-a / u}$ for $u > 0$,
extended by $0$ for $u \le 0$. -/
private noncomputable def padeAntideriv (a u : ℝ) : ℝ :=
  if u ≤ 0 then 0 else (a * u / (a + u)) * Real.exp (-a / u)

private lemma padeAntideriv_pos_eq {a u : ℝ} (hu : 0 < u) :
    padeAntideriv a u = (a * u / (a + u)) * Real.exp (-a / u) :=
  ite_eq_right (not_le.2 hu)

private lemma padeAntideriv_nonneg {a u : ℝ} (ha : 0 < a) :
    0 ≤ padeAntideriv a u := by
  unfold padeAntideriv
  split_ifs with h
  · exact le_rfl
  · push Not at h
    exact mul_nonneg (div_nonneg (mul_nonneg ha.le h.le) (by linarith)) (Real.exp_pos _).le

private lemma padeAntideriv_le_self {a u : ℝ} (ha : 0 < a) (hu : 0 ≤ u) :
    padeAntideriv a u ≤ u := by
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp [padeAntideriv]
  · rw [padeAntideriv_pos_eq hpos]
    have h1 : a * u / (a + u) ≤ u := by
      rw [div_le_iff₀ (by linarith)]
      nlinarith
    have h2 : Real.exp (-a / u) ≤ 1 :=
      Real.exp_le_one_iff.2 (div_nonpos_of_nonpos_of_nonneg (by linarith) hpos.le)
    calc (a * u / (a + u)) * Real.exp (-a / u)
        ≤ u * 1 := mul_le_mul h1 h2 (Real.exp_pos _).le hpos.le
      _ = u := mul_one u

private lemma hasDerivAt_padeAntideriv {a u : ℝ} (ha : 0 < a) (hu : 0 < u) :
    HasDerivAt (padeAntideriv a)
      ((a / u) * (a * (a + 2 * u) / (a + u) ^ 2) * Real.exp (-a / u)) u := by
  have heq : padeAntideriv a =ᶠ[nhds u] fun t : ℝ => (a * t / (a + t)) * Real.exp (-a / t) := by
    filter_upwards [eventually_gt_nhds hu] with t ht
    exact padeAntideriv_pos_eq ht
  refine HasDerivAt.congr_of_eventuallyEq ?_ heq
  have hau_ne : a + u ≠ 0 := by linarith
  have hu_ne : u ≠ 0 := hu.ne'
  have h1 : HasDerivAt (fun t : ℝ => a * t / (a + t))
      ((a * (a + u) - a * u * 1) / (a + u) ^ 2) u := by
    have hnum : HasDerivAt (fun t : ℝ => a * t) a u := by
      simpa using (hasDerivAt_id u).const_mul a
    have hden : HasDerivAt (fun t : ℝ => a + t) 1 u := by
      simpa using (hasDerivAt_id u).const_add a
    exact hnum.div hden hau_ne
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (-a / t))
      (Real.exp (-a / u) * (a / u ^ 2)) u := by
    have harg : HasDerivAt (fun t : ℝ => -a / t) (a / u ^ 2) u := by
      have := (hasDerivAt_inv hu_ne).const_mul (-a)
      convert this using 1
      · ext t; ring
      · ring
    exact harg.exp
  convert h1.mul h2 using 1
  field_simp [hau_ne, hu_ne]
  ring

private lemma continuousOn_padeAntideriv {a : ℝ} (ha : 0 < a) :
    ContinuousOn (padeAntideriv a) (Set.Ici 0) := by
  intro u hu
  rcases eq_or_lt_of_le (Set.mem_Ici.1 hu) with rfl | hpos
  · rw [Metric.continuousWithinAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx hdist => ?_⟩
    have hx0 : 0 ≤ x := Set.mem_Ici.1 hx
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hx0] at hdist
    have h0 : padeAntideriv a 0 = 0 := by simp [padeAntideriv]
    rw [h0, Real.dist_eq, sub_zero, abs_of_nonneg (padeAntideriv_nonneg ha)]
    exact (padeAntideriv_le_self ha hx0).trans_lt hdist
  · exact (hasDerivAt_padeAntideriv ha hpos).continuousAt.continuousWithinAt

private lemma monotoneOn_padeAntideriv {a : ℝ} (ha : 0 < a) :
    MonotoneOn (padeAntideriv a) (Set.Ici 0) := by
  refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (continuousOn_padeAntideriv ha) ?_ ?_
  · intro u hu
    rw [interior_Ici] at hu
    exact (hasDerivAt_padeAntideriv ha hu).differentiableAt.differentiableWithinAt
  · intro u hu
    rw [interior_Ici] at hu
    have hu_pos : 0 < u := hu
    rw [(hasDerivAt_padeAntideriv ha hu_pos).deriv]
    positivity

/-! ### Main Lemma 2.2(2) Theorems -/

/-- Lemma 2.2(2)(a) (Exact rank-$1$ case):
if every edge of $\mathcal{G}$ has size $1$, $M_\rho(\mathcal{G}) \ge \frac{-\ln(1-\rho)}{q} \tau_q(\mathcal{G})$. -/
theorem smallEdge_rank_one
    {V : Finset α} {𝒢 : Finset (Finset α)} {q ρ : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hbound : ∀ E ∈ 𝒢, E.card ≤ 1)
    (hq : 0 < q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q ≤ negLogIndep V 𝒢 ρ := by
  set u₂ := - Real.log (1 - ρ)
  have hu₂_pos : 0 < u₂ := lt_trans hρ0 (neg_log_one_sub_gt hρ0 hρ1)
  have h1exp : 1 - Real.exp (-u₂) = ρ := by
    simp only [u₂, neg_neg, Real.exp_log (sub_pos.2 hρ1)]
    ring
  set c := minCoverWeight V 𝒢 q / q
  set g : ℝ → ℝ := fun u => negLogIndep V 𝒢 (1 - Real.exp (-u)) - c * u
  have hmono : MonotoneOn g (Set.Icc 0 u₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u₂) ?_ ?_ ?_
    · refine ((continuousOn_negLogIndep_u h𝒢).mono Set.Icc_subset_Ici_self).sub ?_
      exact (continuous_const.mul continuous_id).continuousOn
    · intro u hu
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := hu.1
      have hd : HasDerivAt g (expectedBlocked V 𝒢 (1 - Real.exp (-u)) - c) u := by
        have hlin : HasDerivAt (fun x : ℝ => c * x) c u := by
          simpa using (hasDerivAt_id u).const_mul c
        exact (hasDerivAt_negLogIndep_u h𝒢 hu_pos).sub hlin
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := hu.1
      have hd : HasDerivAt g (expectedBlocked V 𝒢 (1 - Real.exp (-u)) - c) u := by
        have hlin : HasDerivAt (fun x : ℝ => c * x) c u := by
          simpa using (hasDerivAt_id u).const_mul c
        exact (hasDerivAt_negLogIndep_u h𝒢 hu_pos).sub hlin
      rw [hd.deriv]
      linarith [smallEdge_uDeriv_lower_bound_rank_one h𝒢 hbound hq hu_pos]
  have hle : g 0 ≤ g u₂ := hmono ⟨le_rfl, hu₂_pos.le⟩ ⟨hu₂_pos.le, le_rfl⟩ hu₂_pos.le
  have hg0 : g 0 = 0 := by simp [g, negLogIndep_zero h𝒢]
  have hgu₂ : g u₂ = negLogIndep V 𝒢 ρ - c * u₂ := by simp [g, h1exp]
  rw [hg0, hgu₂] at hle
  have : c * u₂ ≤ negLogIndep V 𝒢 ρ := by linarith
  calc (- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q
      = c * u₂ := by simp only [c, u₂]; ring
    _ ≤ negLogIndep V 𝒢 ρ := this

/-- Lemma 2.2(2)(a) (Halved small-edge multiplier):
for every $r_0 \ge 1$, $K_{\mathrm{sr}} > 1/2$, and $\rho \ge K_{\mathrm{sr}} r_0 q$,
$$M_\rho(\mathcal{G}) \ge \Bigl(1 - \frac{1 + \ln(2 K_{\mathrm{sr}})}{2 K_{\mathrm{sr}}}\Bigr)
  \frac{-\ln(1 - \rho)}{q}\,\tau_q(\mathcal{G}).$$ -/
theorem smallEdge_halved_bound
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {q K_sr ρ : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hq : 0 < q) (hK : (1 / 2 : ℝ) < K_sr)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hgap : K_sr * (r₀ : ℝ) * q ≤ ρ) :
    (1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr)) * (- Real.log (1 - ρ) / q) *
        minCoverWeight V 𝒢 q ≤
      negLogIndep V 𝒢 ρ := by
  by_cases hr₁ : r₀ = 1
  · subst hr₁
    have hrank1 := smallEdge_rank_one h𝒢 hbound hq hρ0 hρ1
    have h2K : 1 < 2 * K_sr := by linarith
    have hcoef : 1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr) ≤ 1 := by
      linarith [one_add_log_div_pos h2K]
    have hfac_nonneg : 0 ≤ (- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q := by
      have hu₂ : 0 < - Real.log (1 - ρ) := lt_trans hρ0 (neg_log_one_sub_gt hρ0 hρ1)
      exact mul_nonneg (div_pos hu₂ hq).le (minCoverWeight_nonneg hq.le)
    calc (1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr)) * (- Real.log (1 - ρ) / q) *
          minCoverWeight V 𝒢 q
        = (1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr)) *
            ((- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q) := by ring
      _ ≤ 1 * ((- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q) :=
          mul_le_mul_of_nonneg_right hcoef hfac_nonneg
      _ ≤ negLogIndep V 𝒢 ρ := by linarith
  · have hr₂ : 2 ≤ r₀ := by omega
    have hr₀m1_pos : (0 : ℝ) < (r₀ : ℝ) - 1 := by
      have : (2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₂
      linarith
    set a := ((r₀ : ℝ) - 1) * q
    set u₁ := a / 2
    set u₂ := - Real.log (1 - ρ)
    set c := minCoverWeight V 𝒢 q / q
    have ha_pos : 0 < a := mul_pos hr₀m1_pos hq
    have hu₁_pos : 0 < u₁ := half_pos ha_pos
    have hρ_lt_u₂ : ρ < u₂ := neg_log_one_sub_gt hρ0 hρ1
    have h2K_gt1 : 1 < 2 * K_sr := by linarith
    have hratio : 2 * K_sr ≤ u₂ / u₁ := by
      rw [le_div_iff₀ hu₁_pos]
      have h1 : 2 * K_sr * u₁ = K_sr * ((r₀ : ℝ) - 1) * q := by simp only [u₁, a]; ring
      have h2 : K_sr * ((r₀ : ℝ) - 1) * q ≤ K_sr * (r₀ : ℝ) * q := by
        have hK_pos : 0 < K_sr := by linarith
        nlinarith
      linarith
    have hu₁_lt_u₂ : u₁ < u₂ := by
      have : 1 < u₂ / u₁ := lt_of_lt_of_le h2K_gt1 hratio
      rwa [one_lt_div hu₁_pos] at this
    set g : ℝ → ℝ := fun u =>
      negLogIndep V 𝒢 (1 - Real.exp (-u)) - c * (u - u₁ * Real.log u)
    have hmono : MonotoneOn g (Set.Icc u₁ u₂) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc u₁ u₂) ?_ ?_ ?_
      · refine ((continuousOn_negLogIndep_u h𝒢).mono fun u (hu : u ∈ Set.Icc u₁ u₂) => le_trans hu₁_pos.le hu.1).sub ?_
        refine ContinuousOn.mul continuousOn_const ?_
        refine continuousOn_id.sub (ContinuousOn.mul continuousOn_const ?_)
        exact Real.continuousOn_log.mono fun u (hu : u ∈ Set.Icc u₁ u₂) => ne_of_gt (lt_of_lt_of_le hu₁_pos hu.1)
      · intro u hu
        rw [interior_Icc] at hu
        have hu_pos : 0 < u := lt_trans hu₁_pos hu.1
        have hd : HasDerivAt g
            (expectedBlocked V 𝒢 (1 - Real.exp (-u)) - c * (1 - u₁ * u⁻¹)) u := by
          have hd_log : HasDerivAt (fun t : ℝ => u₁ * Real.log t) (u₁ * u⁻¹) u :=
            (Real.hasDerivAt_log hu_pos.ne').const_mul u₁
          have hd_lin : HasDerivAt (fun t : ℝ => t - u₁ * Real.log t) (1 - u₁ * u⁻¹) u :=
            (hasDerivAt_id u).sub hd_log
          exact (hasDerivAt_negLogIndep_u h𝒢 hu_pos).sub (hd_lin.const_mul c)
        exact hd.differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Icc] at hu
        have hu_pos : 0 < u := lt_trans hu₁_pos hu.1
        have hd : HasDerivAt g
            (expectedBlocked V 𝒢 (1 - Real.exp (-u)) - c * (1 - u₁ * u⁻¹)) u := by
          have hd_log : HasDerivAt (fun t : ℝ => u₁ * Real.log t) (u₁ * u⁻¹) u :=
            (Real.hasDerivAt_log hu_pos.ne').const_mul u₁
          have hd_lin : HasDerivAt (fun t : ℝ => t - u₁ * Real.log t) (1 - u₁ * u⁻¹) u :=
            (hasDerivAt_id u).sub hd_log
          exact (hasDerivAt_negLogIndep_u h𝒢 hu_pos).sub (hd_lin.const_mul c)
        rw [hd.deriv]
        have hstep1 := smallEdge_uDeriv_lower_bound h𝒢 hr₂ hbound hq hu_pos
        have hstep2 := one_sub_half_le_div_exp_sub_one (div_pos ha_pos hu_pos)
        have hc_nonneg : 0 ≤ c := div_nonneg (minCoverWeight_nonneg hq.le) hq.le
        have hrew : 1 - u₁ * u⁻¹ = 1 - (a / u) / 2 := by
          simp only [u₁]
          field_simp [hu_pos.ne']
        rw [hrew]
        have hmul_le : c * (1 - (a / u) / 2) ≤
            ((a / u) / (Real.exp (a / u) - 1)) * c := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_right hstep2 hc_nonneg
        linarith
    have hle : g u₁ ≤ g u₂ := hmono ⟨le_rfl, hu₁_lt_u₂.le⟩ ⟨hu₁_lt_u₂.le, le_rfl⟩ hu₁_lt_u₂.le
    have h1exp : 1 - Real.exp (-u₂) = ρ := by
      simp only [u₂, neg_neg, Real.exp_log (sub_pos.2 hρ1)]
      ring
    have hu₁_nonneg : 0 ≤ negLogIndep V 𝒢 (1 - Real.exp (-u₁)) := by
      have ht0 : 0 < 1 - Real.exp (-u₁) := sub_pos.2 (Real.exp_lt_one_iff.2 (neg_lt_zero.2 hu₁_pos))
      have ht1 : 1 - Real.exp (-u₁) < 1 := sub_lt_self 1 (Real.exp_pos (-u₁))
      exact negLogIndep_nonneg h𝒢 ht0 ht1
    have hdiff : (u₂ - u₁ * Real.log u₂) - (u₁ - u₁ * Real.log u₁) =
        u₂ * (1 - (1 + Real.log (u₂ / u₁)) / (u₂ / u₁)) := by
      have hu₂_pos : 0 < u₂ := lt_trans hu₁_pos hu₁_lt_u₂
      rw [Real.log_div hu₂_pos.ne' hu₁_pos.ne']
      field_simp [hu₁_pos.ne', hu₂_pos.ne']
      ring
    have hanti : (1 + Real.log (u₂ / u₁)) / (u₂ / u₁) ≤
        (1 + Real.log (2 * K_sr)) / (2 * K_sr) :=
      antitoneOn_one_add_log_div h2K_gt1.le (le_trans h2K_gt1.le hratio) hratio
    have hcoef_le : 1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr) ≤
        1 - (1 + Real.log (u₂ / u₁)) / (u₂ / u₁) := by linarith
    have hcu₂_nonneg : 0 ≤ c * u₂ :=
      mul_nonneg (div_nonneg (minCoverWeight_nonneg hq.le) hq.le) (lt_trans hu₁_pos hu₁_lt_u₂).le
    have hmain : c * (u₂ * (1 - (1 + Real.log (u₂ / u₁)) / (u₂ / u₁))) ≤ negLogIndep V 𝒢 ρ := by
      simp only [g, h1exp] at hle
      have : c * ((u₂ - u₁ * Real.log u₂) - (u₁ - u₁ * Real.log u₁)) ≤
          negLogIndep V 𝒢 ρ - negLogIndep V 𝒢 (1 - Real.exp (-u₁)) := by linarith
      rw [hdiff] at this
      linarith
    calc (1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr)) * (- Real.log (1 - ρ) / q) *
          minCoverWeight V 𝒢 q
        = (c * u₂) * (1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr)) := by
          simp only [c, u₂]; ring
      _ ≤ (c * u₂) * (1 - (1 + Real.log (u₂ / u₁)) / (u₂ / u₁)) :=
          mul_le_mul_of_nonneg_left hcoef_le hcu₂_nonneg
      _ = c * (u₂ * (1 - (1 + Real.log (u₂ / u₁)) / (u₂ / u₁))) := by ring
      _ ≤ negLogIndep V 𝒢 ρ := hmain

/-- Positivity and $> 1$ bound for $M(K_{\mathrm{sr}})$ whenever $K_{\mathrm{sr}} \ge 2$. -/
theorem smallEdgeMult_gt_one {K_sr : ℝ} (hK : 2 ≤ K_sr) :
    1 < smallEdgeMult K_sr := by
  unfold smallEdgeMult
  have h2K : 1 < 2 * K_sr := by linarith
  have hpos : 0 < 1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr) :=
    sub_pos.2 (one_add_log_div_lt_one h2K)
  have hlt1 : 1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr) < 1 :=
    sub_lt_self 1 (one_add_log_div_pos h2K)
  exact one_lt_inv_iff₀.2 ⟨hpos, hlt1⟩

/-- Monotonicity: $K_1 \le K_2$ (with $2 \le K_1$) implies $M(K_2) \le M(K_1)$. -/
theorem smallEdgeMult_anti {K₁ K₂ : ℝ} (hK₁ : 2 ≤ K₁) (hle : K₁ ≤ K₂) :
    smallEdgeMult K₂ ≤ smallEdgeMult K₁ := by
  unfold smallEdgeMult
  have h2K₁ : 1 < 2 * K₁ := by linarith
  have h2K₂ : 2 * K₁ ≤ 2 * K₂ := by linarith
  have hpos₁ : 0 < 1 - (1 + Real.log (2 * K₁)) / (2 * K₁) :=
    sub_pos.2 (one_add_log_div_lt_one h2K₁)
  have hanti := antitoneOn_one_add_log_div h2K₁.le (le_trans h2K₁.le h2K₂) h2K₂
  exact inv_anti₀ hpos₁ (by linarith)

/-- Lemma 2.2(2)(a) rewritten in cover-weight upper-bound form:
$\tau_q(\mathcal{G}) \le M(K_{\mathrm{sr}}) q \frac{M_\rho(\mathcal{G})}{-\ln(1 - \rho)}$. -/
theorem smallEdge_mult_bound
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {q K_sr ρ : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hq : 0 < q) (hK : 2 ≤ K_sr)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hgap : K_sr * (r₀ : ℝ) * q ≤ ρ) :
    minCoverWeight V 𝒢 q ≤
      smallEdgeMult K_sr * q * (negLogIndep V 𝒢 ρ / (- Real.log (1 - ρ))) := by
  have hhalved := smallEdge_halved_bound h𝒢 hr₀ hbound hq (by linarith) hρ0 hρ1 hgap
  have h2K : 1 < 2 * K_sr := by linarith
  have hden_pos : 0 < 1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr) :=
    sub_pos.2 (one_add_log_div_lt_one h2K)
  have hu₂_pos : 0 < - Real.log (1 - ρ) := lt_trans hρ0 (neg_log_one_sub_gt hρ0 hρ1)
  have hM_pos : 0 < smallEdgeMult K_sr := lt_trans zero_lt_one (smallEdgeMult_gt_one hK)
  have hstep : minCoverWeight V 𝒢 q * ((1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr)) *
        (- Real.log (1 - ρ) / q)) ≤ negLogIndep V 𝒢 ρ := by linarith
  have hprod_pos : 0 < (1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr)) * (- Real.log (1 - ρ) / q) :=
    mul_pos hden_pos (div_pos hu₂_pos hq)
  rw [← le_div_iff₀ hprod_pos] at hstep
  refine hstep.trans_eq ?_
  unfold smallEdgeMult
  field_simp [hden_pos.ne', hu₂_pos.ne', hq.ne']

/-- Lemma 2.2(2)(a)(i): $M(100) < 1.0326$. -/
theorem smallEdgeMult_100_lt : smallEdgeMult 100 < (1.0326 : ℝ) := by
  unfold smallEdgeMult
  have hlog : Real.log 200 < (531 / 100 : ℝ) := by
    refine log_lt_of_pow_sum_gt (n := 5) (m := 8) (by norm_num) (by norm_num) (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h200 : (2 : ℝ) * 100 = 200 := by norm_num
  rw [h200]
  have hden_pos : 0 < 1 - (1 + Real.log 200) / 200 := by linarith
  rw [inv_lt_comm₀ hden_pos (by norm_num)]
  linarith

/-- Lemma 2.2(2)(a)(i): $M(30) < 1.0928$. -/
theorem smallEdgeMult_30_lt : smallEdgeMult 30 < (1.0928 : ℝ) := by
  unfold smallEdgeMult
  have hlog : Real.log 60 < (4095 / 1000 : ℝ) := by
    refine log_lt_of_pow_sum_gt (n := 6) (m := 8) (by norm_num) (by norm_num) (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have h60 : (2 : ℝ) * 30 = 60 := by norm_num
  rw [h60]
  have hden_pos : 0 < 1 - (1 + Real.log 60) / 60 := by linarith
  rw [inv_lt_comm₀ hden_pos (by norm_num)]
  linarith

/-- Lemma 2.2(2)(a)(ii): at $K_{\mathrm{sr}} = 5$, $\rho \ge 5 r_0 q$ implies
$M_\rho(\mathcal{G}) \ge \frac{2(-\ln(1-\rho))}{3 q} \tau_q(\mathcal{G})$. -/
theorem smallEdge_linear_5r
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {q ρ : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hq : 0 < q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hgap : 5 * (r₀ : ℝ) * q ≤ ρ) :
    (2 * (- Real.log (1 - ρ)) / (3 * q)) * minCoverWeight V 𝒢 q ≤ negLogIndep V 𝒢 ρ := by
  have hhalved := smallEdge_halved_bound h𝒢 hr₀ hbound hq (by norm_num : (1 / 2 : ℝ) < 5) hρ0 hρ1 hgap
  have hlog : Real.log 10 < (7 / 3 : ℝ) := by
    refine log_lt_of_pow_sum_gt (n := 5) (m := 4) (by norm_num) (by norm_num) (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hcoef : (2 / 3 : ℝ) ≤ 1 - (1 + Real.log (2 * 5)) / (2 * 5) := by
    have h10 : (2 : ℝ) * 5 = 10 := by norm_num
    rw [h10]
    linarith
  have hfac_nonneg : 0 ≤ (- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q := by
    have hu₂ : 0 < - Real.log (1 - ρ) := lt_trans hρ0 (neg_log_one_sub_gt hρ0 hρ1)
    exact mul_nonneg (div_pos hu₂ hq).le (minCoverWeight_nonneg hq.le)
  calc (2 * (- Real.log (1 - ρ)) / (3 * q)) * minCoverWeight V 𝒢 q
      = (2 / 3 : ℝ) * ((- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q) := by ring
    _ ≤ (1 - (1 + Real.log (2 * 5)) / (2 * 5)) *
          ((- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q) :=
        mul_le_mul_of_nonneg_right hcoef hfac_nonneg
    _ = (1 - (1 + Real.log (2 * 5)) / (2 * 5)) * (- Real.log (1 - ρ) / q) *
          minCoverWeight V 𝒢 q := by ring
    _ ≤ negLogIndep V 𝒢 ρ := hhalved

/-- Lemma 2.2(2)(a)(iii): for $\varepsilon \in (0, 1/3]$ and $K_{\mathrm{sr}} \ge \frac{2}{\varepsilon}\ln(e/\varepsilon)$,
$1 - \frac{1 + \ln(2 K_{\mathrm{sr}})}{2 K_{\mathrm{sr}}} \ge 1 - \varepsilon$. -/
theorem smallEdge_eps_bound
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {q ε K_sr ρ : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hq : 0 < q) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    (hK : (2 / ε) * Real.log (Real.exp 1 / ε) ≤ K_sr)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hgap : K_sr * (r₀ : ℝ) * q ≤ ρ) :
    ((1 - ε) * (- Real.log (1 - ρ)) / q) * minCoverWeight V 𝒢 q ≤ negLogIndep V 𝒢 ρ := by
  set t := Real.log (Real.exp 1 / ε)
  have ht_gt1 : 1 < t := by
    have h1 : Real.exp 1 < Real.exp 1 / ε := by
      rw [lt_div_iff₀ hε0]
      nlinarith [Real.exp_pos 1]
    have h2 : Real.log (Real.exp 1) < Real.log (Real.exp 1 / ε) :=
      Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt1
  set x₀ := (4 / ε) * t
  have hx₀_gt1 : 1 < x₀ := by
    have h4ε : 12 ≤ 4 / ε := by rw [le_div_iff₀ hε0]; linarith
    nlinarith
  have hx₀_ge1 : 1 ≤ x₀ := hx₀_gt1.le
  have hx₀_le : x₀ ≤ 2 * K_sr := by
    have : x₀ = 2 * ((2 / ε) * t) := by simp only [x₀]; ring
    linarith
  have hK_gt : (1 / 2 : ℝ) < K_sr := by linarith
  have hhalved := smallEdge_halved_bound h𝒢 hr₀ hbound hq hK_gt hρ0 hρ1 hgap
  have hlog4 : Real.log 4 < 2 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    have hsq : (4 : ℝ) < (Real.exp 1) ^ 2 := by nlinarith
    rwa [← Real.exp_nat_mul, Nat.cast_ofNat, mul_one] at hsq
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hlogx₀ : 1 + Real.log x₀ = Real.log 4 + t + Real.log t := by
    have h1 : x₀ = 4 * t / ε := by simp only [x₀]; ring
    rw [h1, Real.log_div (mul_pos (by norm_num) ht_pos).ne' hε0.ne',
      Real.log_mul (by norm_num) ht_pos.ne']
    have ht_eq : t = 1 - Real.log ε := by
      simp only [t, Real.log_div (Real.exp_pos 1).ne' hε0.ne', Real.log_exp]
    linarith
  have hbound_x₀ : (1 + Real.log x₀) / x₀ ≤ ε := by
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge1
    rw [div_le_iff₀ hx₀_pos]
    have hmul : ε * x₀ = 4 * t := by
      simp only [x₀]
      field_simp [hε0.ne']
    linarith
  have hanti := antitoneOn_one_add_log_div hx₀_ge1 (le_trans hx₀_ge1 hx₀_le) hx₀_le
  have hcoef : 1 - ε ≤ 1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr) := by linarith
  have hfac_nonneg : 0 ≤ (- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q := by
    have hu₂ : 0 < - Real.log (1 - ρ) := lt_trans hρ0 (neg_log_one_sub_gt hρ0 hρ1)
    exact mul_nonneg (div_pos hu₂ hq).le (minCoverWeight_nonneg hq.le)
  calc ((1 - ε) * (- Real.log (1 - ρ)) / q) * minCoverWeight V 𝒢 q
      = (1 - ε) * ((- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q) := by ring
    _ ≤ (1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr)) *
          ((- Real.log (1 - ρ) / q) * minCoverWeight V 𝒢 q) :=
        mul_le_mul_of_nonneg_right hcoef hfac_nonneg
    _ = (1 - (1 + Real.log (2 * K_sr)) / (2 * K_sr)) * (- Real.log (1 - ρ) / q) *
          minCoverWeight V 𝒢 q := by ring
    _ ≤ negLogIndep V 𝒢 ρ := hhalved

/-- Section 4.4 bound: for $\varepsilon \in (0, 1/3]$ and $K_{\mathrm{sr}} \ge \frac{10}{\varepsilon}\ln(e/\varepsilon)$,
$M(K_{\mathrm{sr}}) < (1 - \varepsilon / 4)^{-1}$. -/
theorem smallEdgeMult_eps_lt
    {ε K_sr : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    (hK : (10 / ε) * Real.log (Real.exp 1 / ε) ≤ K_sr) :
    smallEdgeMult K_sr < (1 - ε / 4)⁻¹ := by
  set t := Real.log (Real.exp 1 / ε)
  have ht_gt1 : 1 < t := by
    have h1 : Real.exp 1 < Real.exp 1 / ε := by
      rw [lt_div_iff₀ hε0]
      nlinarith [Real.exp_pos 1]
    have h2 : Real.log (Real.exp 1) < Real.log (Real.exp 1 / ε) :=
      Real.log_lt_log (Real.exp_pos 1) h1
    rwa [Real.log_exp] at h2
  have ht_pos : 0 < t := lt_trans zero_lt_one ht_gt1
  set x₀ := (20 / ε) * t
  have hx₀_ge1 : 1 ≤ x₀ := by
    have h20ε : 60 ≤ 20 / ε := by rw [le_div_iff₀ hε0]; linarith
    nlinarith
  have hx₀_le : x₀ ≤ 2 * K_sr := by
    have : x₀ = 2 * ((10 / ε) * t) := by simp only [x₀]; ring
    linarith
  have hlog20 : Real.log 20 < 4 := by
    refine log_lt_of_pow_sum_gt (n := 3) (m := 4) (by norm_num) (by norm_num) (by decide) ?_
    norm_num [Finset.sum_range_succ, Nat.factorial]
  have hlogt : Real.log t ≤ t - 1 := Real.log_le_sub_one_of_pos ht_pos
  have hlogx₀ : 1 + Real.log x₀ = Real.log 20 + t + Real.log t := by
    have h1 : x₀ = 20 * t / ε := by simp only [x₀]; ring
    rw [h1, Real.log_div (mul_pos (by norm_num) ht_pos).ne' hε0.ne',
      Real.log_mul (by norm_num) ht_pos.ne']
    have ht_eq : t = 1 - Real.log ε := by
      simp only [t, Real.log_div (Real.exp_pos 1).ne' hε0.ne', Real.log_exp]
    linarith
  have hbound_x₀ : (1 + Real.log x₀) / x₀ < ε / 4 := by
    have hx₀_pos : 0 < x₀ := lt_of_lt_of_le zero_lt_one hx₀_ge1
    rw [div_lt_iff₀ hx₀_pos]
    have hmul : (ε / 4) * x₀ = 5 * t := by
      simp only [x₀]
      field_simp [hε0.ne']
      ring
    linarith
  have hanti := antitoneOn_one_add_log_div hx₀_ge1 (le_trans hx₀_ge1 hx₀_le) hx₀_le
  have hlt : (1 + Real.log (2 * K_sr)) / (2 * K_sr) < ε / 4 := lt_of_le_of_lt hanti hbound_x₀
  unfold smallEdgeMult
  have hpos : 0 < 1 - ε / 4 := by linarith
  exact inv_strictAnti₀ hpos (by linarith)

/-- Lemma 2.2(2)(b) (Asymptotically sharp constant-$1$ Question 7.1 Padé antiderivative bound):
for every $r_0 \ge 2$ and $K > 0$,
$$M_\rho(\mathcal{G}) \ge \frac{(r_0 - 1) K}{(r_0 - 1) + K} e^{-\frac{r_0 - 1}{K}} \tau_{\rho / K}(\mathcal{G}).$$ -/
theorem smallEdge_pade_q71_bound
    {V : Finset α} {𝒢 : Finset (Finset α)} {r₀ : ℕ} {K ρ : ℝ}
    (h𝒢 : IsHypergraphOn V 𝒢) (hr₀ : 2 ≤ r₀) (hbound : ∀ E ∈ 𝒢, E.card ≤ r₀)
    (hK : 0 < K) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    (((r₀ : ℝ) - 1) * K / (((r₀ : ℝ) - 1) + K)) * Real.exp (-(((r₀ : ℝ) - 1) / K)) *
        minCoverWeight V 𝒢 (ρ / K) ≤
      negLogIndep V 𝒢 ρ := by
  set q := ρ / K
  have hq : 0 < q := div_pos hρ0 hK
  have hr₀m1_pos : (0 : ℝ) < (r₀ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
    linarith
  set a := ((r₀ : ℝ) - 1) * q
  have ha_pos : 0 < a := mul_pos hr₀m1_pos hq
  set u₂ := - Real.log (1 - ρ)
  have hρ_lt_u₂ : ρ < u₂ := neg_log_one_sub_gt hρ0 hρ1
  have hu₂_pos : 0 < u₂ := lt_trans hρ0 hρ_lt_u₂
  set c := minCoverWeight V 𝒢 q / q
  set g : ℝ → ℝ := fun u => negLogIndep V 𝒢 (1 - Real.exp (-u)) - c * padeAntideriv a u
  have hmono : MonotoneOn g (Set.Icc 0 u₂) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u₂) ?_ ?_ ?_
    · refine ((continuousOn_negLogIndep_u h𝒢).mono Set.Icc_subset_Ici_self).sub ?_
      exact continuousOn_const.mul ((continuousOn_padeAntideriv ha_pos).mono Set.Icc_subset_Ici_self)
    · intro u hu
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := hu.1
      have hd : HasDerivAt g
          (expectedBlocked V 𝒢 (1 - Real.exp (-u)) -
            c * ((a / u) * (a * (a + 2 * u) / (a + u) ^ 2) * Real.exp (-a / u))) u :=
        (hasDerivAt_negLogIndep_u h𝒢 hu_pos).sub
          ((hasDerivAt_padeAntideriv ha_pos hu_pos).const_mul c)
      exact hd.differentiableAt.differentiableWithinAt
    · intro u hu
      rw [interior_Icc] at hu
      have hu_pos : 0 < u := hu.1
      have hd : HasDerivAt g
          (expectedBlocked V 𝒢 (1 - Real.exp (-u)) -
            c * ((a / u) * (a * (a + 2 * u) / (a + u) ^ 2) * Real.exp (-a / u))) u :=
        (hasDerivAt_negLogIndep_u h𝒢 hu_pos).sub
          ((hasDerivAt_padeAntideriv ha_pos hu_pos).const_mul c)
      rw [hd.deriv]
      have hB := smallEdge_uDeriv_lower_bound h𝒢 hr₀ hbound hq hu_pos
      have hc_nonneg : 0 ≤ c := div_nonneg (minCoverWeight_nonneg hq.le) hq.le
      have hfrac_le : a * (a + 2 * u) / (a + u) ^ 2 ≤ 1 := by
        rw [div_le_one (sq_pos_of_pos (by linarith))]
        nlinarith
      have hexp_le : Real.exp (-a / u) ≤ 1 / (Real.exp (a / u) - 1) := by
        have hau_pos : 0 < a / u := div_pos ha_pos hu_pos
        have hexp_sub_pos : 0 < Real.exp (a / u) - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 hau_pos)
        rw [le_div_iff₀ hexp_sub_pos]
        have hmul : Real.exp (-a / u) * Real.exp (a / u) = 1 := by
          rw [← Real.exp_add]
          have : -a / u + a / u = 0 := by ring
          rw [this, Real.exp_zero]
        linarith [Real.exp_pos (-a / u)]
      have hderiv_le : (a / u) * (a * (a + 2 * u) / (a + u) ^ 2) * Real.exp (-a / u) ≤
          (a / u) / (Real.exp (a / u) - 1) := by
        calc (a / u) * (a * (a + 2 * u) / (a + u) ^ 2) * Real.exp (-a / u)
            ≤ (a / u) * 1 * Real.exp (-a / u) := by
              refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
              exact mul_le_mul_of_nonneg_left hfrac_le (div_pos ha_pos hu_pos).le
          _ = (a / u) * Real.exp (-a / u) := by ring
          _ ≤ (a / u) * (1 / (Real.exp (a / u) - 1)) :=
              mul_le_mul_of_nonneg_left hexp_le (div_pos ha_pos hu_pos).le
          _ = (a / u) / (Real.exp (a / u) - 1) := by ring
      have hcmul : c * ((a / u) * (a * (a + 2 * u) / (a + u) ^ 2) * Real.exp (-a / u)) ≤
          ((a / u) / (Real.exp (a / u) - 1)) * c := by
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hderiv_le hc_nonneg
      linarith
  have hle : g 0 ≤ g u₂ := hmono ⟨le_rfl, hu₂_pos.le⟩ ⟨hu₂_pos.le, le_rfl⟩ hu₂_pos.le
  have hg0 : g 0 = 0 := by simp [g, padeAntideriv, negLogIndep_zero h𝒢]
  have h1exp : 1 - Real.exp (-u₂) = ρ := by
    simp only [u₂, neg_neg, Real.exp_log (sub_pos.2 hρ1)]
    ring
  have hgu₂ : g u₂ = negLogIndep V 𝒢 ρ - c * padeAntideriv a u₂ := by simp [g, h1exp]
  rw [hg0, hgu₂] at hle
  have hf_le : padeAntideriv a ρ ≤ padeAntideriv a u₂ :=
    monotoneOn_padeAntideriv ha_pos hρ0.le hu₂_pos.le hρ_lt_u₂.le
  have hc_nonneg : 0 ≤ c := div_nonneg (minCoverWeight_nonneg hq.le) hq.le
  have hmain : c * padeAntideriv a ρ ≤ negLogIndep V 𝒢 ρ := by
    have : c * padeAntideriv a ρ ≤ c * padeAntideriv a u₂ :=
      mul_le_mul_of_nonneg_left hf_le hc_nonneg
    linarith
  refine le_trans ?_ hmain
  rw [padeAntideriv_pos_eq hρ0]
  have harg : -a / ρ = -(((r₀ : ℝ) - 1) / K) := by
    simp only [a, q]
    field_simp [hρ0.ne', hK.ne']
  rw [harg]
  have hden1 : ((r₀ : ℝ) - 1) + K ≠ 0 := by linarith
  have hden2 : a + ρ ≠ 0 := by linarith
  have heq : (((r₀ : ℝ) - 1) * K / (((r₀ : ℝ) - 1) + K)) * Real.exp (-(((r₀ : ℝ) - 1) / K)) *
        minCoverWeight V 𝒢 q =
      c * ((a * ρ / (a + ρ)) * Real.exp (-(((r₀ : ℝ) - 1) / K))) := by
    simp only [c, a, q]
    field_simp [hρ0.ne', hK.ne', hden1, hden2]
  exact le_of_eq heq

end SmallEdgeBounds

end OneDensityUniversality
