module

public import HardCore
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Data.Nat.Log

/-!
# ParkPham: Unified 1-Formula Floor-Free Single-Log Sprinkle Bound

Formalizes Lemma 2.3 (Unified 1-Formula Floor-Free Single-Log Sprinkle Bound):
For an $r$-bounded hypergraph $\mathcal{F}$ on a finite set $V$ ($r \ge 1$),
$q > 0$, $\rho_0, \eta_m \in (0, 1)$, and $L := \rho_0 / q \ge \frac{150}{\eta_m} \ln(e r)$:
1. For every $M_{\rho_0}(\mathcal{F}) \ge 0$,
   $$\tau_q(\mathcal{F}) \le \Bigl(\frac{1}{1 - \eta_m} + \frac{65}{\eta_m^2 L}\Bigr)
     \frac{q}{\rho_0}\bigl(e^{M_{\rho_0}(\mathcal{F})} - 1\bigr).$$
2. If moreover $\rho_0 \in (0, 2/3]$ and $M_{\rho_0}(\mathcal{F}) \le \delta_M$ ($\delta_M > 0$),
   $$\tau_q(\mathcal{F}) \le \Bigl[\frac{1 + \eta_m \ln 3}{1 - \eta_m}\cdot
     \frac{e^{\delta_M} - 1}{\delta_M} + \frac{110 e^{\delta_M}}{\eta_m L}\Bigr]
     \frac{q}{-\ln(1 - \rho_0)}\,M_{\rho_0}(\mathcal{F}).$$

## Structure
1. **Halving schedule & 1-formula round densities:** `ell`, `rhoSched`, telescoping sum bounds.
2. **Product Bernoulli space & union law:** `prodSpace`, `prodWeight`, `unionAll`,
   one-step splitting via `Fin.snoc`, prefix marginalization, and `sum_prodWeight_unionAll`.
3. **Round recursion & cover validity:** `roundStep`, `stateH`, `roundU`,
   and the expectation lower bound for `minCoverWeight`.
4. **Per-round switching:** injective encoding `(X, T) ↦ (X ∪ T, T)` yielding
   the per-round upper bound in terms of `roundCoeff` $S_i$.
5. **Analytic & tail-sum bounds:** monotonicity of $-\ln(1 - u)/u$, upper-half binomial identity,
   and explicit tail bound $\sum_{i < m - 1} S_i \le \frac{64.56}{\eta_m^2 L}\frac{q}{\rho_0}$.
6. **Main theorems:** `parkPham_sprinkle_bound_part1` and `parkPham_sprinkle_bound_part2`.
-/

@[expose] public section

namespace OneDensityUniversality

open scoped BigOperators

section ParkPhamBound

variable {α : Type*} [DecidableEq α]

/-! ## 1. Halving Schedule and Round Densities -/

private def ell (r k : ℕ) : ℕ := r / 2 ^ k

private lemma ell_zero (r : ℕ) : ell r 0 = r := by
  simp [ell]

private lemma ell_succ (r k : ℕ) : ell r (k + 1) = ell r k / 2 := by
  simp only [ell, pow_succ, Nat.div_div_eq_div_mul]

private lemma ell_le_two_mul_succ_add_one (r k : ℕ) :
    ell r k ≤ 2 * ell r (k + 1) + 1 := by
  rw [ell_succ]
  omega

private lemma ell_log_eq_one {r : ℕ} (hr : 1 ≤ r) : ell r (Nat.log 2 r) = 1 := by
  unfold ell
  have h1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
  have h2 : r < 2 ^ (Nat.log 2 r + 1) := Nat.lt_pow_succ_log_self (by decide) r
  have hpos : 0 < 2 ^ Nat.log 2 r := pow_pos (by decide) _
  rw [pow_succ] at h2
  have hge : 1 ≤ r / 2 ^ Nat.log 2 r := Nat.div_pos h1 hpos
  have hlt : r / 2 ^ Nat.log 2 r < 2 := (Nat.div_lt_iff_lt_mul hpos).2 (by omega)
  omega

private lemma ell_log_succ_eq_zero (r : ℕ) : ell r (Nat.log 2 r + 1) = 0 := by
  unfold ell
  exact Nat.div_eq_of_lt (Nat.lt_pow_succ_log_self (by decide) r)

private lemma ell_ge_two {r k : ℕ} (hr : 1 ≤ r) (hk : k < Nat.log 2 r) :
    2 ≤ ell r k := by
  unfold ell
  have h1 : 2 ^ (k + 1) ≤ 2 ^ Nat.log 2 r := Nat.pow_le_pow_right (by decide) hk
  have h2 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
  have hpos : 0 < 2 ^ k := pow_pos (by decide) _
  have hmul : 2 * 2 ^ k ≤ r := by
    calc 2 * 2 ^ k = 2 ^ (k + 1) := by rw [pow_succ]; ring
      _ ≤ r := h1.trans h2
  exact (Nat.le_div_iff_mul_le hpos).2 hmul

private lemma ell_strictAnti {r k₁ k₂ : ℕ} (hr : 1 ≤ r)
    (h12 : k₁ < k₂) (h2 : k₂ ≤ Nat.log 2 r) :
    ell r k₂ < ell r k₁ := by
  have hstep : ∀ k < Nat.log 2 r, ell r (k + 1) < ell r k := by
    intro k hk
    have hge := ell_ge_two hr hk
    rw [ell_succ]
    omega
  induction h12 with
  | refl => exact hstep k₁ (by omega)
  | @step b hlt ih =>
    exact lt_trans (hstep b (by omega)) (ih (by omega))

private noncomputable def rhoSched (m : ℕ) (ρ₀ η_m : ℝ) (i : Fin m) : ℝ :=
  if m = 1 then ρ₀
  else if i.val + 1 = m then (1 - η_m) * ρ₀
  else
    let k : ℕ := m - 1 - i.val
    η_m * ρ₀ * (3 / (4 * (k : ℝ) * ((k : ℝ) + 1)) + 1 / (4 * (m : ℝ)))

private lemma rhoSched_pos {m : ℕ} {ρ₀ η_m : ℝ}
    (hρ0 : 0 < ρ₀) (hη0 : 0 < η_m) (hη1 : η_m < 1) (i : Fin m) :
    0 < rhoSched m ρ₀ η_m i := by
  unfold rhoSched
  split_ifs with hm1 hlast
  · exact hρ0
  · exact mul_pos (sub_pos.2 hη1) hρ0
  · have hk : 1 ≤ m - 1 - i.val := by omega
    have hm : 1 ≤ m := by omega
    have hk_pos : (0 : ℝ) < ((m - 1 - i.val : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    positivity

private lemma rhoSched_lt_one {m : ℕ} {ρ₀ η_m : ℝ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hη0 : 0 < η_m) (hη1 : η_m < 1) (i : Fin m) :
    rhoSched m ρ₀ η_m i < 1 := by
  unfold rhoSched
  split_ifs with hm1 hlast
  · exact hρ1
  · nlinarith
  · have hk : (1 : ℝ) ≤ ((m - 1 - i.val : ℕ) : ℝ) := by
      have : 1 ≤ m - 1 - i.val := by omega
      exact_mod_cast this
    have hm : (2 : ℝ) ≤ (m : ℝ) := by
      have : 2 ≤ m := by omega
      exact_mod_cast this
    have h1 : 3 / (4 * ((m - 1 - i.val : ℕ) : ℝ) * (((m - 1 - i.val : ℕ) : ℝ) + 1)) ≤ 3 / 8 := by
      have hden : (8 : ℝ) ≤ 4 * ((m - 1 - i.val : ℕ) : ℝ) * (((m - 1 - i.val : ℕ) : ℝ) + 1) := by
        nlinarith
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    have h2 : 1 / (4 * (m : ℝ)) ≤ 1 / 8 := by
      have hden : (8 : ℝ) ≤ 4 * (m : ℝ) := by linarith
      exact div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden
    have h3 : 3 / (4 * ((m - 1 - i.val : ℕ) : ℝ) * (((m - 1 - i.val : ℕ) : ℝ) + 1)) +
        1 / (4 * (m : ℝ)) ≤ 1 / 2 := by linarith
    have h4 : η_m * ρ₀ < 1 := by nlinarith
    nlinarith [mul_pos hη0 hρ0]

private lemma sum_Icc_telescope (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 - 1 / ((n : ℝ) + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : n + 1 ∉ Finset.Icc 1 n := by simp
    rw [hIcc, Finset.sum_insert hnotmem, ih]
    push_cast
    ring

private lemma sum_rhoSched_earlier {m : ℕ} {ρ₀ η_m : ℝ} (hm2 : 2 ≤ m) :
    ∑ i ∈ Finset.univ.erase (⟨m - 1, by omega⟩ : Fin m), rhoSched m ρ₀ η_m i =
      η_m * ρ₀ * (1 - 1 / (m : ℝ)) := by
  let iLast : Fin m := ⟨m - 1, by omega⟩
  have hm1 : m ≠ 1 := by omega
  have hbij : ∑ i ∈ Finset.univ.erase iLast, rhoSched m ρ₀ η_m i =
      ∑ k ∈ Finset.Icc 1 (m - 1),
        η_m * ρ₀ * (3 / (4 * (k : ℝ) * ((k : ℝ) + 1)) + 1 / (4 * (m : ℝ))) := by
    refine Finset.sum_nbij' (fun i => m - 1 - i.val)
      (fun k => ⟨m - 1 - k, by omega⟩) ?_ ?_ ?_ ?_ ?_
    · intro i hi
      have hne : i ≠ iLast := (Finset.mem_erase.1 hi).1
      have hval : i.val ≠ m - 1 := fun h => hne (Fin.ext h)
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro k hk
      rcases Finset.mem_Icc.1 hk with ⟨hk1, hkm⟩
      refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
      intro heq
      have := congrArg Fin.val heq
      simp only [iLast] at this
      omega
    · intro i hi
      have hne : i ≠ iLast := (Finset.mem_erase.1 hi).1
      have hval : i.val ≠ m - 1 := fun h => hne (Fin.ext h)
      ext; dsimp; omega
    · intro k hk
      rcases Finset.mem_Icc.1 hk with ⟨hk1, hkm⟩
      dsimp; omega
    · intro i hi
      have hne : i ≠ iLast := (Finset.mem_erase.1 hi).1
      have hval : i.val + 1 ≠ m := by
        intro h; apply hne; ext; simp only [iLast]; omega
      simp [rhoSched, hm1, hval]
  rw [hbij, ← Finset.mul_sum, Finset.sum_add_distrib]
  have h1 : ∑ k ∈ Finset.Icc 1 (m - 1), 3 / (4 * (k : ℝ) * ((k : ℝ) + 1)) =
      (3 / 4 : ℝ) * (1 - 1 / (m : ℝ)) := by
    have hcongr : ∑ k ∈ Finset.Icc 1 (m - 1), 3 / (4 * (k : ℝ) * ((k : ℝ) + 1)) =
        (3 / 4 : ℝ) * ∑ k ∈ Finset.Icc 1 (m - 1), (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by have := (Finset.mem_Icc.1 hk).1; omega)
      have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hk0, hk1]
      ring
    rw [hcongr, sum_Icc_telescope]
    have hcast : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by
      have : (m - 1) + 1 = m := by omega
      exact_mod_cast this
    rw [hcast]
  have h2 : ∑ _k ∈ Finset.Icc 1 (m - 1), (1 / (4 * (m : ℝ))) =
      (1 / 4 : ℝ) * (1 - 1 / (m : ℝ)) := by
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hsub : m - 1 + 1 - 1 = m - 1 := by omega
    rw [hsub]
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hcast]
    field_simp [hm0]
  rw [h1, h2]
  ring

private lemma sum_rhoSched_le {m : ℕ} {ρ₀ η_m : ℝ}
    (hm : 1 ≤ m) (hρ0 : 0 < ρ₀) (hη0 : 0 < η_m) :
    ∑ i : Fin m, rhoSched m ρ₀ η_m i ≤ ρ₀ := by
  by_cases hm1 : m = 1
  · subst hm1
    simp [rhoSched]
  · have hm2 : 2 ≤ m := by omega
    let iLast : Fin m := ⟨m - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast)]
    have hlast : rhoSched m ρ₀ η_m iLast = (1 - η_m) * ρ₀ := by
      simp [rhoSched, iLast, hm1, Nat.sub_add_cancel hm]
    rw [hlast, sum_rhoSched_earlier hm2]
    have hpos : 0 < 1 / (m : ℝ) := by positivity
    nlinarith [mul_pos hη0 hρ0]

private lemma sum_rhoSched_prefix_le {m : ℕ} {ρ₀ η_m : ℝ}
    (hρ0 : 0 < ρ₀) (hη0 : 0 < η_m) (hη1 : η_m < 1)
    {i : Fin m} (hi : i.val + 1 < m) :
    ∑ j : Fin (i.val + 1), rhoSched m ρ₀ η_m (Fin.castLE i.isLt j) ≤ η_m * ρ₀ := by
  have hm2 : 2 ≤ m := by omega
  let iLast : Fin m := ⟨m - 1, by omega⟩
  have hinj : Function.Injective (Fin.castLE i.isLt) := Fin.castLE_injective i.isLt
  have hsub : Finset.univ.image (Fin.castLE i.isLt) ⊆ Finset.univ.erase iLast := by
    intro x hx
    rcases Finset.mem_image.1 hx with ⟨j, _, rfl⟩
    refine Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩
    intro heq
    have := congrArg Fin.val heq
    simp only [Fin.val_castLE, iLast] at this
    omega
  calc ∑ j : Fin (i.val + 1), rhoSched m ρ₀ η_m (Fin.castLE i.isLt j)
      = ∑ x ∈ Finset.univ.image (Fin.castLE i.isLt), rhoSched m ρ₀ η_m x :=
        (Finset.sum_image (fun a _ b _ h => hinj h)).symm
    _ ≤ ∑ x ∈ Finset.univ.erase iLast, rhoSched m ρ₀ η_m x :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun x _ _ => (rhoSched_pos hρ0 hη0 hη1 x).le)
    _ = η_m * ρ₀ * (1 - 1 / (m : ℝ)) := sum_rhoSched_earlier hm2
    _ ≤ η_m * ρ₀ := by
        have hpos : 0 < 1 / (m : ℝ) := by positivity
        nlinarith [mul_pos hη0 hρ0]

private lemma prod_one_sub_le_one {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, (1 - f i) ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => hf1 i (Finset.mem_insert_of_mem hi)
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - f i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.2 (hs1 i hi)
    have hP1 : ∏ i ∈ s, (1 - f i) ≤ 1 := ih hs0 hs1
    nlinarith

private lemma one_sub_prod_le_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hf1 : ∀ i ∈ s, f i ≤ 1) :
    1 - ∏ i ∈ s, (1 - f i) ≤ ∑ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have ha0 : 0 ≤ f a := hf0 a (Finset.mem_insert_self a s)
    have ha1 : f a ≤ 1 := hf1 a (Finset.mem_insert_self a s)
    have hs0 : ∀ i ∈ s, 0 ≤ f i := fun i hi => hf0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∀ i ∈ s, f i ≤ 1 := fun i hi => hf1 i (Finset.mem_insert_of_mem hi)
    have hP0 : 0 ≤ ∏ i ∈ s, (1 - f i) :=
      Finset.prod_nonneg fun i hi => sub_nonneg.2 (hs1 i hi)
    have hP1 : ∏ i ∈ s, (1 - f i) ≤ 1 := prod_one_sub_le_one s f hs0 hs1
    have hih := ih hs0 hs1
    nlinarith

/-! ## 2. Product Bernoulli Space, One-Step Splitting, and Union Law -/

private def prodSpace (V : Finset α) (n : ℕ) : Finset (Fin n → Finset α) :=
  Fintype.piFinset fun _ : Fin n => V.powerset

private noncomputable def prodWeight (V : Finset α) {n : ℕ}
    (ρ : Fin n → ℝ) (W : Fin n → Finset α) : ℝ :=
  ∏ j : Fin n, bernProb V (ρ j) (W j)

private def unionAll {n : ℕ} (W : Fin n → Finset α) : Finset α :=
  Finset.univ.biUnion W

private def prefixFun {m : ℕ} (k : ℕ) (hk : k ≤ m) (W : Fin m → Finset α) :
    Fin k → Finset α :=
  fun j => W (Fin.castLE hk j)

omit [DecidableEq α] in
private lemma mem_prodSpace {V : Finset α} {n : ℕ} {W : Fin n → Finset α} :
    W ∈ prodSpace V n ↔ ∀ j : Fin n, W j ⊆ V := by
  simp [prodSpace, Fintype.mem_piFinset]

private lemma prodWeight_nonneg (V : Finset α) {n : ℕ} {ρ : Fin n → ℝ}
    (h0 : ∀ j, 0 ≤ ρ j) (h1 : ∀ j, ρ j ≤ 1) (W : Fin n → Finset α) :
    0 ≤ prodWeight V ρ W :=
  Finset.prod_nonneg fun j _ => bernProb_nonneg V (h0 j) (h1 j) (W j)

private lemma unionAll_snoc {n : ℕ} (W' : Fin n → Finset α) (X : Finset α) :
    unionAll (Fin.snoc W' X) = unionAll W' ∪ X := by
  ext a
  simp only [unionAll, Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨j, hj⟩
    refine Fin.lastCases ?_ ?_ j hj
    · intro hlast
      right
      simpa [Fin.snoc_last] using hlast
    · intro j' hj'
      left
      exact ⟨j', by simpa [Fin.snoc_castSucc] using hj'⟩
  · rintro (⟨j', hj'⟩ | hX)
    · exact ⟨j'.castSucc, by simpa [Fin.snoc_castSucc] using hj'⟩
    · exact ⟨Fin.last n, by simpa [Fin.snoc_last] using hX⟩

private lemma prodWeight_snoc (V : Finset α) {n : ℕ} (ρ : Fin (n + 1) → ℝ)
    (W' : Fin n → Finset α) (X : Finset α) :
    prodWeight V ρ (Fin.snoc W' X) =
      prodWeight V (Fin.init ρ) W' * bernProb V (ρ (Fin.last n)) X := by
  unfold prodWeight
  rw [Fin.prod_univ_castSucc]
  simp [Fin.init, Fin.snoc_castSucc, Fin.snoc_last]

omit [DecidableEq α] in
private lemma sum_prodSpace_succ (V : Finset α) {n : ℕ}
    (F : (Fin (n + 1) → Finset α) → ℝ) :
    ∑ W ∈ prodSpace V (n + 1), F W =
      ∑ W' ∈ prodSpace V n, ∑ X ∈ V.powerset, F (Fin.snoc W' X) := by
  rw [← Finset.sum_product']
  refine Finset.sum_nbij' (fun W => (Fin.init W, W (Fin.last n)))
    (fun p => Fin.snoc p.1 p.2) ?_ ?_ ?_ ?_ ?_
  · intro W hW
    rw [Finset.mem_product, mem_prodSpace, Finset.mem_powerset]
    rw [mem_prodSpace] at hW
    exact ⟨fun j => hW j.castSucc, hW (Fin.last n)⟩
  · intro p hp
    rw [Finset.mem_product, mem_prodSpace, Finset.mem_powerset] at hp
    rw [mem_prodSpace]
    intro j
    refine Fin.lastCases ?_ ?_ j
    · simpa [Fin.snoc_last] using hp.2
    · intro j'
      simpa [Fin.snoc_castSucc] using hp.1 j'
  · intro W _
    exact Fin.snoc_init_self W
  · intro p _
    ext j
    · simp [Fin.init_snoc]
    · simp [Fin.snoc_last]
  · intro W _
    rw [Fin.snoc_init_self]

private lemma sum_prodWeight_split_succ (V : Finset α) {n : ℕ} (ρ : Fin (n + 1) → ℝ)
    (F : (Fin n → Finset α) → Finset α → ℝ) :
    ∑ W ∈ prodSpace V (n + 1), prodWeight V ρ W * F (Fin.init W) (W (Fin.last n)) =
      ∑ W' ∈ prodSpace V n, prodWeight V (Fin.init ρ) W' *
        ∑ X ∈ V.powerset, bernProb V (ρ (Fin.last n)) X * F W' X := by
  rw [sum_prodSpace_succ]
  refine Finset.sum_congr rfl fun W' _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun X _ => ?_
  rw [prodWeight_snoc, Fin.init_snoc, Fin.snoc_last, mul_assoc]

private lemma sum_prodWeight (V : Finset α) {n : ℕ} (ρ : Fin n → ℝ) :
    ∑ W ∈ prodSpace V n, prodWeight V ρ W = 1 := by
  induction n with
  | zero =>
    have hsp : prodSpace V 0 = {Fin.elim0} := by
      ext W
      simp only [mem_prodSpace, Finset.mem_singleton]
      constructor
      · intro _; ext j; exact j.elim0
      · intro _ j; exact j.elim0
    rw [hsp, Finset.sum_singleton]
    simp [prodWeight]
  | succ n ih =>
    have h := sum_prodWeight_split_succ V ρ (fun _ _ => (1 : ℝ))
    simp only [mul_one, sum_bernProb] at h
    rw [h, ih (Fin.init ρ)]

private lemma sum_prodWeight_prefix (V : Finset α) {m k : ℕ} (hk : k ≤ m)
    (ρ : Fin m → ℝ) (F : (Fin k → Finset α) → ℝ) :
    ∑ W ∈ prodSpace V m, prodWeight V ρ W * F (prefixFun k hk W) =
      ∑ W' ∈ prodSpace V k, prodWeight V (fun j => ρ (Fin.castLE hk j)) W' * F W' := by
  induction m with
  | zero =>
    obtain rfl : k = 0 := Nat.eq_zero_of_le_zero hk
    refine Finset.sum_congr rfl fun W _ => ?_
    have hEq : prefixFun 0 hk W = W := by ext j; exact j.elim0
    have hρ : (fun j : Fin 0 => ρ (Fin.castLE hk j)) = ρ := by ext j; exact j.elim0
    rw [hEq, hρ]
  | succ m ih =>
    by_cases hkm : k = m + 1
    · subst hkm
      refine Finset.sum_congr rfl fun W _ => ?_
      have hEq : prefixFun (m + 1) hk W = W := by ext j; simp [prefixFun]
      have hρ : (fun j : Fin (m + 1) => ρ (Fin.castLE hk j)) = ρ := by ext j; simp
      rw [hEq, hρ]
    · have hk' : k ≤ m := by omega
      have hpref : ∀ (W' : Fin m → Finset α) (X : Finset α),
          prefixFun k hk (Fin.snoc W' X) = prefixFun k hk' W' := by
        intro W' X
        ext j
        have hcast : Fin.castLE hk j = (Fin.castLE hk' j).castSucc := by
          ext; simp
        unfold prefixFun
        rw [hcast, Fin.snoc_castSucc]
      calc ∑ W ∈ prodSpace V (m + 1), prodWeight V ρ W * F (prefixFun k hk W)
          = ∑ W' ∈ prodSpace V m, ∑ X ∈ V.powerset,
              prodWeight V ρ (Fin.snoc W' X) * F (prefixFun k hk (Fin.snoc W' X)) :=
            sum_prodSpace_succ V _
        _ = ∑ W' ∈ prodSpace V m,
              (prodWeight V (Fin.init ρ) W' * F (prefixFun k hk' W')) *
                ∑ X ∈ V.powerset, bernProb V (ρ (Fin.last m)) X := by
            refine Finset.sum_congr rfl fun W' _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun X _ => ?_
            rw [prodWeight_snoc, hpref]
            ring
        _ = ∑ W' ∈ prodSpace V m,
              prodWeight V (Fin.init ρ) W' * F (prefixFun k hk' W') := by
            refine Finset.sum_congr rfl fun W' _ => ?_
            rw [sum_bernProb, mul_one]
        _ = ∑ W' ∈ prodSpace V k,
              prodWeight V (fun j => Fin.init ρ (Fin.castLE hk' j)) W' * F W' :=
            ih hk' (Fin.init ρ)
        _ = ∑ W' ∈ prodSpace V k,
              prodWeight V (fun j => ρ (Fin.castLE hk j)) W' * F W' := by
            refine Finset.sum_congr rfl fun W' _ => ?_
            rfl

private lemma sum_prodWeight_unionAll (V : Finset α) {n : ℕ} (ρ : Fin n → ℝ)
    (f : Finset α → ℝ) :
    ∑ W ∈ prodSpace V n, prodWeight V ρ W * f (unionAll W) =
      ∑ U ∈ V.powerset, bernProb V (1 - ∏ j : Fin n, (1 - ρ j)) U * f U := by
  induction n generalizing f with
  | zero =>
    have hsp : prodSpace V 0 = {Fin.elim0} := by
      ext W
      simp only [mem_prodSpace, Finset.mem_singleton]
      constructor
      · intro _; ext j; exact j.elim0
      · intro _ j; exact j.elim0
    rw [hsp, Finset.sum_singleton]
    have hu : unionAll (Fin.elim0 : Fin 0 → Finset α) = ∅ := by
      ext a; simp [unionAll]
    have hw : prodWeight V ρ Fin.elim0 = 1 := by simp [prodWeight]
    rw [hu, hw, one_mul]
    simp only [Finset.univ_eq_empty, Finset.prod_empty, sub_self]
    have hzero : ∀ U ∈ V.powerset, bernProb V 0 U * f U = if U = ∅ then f ∅ else 0 := by
      intro U hU
      have hUV : U ⊆ V := Finset.mem_powerset.1 hU
      by_cases hU0 : U = ∅
      · subst hU0
        simp [bernProb]
      · have hcard : U.card ≠ 0 := Finset.card_ne_zero.2 (Finset.nonempty_iff_ne_empty.2 hU0)
        simp [bernProb, hUV, hU0, zero_pow hcard]
    rw [Finset.sum_congr rfl hzero, Finset.sum_ite_eq']
    simp
  | succ n ih =>
    calc ∑ W ∈ prodSpace V (n + 1), prodWeight V ρ W * f (unionAll W)
        = ∑ W' ∈ prodSpace V n, prodWeight V (Fin.init ρ) W' *
            ∑ X ∈ V.powerset, bernProb V (ρ (Fin.last n)) X * f (unionAll W' ∪ X) := by
          have h := sum_prodWeight_split_succ V ρ (fun W' X => f (unionAll W' ∪ X))
          rw [← h]
          refine Finset.sum_congr rfl fun W _ => ?_
          have hsnoc := Fin.snoc_init_self W
          have hu : unionAll W = unionAll (Fin.init W) ∪ W (Fin.last n) := by
            conv_lhs => rw [← hsnoc]
            exact unionAll_snoc (Fin.init W) (W (Fin.last n))
          rw [hu]
      _ = ∑ U₁ ∈ V.powerset,
            bernProb V (1 - ∏ j : Fin n, (1 - Fin.init ρ j)) U₁ *
              ∑ X ∈ V.powerset, bernProb V (ρ (Fin.last n)) X * f (U₁ ∪ X) :=
          ih (Fin.init ρ) (fun U₁ => ∑ X ∈ V.powerset, bernProb V (ρ (Fin.last n)) X * f (U₁ ∪ X))
      _ = ∑ U₁ ∈ V.powerset, ∑ X ∈ V.powerset,
            bernProb V (1 - ∏ j : Fin n, (1 - Fin.init ρ j)) U₁ *
              bernProb V (ρ (Fin.last n)) X * f (U₁ ∪ X) := by
          refine Finset.sum_congr rfl fun U₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun X _ => by ring
      _ = ∑ U ∈ V.powerset,
            bernProb V (1 - (1 - (1 - ∏ j : Fin n, (1 - Fin.init ρ j))) *
              (1 - ρ (Fin.last n))) U * f U :=
          bernProb_union_conv V _ _ f
      _ = ∑ U ∈ V.powerset,
            bernProb V (1 - ∏ j : Fin (n + 1), (1 - ρ j)) U * f U := by
          have hprod : (1 - (1 - (1 - ∏ j : Fin n, (1 - Fin.init ρ j))) *
              (1 - ρ (Fin.last n))) = 1 - ∏ j : Fin (n + 1), (1 - ρ j) := by
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.init]
            ring
          rw [hprod]

/-! ## 3. Round Recursion and Cover Validity (Part 1) -/

private noncomputable def pickMin (ℋ : Finset (Finset α)) (W_curr S' : Finset α) : Finset α :=
  if h : S' ∈ ℋ then
    have hcands : (ℋ.filter fun H => H ⊆ W_curr ∪ S').Nonempty :=
      ⟨S', Finset.mem_filter.2 ⟨h, Finset.subset_union_right⟩⟩
    Classical.choose (Finset.exists_min_image (ℋ.filter fun H => H ⊆ W_curr ∪ S')
      (fun H => (H \ W_curr).card) hcands)
  else ∅

private noncomputable def stepT (ℋ : Finset (Finset α)) (W_curr S' : Finset α) : Finset α :=
  pickMin ℋ W_curr S' \ W_curr

private lemma pickMin_spec {ℋ : Finset (Finset α)} {W_curr S' : Finset α} (hS' : S' ∈ ℋ) :
    pickMin ℋ W_curr S' ∈ ℋ ∧
    pickMin ℋ W_curr S' ⊆ W_curr ∪ S' ∧
    ∀ H ∈ ℋ, H ⊆ W_curr ∪ S' → (stepT ℋ W_curr S').card ≤ (H \ W_curr).card := by
  have hcands : (ℋ.filter fun H => H ⊆ W_curr ∪ S').Nonempty :=
    ⟨S', Finset.mem_filter.2 ⟨hS', Finset.subset_union_right⟩⟩
  have hch := Classical.choose_spec (Finset.exists_min_image
    (ℋ.filter fun H => H ⊆ W_curr ∪ S') (fun H => (H \ W_curr).card) hcands)
  have hpm : pickMin ℋ W_curr S' = Classical.choose (Finset.exists_min_image
      (ℋ.filter fun H => H ⊆ W_curr ∪ S') (fun H => (H \ W_curr).card) hcands) := by
    simp [pickMin, hS']
  rcases hch with ⟨hmem, hmin⟩
  rcases Finset.mem_filter.1 hmem with ⟨hH, hsub⟩
  refine ⟨by rwa [hpm], by rwa [hpm], fun H hH' hsub' => ?_⟩
  unfold stepT
  rw [hpm]
  exact hmin H (Finset.mem_filter.2 ⟨hH', hsub'⟩)

private lemma stepT_subset {ℋ : Finset (Finset α)} {W_curr S' : Finset α} (hS' : S' ∈ ℋ) :
    stepT ℋ W_curr S' ⊆ S' := by
  have hsub := (pickMin_spec (W_curr := W_curr) hS').2.1
  intro x hx
  rcases Finset.mem_sdiff.1 hx with ⟨hx1, hx2⟩
  rcases Finset.mem_union.1 (hsub hx1) with hxW | hxS
  · exact absurd hxW hx2
  · exact hxS

private noncomputable def roundU_step (ℓ_next : ℕ) (ℋ : Finset (Finset α)) (W_curr : Finset α) :
    Finset (Finset α) :=
  (ℋ.image (stepT ℋ W_curr)).filter fun T => ℓ_next < T.card

private noncomputable def roundH_step (ℓ_next : ℕ) (ℋ : Finset (Finset α)) (W_curr : Finset α) :
    Finset (Finset α) :=
  (ℋ.image (stepT ℋ W_curr)).filter fun T => T.card ≤ ℓ_next

private noncomputable def stateH (ℱ : Finset (Finset α)) (r : ℕ) :
    ∀ k : ℕ, (Fin k → Finset α) → Finset (Finset α)
  | 0, _ => ℱ
  | k + 1, W => roundH_step (ell r (k + 1)) (stateH ℱ r k (Fin.init W)) (W (Fin.last k))

private noncomputable def roundU (ℱ : Finset (Finset α)) (r : ℕ) (k : ℕ)
    (W : Fin (k + 1) → Finset α) : Finset (Finset α) :=
  roundU_step (ell r (k + 1)) (stateH ℱ r k (Fin.init W)) (W (Fin.last k))

private lemma stateH_card_le {ℱ : Finset (Finset α)} {r : ℕ}
    (hbound : ∀ E ∈ ℱ, E.card ≤ r) :
    ∀ (k : ℕ) (W : Fin k → Finset α) (H : Finset α),
      H ∈ stateH ℱ r k W → H.card ≤ ell r k
  | 0, _, H, hH => by
    rw [ell_zero]
    exact hbound H hH
  | k + 1, W, H, hH => (Finset.mem_filter.1 hH).2

private lemma stateH_subset_V {V : Finset α} {ℱ : Finset (Finset α)} {r : ℕ}
    (hℱ : IsHypergraphOn V ℱ) :
    ∀ (k : ℕ) (W : Fin k → Finset α) (H : Finset α),
      H ∈ stateH ℱ r k W → H ⊆ V
  | 0, _, H, hH => (hℱ H hH).2
  | k + 1, W, H, hH => by
    rcases Finset.mem_image.1 (Finset.mem_filter.1 hH).1 with ⟨S', hS', rfl⟩
    exact (stepT_subset hS').trans (stateH_subset_V hℱ k (Fin.init W) S' hS')

private lemma stateH_witness (ℱ : Finset (Finset α)) (r : ℕ) :
    ∀ (k : ℕ) (W : Fin k → Finset α) (H : Finset α),
      H ∈ stateH ℱ r k W → ∃ E ∈ ℱ, E ⊆ H ∪ unionAll W
  | 0, W, H, hH => by
    exact ⟨H, hH, Finset.subset_union_left⟩
  | k + 1, W, H, hH => by
    rcases Finset.mem_image.1 (Finset.mem_filter.1 hH).1 with ⟨S', hS', rfl⟩
    have hpm_mem : pickMin (stateH ℱ r k (Fin.init W)) (W (Fin.last k)) S' ∈
        stateH ℱ r k (Fin.init W) := (pickMin_spec hS').1
    rcases stateH_witness ℱ r k (Fin.init W) _ hpm_mem with ⟨E, hE, hEsub⟩
    refine ⟨E, hE, ?_⟩
    have hu : unionAll W = unionAll (Fin.init W) ∪ W (Fin.last k) := by
      conv_lhs => rw [← Fin.snoc_init_self W]
      exact unionAll_snoc (Fin.init W) (W (Fin.last k))
    rw [hu]
    intro x hx
    rcases Finset.mem_union.1 (hEsub hx) with hxpm | hxinit
    · by_cases hxW : x ∈ W (Fin.last k)
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ hxW)
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.2 ⟨hxpm, hxW⟩)
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ hxinit)

private lemma cover_or_stateH (ℱ : Finset (Finset α)) (r : ℕ) :
    ∀ (k : ℕ) (W : Fin k → Finset α) (E : Finset α), E ∈ ℱ →
      (∃ i : Fin k, ∃ T ∈ roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W),
        T.Nonempty ∧ T ⊆ E) ∨
      (∃ H ∈ stateH ℱ r k W, H ⊆ E)
  | 0, _, E, hE => Or.inr ⟨E, hE, Finset.Subset.refl E⟩
  | k + 1, W, E, hE => by
    rcases cover_or_stateH ℱ r k (Fin.init W) E hE with
      ⟨i, T, hT, hTne, hTE⟩ | ⟨S', hS', hS'E⟩
    · left
      refine ⟨i.castSucc, T, ?_, hTne, hTE⟩
      have hpref : prefixFun (i.val + 1) (Nat.lt_succ_of_lt i.isLt) W =
          prefixFun (i.val + 1) i.isLt (Fin.init W) := by
        ext j
        simp [prefixFun, Fin.init]
      simpa only [Fin.val_castSucc, hpref] using hT
    · set T := stepT (stateH ℱ r k (Fin.init W)) (W (Fin.last k)) S'
      have hTmem : T ∈ (stateH ℱ r k (Fin.init W)).image
          (stepT (stateH ℱ r k (Fin.init W)) (W (Fin.last k))) :=
        Finset.mem_image_of_mem _ hS'
      have hTE : T ⊆ E := (stepT_subset hS').trans hS'E
      by_cases hgt : ell r (k + 1) < T.card
      · left
        refine ⟨Fin.last k, T, ?_, Finset.card_pos.1 (by omega), hTE⟩
        have hpref : prefixFun (k + 1) le_rfl W = W := by
          ext j; simp [prefixFun]
        simp only [Fin.val_last, hpref, roundU, roundU_step, Finset.mem_filter]
        exact ⟨hTmem, hgt⟩
      · right
        refine ⟨T, Finset.mem_filter.2 ⟨hTmem, Nat.le_of_not_lt hgt⟩, hTE⟩

private lemma isCover_biUnion_roundU {V : Finset α} {ℱ : Finset (Finset α)} {r : ℕ}
    (hbound : ∀ E ∈ ℱ, E.card ≤ r)
    (W : Fin (Nat.log 2 r + 1) → Finset α)
    (hind : unionAll W ∈ indepSets V ℱ) :
    IsCover
      (Finset.univ.biUnion fun i : Fin (Nat.log 2 r + 1) =>
        roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W))
      ℱ := by
  intro E hE
  rcases cover_or_stateH ℱ r (Nat.log 2 r + 1) W E hE with
    ⟨i, T, hT, hTne, hTE⟩ | ⟨H, hH, _⟩
  · exact ⟨T, Finset.mem_biUnion.2 ⟨i, Finset.mem_univ i, hT⟩, hTne, hTE⟩
  · exfalso
    have hcard : H.card ≤ 0 := by
      simpa [ell_log_succ_eq_zero r] using stateH_card_le hbound (Nat.log 2 r + 1) W H hH
    have hH0 : H = ∅ := Finset.card_eq_zero.1 (Nat.eq_zero_of_le_zero hcard)
    rcases stateH_witness ℱ r (Nat.log 2 r + 1) W H hH with ⟨E', hE', hE'sub⟩
    rw [hH0, Finset.empty_union] at hE'sub
    exact (mem_indepSets.1 hind).2 E' hE' hE'sub

private lemma coverWeight_biUnion_le {ι : Type*} (s : Finset ι) (f : ι → Finset (Finset α))
    {q : ℝ} (hq : 0 ≤ q) :
    coverWeight q (s.biUnion f) ≤ ∑ i ∈ s, coverWeight q (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [coverWeight_empty]
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (coverWeight_union_le hq _ _).trans (add_le_add le_rfl ih)

/-! ## 4. Per-Round Switching Bound (Part 2) -/

private noncomputable def roundCoeff (r : ℕ) (q ρ : ℝ) (k : ℕ) : ℝ :=
  ∑ t ∈ Finset.Icc (ell r (k + 1) + 1) (ell r k),
    ((ell r k).choose t : ℝ) * (q * (1 - ρ) / ρ) ^ t

private lemma bernProb_sdiff_eq {V X Z : Finset α} {ρ : ℝ}
    (h0 : 0 < ρ) (h1 : ρ < 1) (hXZ : X ⊆ Z) (hZV : Z ⊆ V) :
    bernProb V ρ X = ((1 - ρ) / ρ) ^ (Z \ X).card * bernProb V ρ Z := by
  have hXV : X ⊆ V := hXZ.trans hZV
  have hcard : Z.card = X.card + (Z \ X).card := by
    have := Finset.card_sdiff_add_card_eq_card hXZ
    omega
  have hsub_card : V.card - X.card = (V.card - Z.card) + (Z \ X).card := by
    have hZV_card : Z.card ≤ V.card := Finset.card_le_card hZV
    omega
  simp only [bernProb, hXV, hZV, ↓reduceIte, hcard, hsub_card, div_pow, pow_add]
  have hρne : ρ ^ (Z \ X).card ≠ 0 := pow_ne_zero _ h0.ne'
  field_simp [hρne]

private lemma sum_powerset_filter_gt_le {S : Finset α} {ℓ_prev ℓ_next : ℕ} {c : ℝ}
    (hS : S.card ≤ ℓ_prev) (hc : 0 ≤ c) :
    ∑ T ∈ S.powerset.filter (fun T => ℓ_next < T.card), c ^ T.card ≤
      ∑ t ∈ Finset.Icc (ℓ_next + 1) ℓ_prev, (ℓ_prev.choose t : ℝ) * c ^ t := by
  have hpart : S.powerset.filter (fun T => ℓ_next < T.card) =
      (Finset.Icc (ℓ_next + 1) S.card).biUnion (fun t => S.powersetCard t) := by
    ext T
    simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_biUnion, Finset.mem_Icc,
      Finset.mem_powersetCard]
    constructor
    · rintro ⟨hTS, hlt⟩
      exact ⟨T.card, ⟨hlt, Finset.card_le_card hTS⟩, hTS, rfl⟩
    · rintro ⟨t, ⟨hlt, _⟩, hTS, rfl⟩
      exact ⟨hTS, hlt⟩
  rw [hpart, Finset.sum_biUnion]
  · have hcongr : ∑ t ∈ Finset.Icc (ℓ_next + 1) S.card, ∑ T ∈ S.powersetCard t, c ^ T.card =
        ∑ t ∈ Finset.Icc (ℓ_next + 1) S.card, (S.card.choose t : ℝ) * c ^ t := by
      refine Finset.sum_congr rfl fun t _ => ?_
      have hinner : ∑ T ∈ S.powersetCard t, c ^ T.card = ∑ _T ∈ S.powersetCard t, c ^ t :=
        Finset.sum_congr rfl fun T hT => by rw [(Finset.mem_powersetCard.1 hT).2]
      rw [hinner, Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    rw [hcongr]
    calc ∑ t ∈ Finset.Icc (ℓ_next + 1) S.card, (S.card.choose t : ℝ) * c ^ t
        ≤ ∑ t ∈ Finset.Icc (ℓ_next + 1) S.card, (ℓ_prev.choose t : ℝ) * c ^ t := by
          refine Finset.sum_le_sum fun t _ => ?_
          exact mul_le_mul_of_nonneg_right
            (by exact_mod_cast Nat.choose_le_choose t hS) (pow_nonneg hc t)
      _ ≤ ∑ t ∈ Finset.Icc (ℓ_next + 1) ℓ_prev, (ℓ_prev.choose t : ℝ) * c ^ t := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hS) ?_
          intro t _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hc t)
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro T h1 h2
    exact hne ((Finset.mem_powersetCard.1 h1).2.symm.trans (Finset.mem_powersetCard.1 h2).2)

private lemma switching_step_bound {V : Finset α} {ℋ : Finset (Finset α)}
    {ℓ_prev ℓ_next : ℕ} {q ρ : ℝ}
    (hℋV : ∀ H ∈ ℋ, H ⊆ V) (hℋcard : ∀ H ∈ ℋ, H.card ≤ ℓ_prev)
    (hq : 0 < q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ∑ X ∈ V.powerset, bernProb V ρ X * coverWeight q (roundU_step ℓ_next ℋ X) ≤
      (∑ t ∈ Finset.Icc (ℓ_next + 1) ℓ_prev,
          (ℓ_prev.choose t : ℝ) * (q * (1 - ρ) / ρ) ^ t) *
        ∑ Z ∈ V.powerset.filter (fun Z => Z ∉ indepSets V ℋ), bernProb V ρ Z := by
  classical
  let ℬ := V.powerset.filter fun Z => Z ∉ indepSets V ℋ
  -- For each Z ∈ ℬ, pick one hyperedge S*(Z) ∈ ℋ contained in Z.
  let Sstar : Finset α → Finset α := fun Z =>
    if h : ∃ H ∈ ℋ, H ⊆ Z then Classical.choose h else ∅
  have hSstar : ∀ Z ∈ ℬ, Sstar Z ∈ ℋ ∧ Sstar Z ⊆ Z := by
    intro Z hZ
    rcases Finset.mem_filter.1 hZ with ⟨hZV, hnotind⟩
    have hex : ∃ H ∈ ℋ, H ⊆ Z := by
      by_contra hno
      push Not at hno
      exact hnotind (mem_indepSets.2 ⟨Finset.mem_powerset.1 hZV, hno⟩)
    simpa [Sstar, hex] using Classical.choose_spec hex
  let S₁ := V.powerset.sigma fun X => roundU_step ℓ_next ℋ X
  let S₂ := ℬ.sigma fun Z => (Sstar Z).powerset.filter fun T => ℓ_next < T.card
  let φ : (Σ _ : Finset α, Finset α) → (Σ _ : Finset α, Finset α) :=
    fun p => ⟨p.1 ∪ p.2, p.2⟩
  have hφ_maps : ∀ p ∈ S₁, φ p ∈ S₂ := by
    intro p hp
    rcases Finset.mem_sigma.1 hp with ⟨hXV, hT⟩
    rcases Finset.mem_filter.1 hT with ⟨hTim, hTcard⟩
    rcases Finset.mem_image.1 hTim with ⟨S', hS', hTeq⟩
    have hpm := pickMin_spec (W_curr := p.1) hS'
    have hTV : p.2 ⊆ V := by
      rw [← hTeq]
      exact (stepT_subset hS').trans (hℋV S' hS')
    have hZV : p.1 ∪ p.2 ⊆ V := Finset.union_subset (Finset.mem_powerset.1 hXV) hTV
    have hpm_sub_Z : pickMin ℋ p.1 S' ⊆ p.1 ∪ p.2 := by
      intro x hx
      by_cases hx1 : x ∈ p.1
      · exact Finset.mem_union_left _ hx1
      · exact Finset.mem_union_right _ (hTeq ▸ Finset.mem_sdiff.2 ⟨hx, hx1⟩)
    have hZℬ : p.1 ∪ p.2 ∈ ℬ := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hZV, fun hind => ?_⟩
      exact (mem_indepSets.1 hind).2 _ hpm.1 hpm_sub_Z
    have hSst := hSstar (p.1 ∪ p.2) hZℬ
    have hSst_sub_XS' : Sstar (p.1 ∪ p.2) ⊆ p.1 ∪ S' := by
      refine hSst.2.trans (Finset.union_subset_union_right ?_)
      rw [← hTeq]
      exact stepT_subset hS'
    have hsdiff_sub : Sstar (p.1 ∪ p.2) \ p.1 ⊆ p.2 := by
      intro x hx
      rcases Finset.mem_sdiff.1 hx with ⟨hxS, hxn1⟩
      rcases Finset.mem_union.1 (hSst.2 hxS) with hx1 | hx2
      · exact absurd hx1 hxn1
      · exact hx2
    have hcard_le : p.2.card ≤ (Sstar (p.1 ∪ p.2) \ p.1).card := by
      calc p.2.card = (stepT ℋ p.1 S').card := by rw [← hTeq]
        _ ≤ (Sstar (p.1 ∪ p.2) \ p.1).card := hpm.2.2 _ hSst.1 hSst_sub_XS'
    have hsdiff_eq : Sstar (p.1 ∪ p.2) \ p.1 = p.2 :=
      Finset.eq_of_subset_of_card_le hsdiff_sub hcard_le
    have hTsub : p.2 ⊆ Sstar (p.1 ∪ p.2) := by
      calc p.2 = Sstar (p.1 ∪ p.2) \ p.1 := hsdiff_eq.symm
        _ ⊆ Sstar (p.1 ∪ p.2) := Finset.sdiff_subset
    exact Finset.mem_sigma.2 ⟨hZℬ, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hTsub, hTcard⟩⟩
  have hφ_inj : Set.InjOn φ ↑S₁ := by
    intro p₁ hp₁ p₂ hp₂ heq
    have hdisj : ∀ p ∈ S₁, Disjoint p.1 p.2 := by
      intro p hp
      rcases Finset.mem_sigma.1 hp with ⟨_, hT⟩
      rcases Finset.mem_image.1 (Finset.mem_filter.1 hT).1 with ⟨S', _, hTeq⟩
      rw [← hTeq]
      unfold stepT
      exact Finset.disjoint_sdiff
    have h2 : p₁.2 = p₂.2 := by
      simpa [φ] using congrArg Sigma.snd heq
    have hu : p₁.1 ∪ p₁.2 = p₂.1 ∪ p₂.2 := by
      simpa [φ] using congrArg Sigma.fst heq
    have h1 : p₁.1 = p₂.1 := by
      have d1 := hdisj p₁ hp₁
      have d2 := hdisj p₂ hp₂
      calc p₁.1 = (p₁.1 ∪ p₁.2) \ p₁.2 := (Finset.union_sdiff_cancel_right d1).symm
        _ = (p₂.1 ∪ p₂.2) \ p₂.2 := by rw [hu, h2]
        _ = p₂.1 := Finset.union_sdiff_cancel_right d2
    cases p₁; cases p₂
    simp only at h1 h2
    subst h1; subst h2; rfl
  have hc0 : 0 ≤ q * (1 - ρ) / ρ := div_nonneg (mul_nonneg hq.le (sub_nonneg.2 hρ1.le)) hρ0.le
  calc ∑ X ∈ V.powerset, bernProb V ρ X * coverWeight q (roundU_step ℓ_next ℋ X)
      = ∑ p ∈ S₁, bernProb V ρ p.1 * q ^ p.2.card := by
        dsimp only [S₁]
        rw [Finset.sum_sigma (f := fun p : (Σ _ : Finset α, Finset α) =>
          bernProb V ρ p.1 * q ^ p.2.card)]
        refine Finset.sum_congr rfl fun X _ => ?_
        unfold coverWeight
        rw [Finset.mul_sum]
    _ = ∑ p ∈ S₁, bernProb V ρ (φ p).1 * (q * (1 - ρ) / ρ) ^ (φ p).2.card := by
        refine Finset.sum_congr rfl fun p hp => ?_
        rcases Finset.mem_sigma.1 hp with ⟨hXV, hT⟩
        rcases Finset.mem_image.1 (Finset.mem_filter.1 hT).1 with ⟨S', hS', hTeq⟩
        have hdisj : Disjoint p.1 p.2 := by
          rw [← hTeq]; unfold stepT; exact Finset.disjoint_sdiff
        have hTV : p.2 ⊆ V := by
          rw [← hTeq]; exact (stepT_subset hS').trans (hℋV S' hS')
        have hZV : p.1 ∪ p.2 ⊆ V := Finset.union_subset (Finset.mem_powerset.1 hXV) hTV
        have hsdiff : (p.1 ∪ p.2) \ p.1 = p.2 := Finset.union_sdiff_cancel_left hdisj
        have hb := bernProb_sdiff_eq hρ0 hρ1 (Finset.subset_union_left : p.1 ⊆ p.1 ∪ p.2) hZV
        rw [hsdiff] at hb
        simp only [φ]
        rw [hb, mul_div_assoc, mul_pow]
        ring
    _ = ∑ q_p ∈ S₁.image φ, bernProb V ρ q_p.1 * (q * (1 - ρ) / ρ) ^ q_p.2.card :=
        (Finset.sum_image (f := fun q_p : (Σ _ : Finset α, Finset α) =>
          bernProb V ρ q_p.1 * (q * (1 - ρ) / ρ) ^ q_p.2.card) hφ_inj).symm
    _ ≤ ∑ q_p ∈ S₂, bernProb V ρ q_p.1 * (q * (1 - ρ) / ρ) ^ q_p.2.card := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hφ_maps) ?_
        intro q_p _ _
        exact mul_nonneg (bernProb_nonneg V hρ0.le hρ1.le _) (pow_nonneg hc0 _)
    _ = ∑ Z ∈ ℬ, bernProb V ρ Z *
          ∑ T ∈ (Sstar Z).powerset.filter (fun T => ℓ_next < T.card),
            (q * (1 - ρ) / ρ) ^ T.card := by
        dsimp only [S₂]
        rw [Finset.sum_sigma (f := fun p : (Σ _ : Finset α, Finset α) =>
          bernProb V ρ p.1 * (q * (1 - ρ) / ρ) ^ p.2.card)]
        refine Finset.sum_congr rfl fun Z _ => ?_
        rw [Finset.mul_sum]
    _ ≤ ∑ Z ∈ ℬ, bernProb V ρ Z *
          ∑ t ∈ Finset.Icc (ℓ_next + 1) ℓ_prev,
            (ℓ_prev.choose t : ℝ) * (q * (1 - ρ) / ρ) ^ t := by
        refine Finset.sum_le_sum fun Z hZ => ?_
        exact mul_le_mul_of_nonneg_left
          (sum_powerset_filter_gt_le (hℋcard _ (hSstar Z hZ).1) hc0)
          (bernProb_nonneg V hρ0.le hρ1.le Z)
    _ = (∑ t ∈ Finset.Icc (ℓ_next + 1) ℓ_prev,
            (ℓ_prev.choose t : ℝ) * (q * (1 - ρ) / ρ) ^ t) *
          ∑ Z ∈ ℬ, bernProb V ρ Z := by
        rw [← Finset.sum_mul, mul_comm]

/-! ## 5. Analytic and Tail-Sum Bounds -/

private lemma neg_log_one_sub_le {u : ℝ} (_h0 : 0 < u) (h1 : u < 1) :
    - Real.log (1 - u) ≤ u / (1 - u) := by
  have h1u : 0 < 1 - u := sub_pos.2 h1
  have hinv : 0 < (1 - u)⁻¹ := inv_pos.2 h1u
  have h := Real.log_le_sub_one_of_pos hinv
  rw [Real.log_inv] at h
  have heq : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [h1u.ne']; ring
  linarith

private lemma monotoneOn_neg_log_one_sub_div :
    MonotoneOn (fun u : ℝ => - Real.log (1 - u) / u) (Set.Ioo 0 1) := by
  let f : ℝ → ℝ := fun u => - Real.log (1 - u) / u
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt f ((u / (1 - u) + Real.log (1 - u)) / u ^ 2) u := by
    intro u hu
    have hu0 : u ≠ 0 := hu.1.ne'
    have h1u : 1 - u ≠ 0 := (sub_pos.2 hu.2).ne'
    have hlog : HasDerivAt (fun x => - Real.log (1 - x)) (1 / (1 - u)) u := by
      have h1 : HasDerivAt (fun x => 1 - x) (-1) u := (hasDerivAt_id u).const_sub 1
      have h2 : HasDerivAt (fun x => Real.log (1 - x)) ((-1) / (1 - u)) u := h1.log h1u
      convert h2.neg using 1
      ring
    have hdiv := hlog.div (hasDerivAt_id u) hu0
    have hfeq : ((fun x => - Real.log (1 - x)) / id) = f := by funext x; rfl
    rw [hfeq] at hdiv
    convert hdiv using 1
    simp only [id_eq]
    field_simp [hu0, h1u]
    ring
  refine monotoneOn_of_deriv_nonneg (convex_Ioo 0 1) ?_ ?_ ?_
  · exact fun u hu => (hderiv u hu).continuousAt.continuousWithinAt
  · exact fun u hu => (hderiv u (interior_subset hu)).differentiableAt.differentiableWithinAt
  · intro u hu
    have hu' : u ∈ Set.Ioo (0 : ℝ) 1 := interior_subset hu
    rw [(hderiv u hu').deriv]
    have hnum : 0 ≤ u / (1 - u) + Real.log (1 - u) := by
      linarith [neg_log_one_sub_le hu'.1 hu'.2]
    exact div_nonneg hnum (sq_nonneg u)

private lemma neg_log_one_sub_div_le {ρ₀ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 2 / 3) :
    - Real.log (1 - ρ₀) / ρ₀ ≤ (3 / 2 : ℝ) * Real.log 3 := by
  have hle := monotoneOn_neg_log_one_sub_div ⟨hρ0, by linarith⟩ ⟨by norm_num, by norm_num⟩ hρ1
  dsimp only at hle
  have hval : - Real.log (1 - (2 / 3 : ℝ)) / (2 / 3 : ℝ) = (3 / 2 : ℝ) * Real.log 3 := by
    have h13 : (1 : ℝ) - 2 / 3 = (3 : ℝ)⁻¹ := by norm_num
    rw [h13, Real.log_inv]
    ring
  linarith

private lemma neg_log_one_sub_mul_le {η ρ₀ : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) :
    - Real.log (1 - η * ρ₀) ≤ η * (- Real.log (1 - ρ₀)) := by
  have hηρ_pos : 0 < η * ρ₀ := mul_pos hη0 hρ0
  have hηρ_le : η * ρ₀ ≤ ρ₀ := by nlinarith
  have hηρ_lt1 : η * ρ₀ < 1 := lt_of_le_of_lt hηρ_le hρ1
  have hmono := monotoneOn_neg_log_one_sub_div ⟨hηρ_pos, hηρ_lt1⟩ ⟨hρ0, hρ1⟩ hηρ_le
  have hmul := mul_le_mul_of_nonneg_left hmono hηρ_pos.le
  have h1 : η * ρ₀ * (- Real.log (1 - η * ρ₀) / (η * ρ₀)) = - Real.log (1 - η * ρ₀) := by
    field_simp [hηρ_pos.ne']
  have h2 : η * ρ₀ * (- Real.log (1 - ρ₀) / ρ₀) = η * (- Real.log (1 - ρ₀)) := by
    field_simp [hρ0.ne']
  linarith

private lemma log_three_lt : Real.log 3 < (1.1062 : ℝ) := by
  have h81 : Real.log (81 / 64 : ℝ) ≤ 81 / 64 - 1 :=
    Real.log_le_sub_one_of_pos (by norm_num)
  have h4 : 4 * Real.log 3 = 6 * Real.log 2 + Real.log (81 / 64 : ℝ) := by
    have h1 : (81 : ℝ) = 3 ^ 4 := by norm_num
    have h2 : (64 : ℝ) = 2 ^ 6 := by norm_num
    rw [Real.log_div (by norm_num) (by norm_num), h1, h2, Real.log_pow, Real.log_pow]
    push_cast
    ring
  linarith [Real.log_two_lt_d9]

private lemma exp_sub_one_le_mul_div {x δ : ℝ} (hx0 : 0 ≤ x) (hxδ : x ≤ δ) (hδ0 : 0 < δ) :
    Real.exp x - 1 ≤ ((Real.exp δ - 1) / δ) * x := by
  have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ δ)
    (show 0 ≤ 1 - x / δ by rw [sub_nonneg, div_le_one hδ0]; exact hxδ)
    (div_nonneg hx0 hδ0.le) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at hconv
  have hx_eq : x / δ * δ = x := div_mul_cancel₀ x hδ0.ne'
  rw [hx_eq] at hconv
  have hrhs : (1 - x / δ) + x / δ * Real.exp δ - 1 = ((Real.exp δ - 1) / δ) * x := by
    field_simp [hδ0.ne']
    ring
  linarith

private lemma sum_Icc_choose_upper_half (ℓ : ℕ) :
    ∑ t ∈ Finset.Icc (ℓ + 1) (2 * ℓ + 1), (2 * ℓ + 1).choose t = 4 ^ ℓ := by
  have hsymm : ∑ t ∈ Finset.Icc (ℓ + 1) (2 * ℓ + 1), (2 * ℓ + 1).choose t =
      ∑ t ∈ Finset.range (ℓ + 1), (2 * ℓ + 1).choose t := by
    refine Finset.sum_nbij' (fun t => 2 * ℓ + 1 - t) (fun t => 2 * ℓ + 1 - t) ?_ ?_ ?_ ?_ ?_
    · intro t ht
      rcases Finset.mem_Icc.1 ht with ⟨h1, h2⟩
      exact Finset.mem_range.2 (by omega)
    · intro t ht
      have hlt := Finset.mem_range.1 ht
      exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
    · intro t ht
      rcases Finset.mem_Icc.1 ht with ⟨h1, h2⟩
      omega
    · intro t ht
      have hlt := Finset.mem_range.1 ht
      omega
    · intro t ht
      rcases Finset.mem_Icc.1 ht with ⟨_, h2⟩
      exact (Nat.choose_symm h2).symm
  have hdisj : Disjoint (Finset.range (ℓ + 1)) (Finset.Icc (ℓ + 1) (2 * ℓ + 1)) := by
    rw [Finset.disjoint_left]
    intro t ht1 ht2
    have h1 := Finset.mem_range.1 ht1
    have h2 := (Finset.mem_Icc.1 ht2).1
    omega
  have hunion : Finset.range (ℓ + 1) ∪ Finset.Icc (ℓ + 1) (2 * ℓ + 1) =
      Finset.range (2 * ℓ + 2) := by
    ext t
    simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]
    omega
  have htot : ∑ t ∈ Finset.range (ℓ + 1), (2 * ℓ + 1).choose t +
      ∑ t ∈ Finset.Icc (ℓ + 1) (2 * ℓ + 1), (2 * ℓ + 1).choose t = 2 ^ (2 * ℓ + 1) := by
    rw [← Finset.sum_union hdisj, hunion, Nat.sum_range_choose]
  have hpow : 2 ^ (2 * ℓ + 1) = 2 * 4 ^ ℓ := by
    rw [pow_succ, pow_mul]
    norm_num
    ring
  omega

private lemma ell_ge_two_pow {r k : ℕ} (hr1 : 1 ≤ r) (hk1 : 1 ≤ k) (hk : k ≤ Nat.log 2 r) :
    2 ^ (k - 1) ≤ ell r (Nat.log 2 r + 1 - k) := by
  unfold ell
  have hpos : 0 < 2 ^ (Nat.log 2 r + 1 - k) := pow_pos (by decide) _
  refine (Nat.le_div_iff_mul_le hpos).2 ?_
  have hpow : 2 ^ (k - 1) * 2 ^ (Nat.log 2 r + 1 - k) = 2 ^ Nat.log 2 r := by
    rw [← pow_add]
    congr 1
    omega
  rw [hpow]
  exact Nat.pow_log_le_self 2 (by omega)

private noncomputable def tailCoeff (k : ℕ) : ℝ :=
  (64 / 9 : ℝ) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 * (0.1539 : ℝ) ^ (2 ^ (k - 1) - 1)

private lemma tailCoeff_nonneg (k : ℕ) : 0 ≤ tailCoeff k := by
  unfold tailCoeff
  positivity

private lemma tailCoeff_geom_step {k : ℕ} (hk : 4 ≤ k) :
    tailCoeff (k + 1) ≤ (1 / 10 : ℝ) * tailCoeff k := by
  unfold tailCoeff
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.2 (by omega)
  have hk_ge4 : (4 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hpoly : ((k : ℝ) + 2) ^ 2 ≤ (9 / 4 : ℝ) * (k : ℝ) ^ 2 := by nlinarith
  have hexp_ge : 2 ≤ 2 ^ (k - 1) := by
    have h1 : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    simpa using h1
  have hexp_eq : 2 ^ (k + 1 - 1) - 1 = (2 ^ (k - 1) - 1) + 2 ^ (k - 1) := by
    have hk1 : k + 1 - 1 = k := by omega
    rw [hk1]
    have h2 : 2 ^ k = 2 ^ (k - 1) + 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have hpos : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have hpow_le : (0.1539 : ℝ) ^ (2 ^ (k - 1)) ≤ (0.1539 : ℝ) ^ 2 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hexp_ge
  have hnum : (9 / 4 : ℝ) * (0.1539 : ℝ) ^ 2 ≤ 1 / 10 := by norm_num
  have hfac : ((k : ℝ) + 2) ^ 2 * (0.1539 : ℝ) ^ (2 ^ (k - 1)) ≤
      (1 / 10 : ℝ) * (k : ℝ) ^ 2 := by
    calc ((k : ℝ) + 2) ^ 2 * (0.1539 : ℝ) ^ (2 ^ (k - 1))
        ≤ ((9 / 4 : ℝ) * (k : ℝ) ^ 2) * (0.1539 : ℝ) ^ 2 :=
          mul_le_mul hpoly hpow_le (by positivity) (by positivity)
      _ = ((9 / 4 : ℝ) * (0.1539 : ℝ) ^ 2) * (k : ℝ) ^ 2 := by ring
      _ ≤ (1 / 10 : ℝ) * (k : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_right hnum (sq_nonneg _)
  have hbase : 0 ≤ (64 / 9 : ℝ) * ((k : ℝ) + 1) ^ 2 * (0.1539 : ℝ) ^ (2 ^ (k - 1) - 1) := by
    positivity
  have hmul := mul_le_mul_of_nonneg_left hfac hbase
  rw [hexp_eq, pow_add]
  push_cast
  linarith

private lemma tailCoeff_le_geom (j : ℕ) :
    tailCoeff (j + 4) ≤ tailCoeff 4 * (1 / 10 : ℝ) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc tailCoeff (j + 1 + 4) = tailCoeff ((j + 4) + 1) := by ring_nf
      _ ≤ (1 / 10 : ℝ) * tailCoeff (j + 4) := tailCoeff_geom_step (by omega)
      _ ≤ (1 / 10 : ℝ) * (tailCoeff 4 * (1 / 10 : ℝ) ^ j) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = tailCoeff 4 * (1 / 10 : ℝ) ^ (j + 1) := by rw [pow_succ]; ring

private lemma sum_tailCoeff_le (n : ℕ) :
    ∑ k ∈ Finset.Icc 2 n, tailCoeff k ≤ (43.15 : ℝ) := by
  have hsub : Finset.Icc 2 n ⊆ {2, 3} ∪ Finset.Icc 4 n := by
    intro k hk
    rcases Finset.mem_Icc.1 hk with ⟨h2, hn⟩
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_Icc]
    omega
  have htail4 : ∑ k ∈ Finset.Icc 4 n, tailCoeff k ≤ (10 / 9 : ℝ) * tailCoeff 4 := by
    have hsub4 : Finset.Icc 4 n ⊆ (Finset.range (n + 1)).image (· + 4) := by
      intro k hk
      rcases Finset.mem_Icc.1 hk with ⟨h4, hn⟩
      exact Finset.mem_image.2 ⟨k - 4, Finset.mem_range.2 (by omega), by omega⟩
    calc ∑ k ∈ Finset.Icc 4 n, tailCoeff k
        ≤ ∑ k ∈ (Finset.range (n + 1)).image (· + 4), tailCoeff k :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub4 (fun k _ _ => tailCoeff_nonneg k)
      _ = ∑ j ∈ Finset.range (n + 1), tailCoeff (j + 4) :=
          Finset.sum_image (fun a _ b _ h => by omega)
      _ ≤ ∑ j ∈ Finset.range (n + 1), tailCoeff 4 * (1 / 10 : ℝ) ^ j :=
          Finset.sum_le_sum fun j _ => tailCoeff_le_geom j
      _ = tailCoeff 4 * ∑ j ∈ Finset.range (n + 1), (1 / 10 : ℝ) ^ j := by
          rw [Finset.mul_sum]
      _ = tailCoeff 4 * (((1 / 10 : ℝ) ^ (n + 1) - 1) / ((1 / 10 : ℝ) - 1)) := by
          rw [geom_sum_eq (by norm_num)]
      _ ≤ (10 / 9 : ℝ) * tailCoeff 4 := by
          have hpow0 : (0 : ℝ) ≤ (1 / 10 : ℝ) ^ (n + 1) := by positivity
          have heq : ((1 / 10 : ℝ) ^ (n + 1) - 1) / ((1 / 10 : ℝ) - 1) =
              (10 / 9 : ℝ) * (1 - (1 / 10 : ℝ) ^ (n + 1)) := by ring
          have hfrac : ((1 / 10 : ℝ) ^ (n + 1) - 1) / ((1 / 10 : ℝ) - 1) ≤ 10 / 9 := by
            rw [heq]; linarith
          have hc4 : 0 ≤ tailCoeff 4 := tailCoeff_nonneg 4
          nlinarith
  have hnum : tailCoeff 2 + tailCoeff 3 + (10 / 9 : ℝ) * tailCoeff 4 ≤ (43.15 : ℝ) := by
    unfold tailCoeff
    norm_num
  have hdisj : Disjoint ({2, 3} : Finset ℕ) (Finset.Icc 4 n) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk1
    have h4 := (Finset.mem_Icc.1 hk2).1
    omega
  calc ∑ k ∈ Finset.Icc 2 n, tailCoeff k
      ≤ ∑ k ∈ ({2, 3} ∪ Finset.Icc 4 n), tailCoeff k :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun k _ _ => tailCoeff_nonneg k)
    _ = ∑ k ∈ ({2, 3} : Finset ℕ), tailCoeff k + ∑ k ∈ Finset.Icc 4 n, tailCoeff k :=
        Finset.sum_union hdisj
    _ = tailCoeff 2 + tailCoeff 3 + ∑ k ∈ Finset.Icc 4 n, tailCoeff k := by
        rw [Finset.sum_pair (by decide)]
    _ ≤ tailCoeff 2 + tailCoeff 3 + (10 / 9 : ℝ) * tailCoeff 4 := by linarith
    _ ≤ (43.15 : ℝ) := hnum

private lemma sum_roundCoeff_earlier_le {r : ℕ} {q ρ₀ η_m : ℝ}
    (hr1 : 1 ≤ r) (hm2 : 2 ≤ Nat.log 2 r + 1)
    (hq : 0 < q) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (hη0 : 0 < η_m) (hη1 : η_m < 1)
    (hL : (150 / η_m) * Real.log (Real.exp 1 * (r : ℝ)) ≤ ρ₀ / q) :
    ∑ i ∈ Finset.univ.erase (⟨Nat.log 2 r, by omega⟩ : Fin (Nat.log 2 r + 1)),
        roundCoeff r q (rhoSched (Nat.log 2 r + 1) ρ₀ η_m i) i.val ≤
      (64.56 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) := by
  set m := Nat.log 2 r + 1
  let iLast : Fin m := ⟨m - 1, by omega⟩
  have hm1 : m ≠ 1 := by omega
  set A : ℝ := η_m * (ρ₀ / q)
  have hA_pos : 0 < A := by positivity
  have hlog_ge : 1 + ((m - 1 : ℕ) : ℝ) * Real.log 2 ≤ Real.log (Real.exp 1 * (r : ℝ)) := by
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (by omega)
    rw [Real.log_mul (Real.exp_pos 1).ne' hr_pos.ne', Real.log_exp]
    have hpow : (2 : ℝ) ^ (m - 1) ≤ (r : ℝ) := by
      have h1 : 2 ^ Nat.log 2 r ≤ r := Nat.pow_log_le_self 2 (by omega)
      exact_mod_cast (show 2 ^ (m - 1) ≤ r by simpa [m] using h1)
    have hlog := Real.log_le_log (pow_pos (by norm_num) _) hpow
    rw [Real.log_pow] at hlog
    linarith
  have hA_ge_log : 150 * Real.log (Real.exp 1 * (r : ℝ)) ≤ A := by
    have hmul := mul_le_mul_of_nonneg_left hL hη0.le
    have hlhs : η_m * (150 / η_m * Real.log (Real.exp 1 * (r : ℝ))) =
        150 * Real.log (Real.exp 1 * (r : ℝ)) := by field_simp [hη0.ne']
    linarith
  have hA_gt : (253.97 : ℝ) < A := by
    have hm_sub_ge1 : (1 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ m - 1)
    have hlog2 := Real.log_two_gt_d9
    nlinarith
  have hA_div_m : (103.972 : ℝ) < A / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    rw [lt_div_iff₀ hm_pos]
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have h1 : (m : ℝ) * Real.log 2 < 1 + ((m - 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [hcast]
      linarith [Real.log_two_lt_d9]
    have h2 : 150 * ((m : ℝ) * Real.log 2) < A := by linarith
    have hlog2 := Real.log_two_gt_d9
    nlinarith
  -- Per-round x_i bounds for i ≠ iLast
  have hx_bound_k : ∀ i : Fin m, i ≠ iLast →
      q / rhoSched m ρ₀ η_m i ≤
        4 * ((m - 1 - i.val : ℕ) : ℝ) * (((m - 1 - i.val : ℕ) : ℝ) + 1) / (3 * A) := by
    intro i hi
    have hne : i.val + 1 ≠ m := by intro h; apply hi; ext; simp only [iLast]; omega
    have hk_pos : (0 : ℝ) < ((m - 1 - i.val : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hρ_ge : η_m * ρ₀ * (3 / (4 * ((m - 1 - i.val : ℕ) : ℝ) *
        (((m - 1 - i.val : ℕ) : ℝ) + 1))) ≤ rhoSched m ρ₀ η_m i := by
      simp only [rhoSched, hm1, hne, ↓reduceIte]
      have hterm : 0 ≤ 1 / (4 * (m : ℝ)) := by positivity
      nlinarith [mul_pos hη0 hρ0]
    calc q / rhoSched m ρ₀ η_m i
        ≤ q / (η_m * ρ₀ * (3 / (4 * ((m - 1 - i.val : ℕ) : ℝ) *
            (((m - 1 - i.val : ℕ) : ℝ) + 1)))) :=
          div_le_div_of_nonneg_left hq.le (by positivity) hρ_ge
      _ = 4 * ((m - 1 - i.val : ℕ) : ℝ) * (((m - 1 - i.val : ℕ) : ℝ) + 1) / (3 * A) := by
          dsimp only [A]
          field_simp [hη0.ne', hρ0.ne', hq.ne', hk_pos.ne']
  have h4x_lt : ∀ i : Fin m, i ≠ iLast →
      4 * (q / rhoSched m ρ₀ η_m i) < (0.1539 : ℝ) := by
    intro i hi
    have hne : i.val + 1 ≠ m := by intro h; apply hi; ext; simp only [iLast]; omega
    have hk_pos : (0 : ℝ) < ((m - 1 - i.val : ℕ) : ℝ) := Nat.cast_pos.2 (by omega)
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.2 (by omega)
    have hρ_ge : η_m * ρ₀ * (1 / (4 * (m : ℝ))) ≤ rhoSched m ρ₀ η_m i := by
      simp only [rhoSched, hm1, hne, ↓reduceIte]
      have hterm : 0 ≤ 3 / (4 * ((m - 1 - i.val : ℕ) : ℝ) *
          (((m - 1 - i.val : ℕ) : ℝ) + 1)) := by positivity
      nlinarith [mul_pos hη0 hρ0]
    have hx_le : q / rhoSched m ρ₀ η_m i ≤ 4 * (m : ℝ) / A := by
      calc q / rhoSched m ρ₀ η_m i
          ≤ q / (η_m * ρ₀ * (1 / (4 * (m : ℝ)))) :=
            div_le_div_of_nonneg_left hq.le (by positivity) hρ_ge
        _ = 4 * (m : ℝ) / A := by
            dsimp only [A]
            field_simp [hη0.ne', hρ0.ne', hq.ne', hm_pos.ne']
    have h1 : 4 * (4 * (m : ℝ) / A) = 16 / (A / (m : ℝ)) := by
      field_simp [hA_pos.ne', hm_pos.ne']
      ring
    have h2 : 16 / (A / (m : ℝ)) < (0.1539 : ℝ) := by
      rw [div_lt_iff₀ (by positivity : (0 : ℝ) < A / (m : ℝ))]
      linarith
    linarith
  -- Split off penultimate round iPenult = ⟨m - 2, _⟩ (k = 1)
  let iPenult : Fin m := ⟨m - 2, by omega⟩
  have hiPenult_ne : iPenult ≠ iLast := by
    intro h; have := congrArg Fin.val h; simp only [iPenult, iLast] at this; omega
  have hPenult_bound :
      roundCoeff r q (rhoSched m ρ₀ η_m iPenult) iPenult.val ≤ (21.41 : ℝ) / A ^ 2 := by
    let x1 := q / rhoSched m ρ₀ η_m iPenult
    have hx1_pos : 0 < x1 := div_pos hq (rhoSched_pos hρ0 hη0 hη1 iPenult)
    have hx1_le : x1 ≤ 8 / (3 * A) := by
      have h := hx_bound_k iPenult hiPenult_ne
      have hk1 : m - 1 - iPenult.val = 1 := by simp only [iPenult]; omega
      rw [hk1] at h
      push_cast at h
      linarith
    have hx1_lt : x1 < (0.01051 : ℝ) := by
      have h1 : 8 / (3 * A) < (0.01051 : ℝ) := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
    have hℓ_next : ell r (iPenult.val + 1) = 1 := by
      have heq : iPenult.val + 1 = Nat.log 2 r := by simp only [iPenult, m]; omega
      rw [heq]; exact ell_log_eq_one hr1
    have hℓ_prev_le : ell r iPenult.val ≤ 3 := by
      have h := ell_le_two_mul_succ_add_one r iPenult.val
      omega
    have hc0 : 0 ≤ q * (1 - rhoSched m ρ₀ η_m iPenult) / rhoSched m ρ₀ η_m iPenult :=
      div_nonneg (mul_nonneg hq.le (sub_nonneg.2 (rhoSched_lt_one hρ0 hρ1 hη0 hη1 iPenult).le))
        (rhoSched_pos hρ0 hη0 hη1 iPenult).le
    have hc_le : q * (1 - rhoSched m ρ₀ η_m iPenult) / rhoSched m ρ₀ η_m iPenult ≤ x1 := by
      have hρp := rhoSched_pos hρ0 hη0 hη1 iPenult
      calc q * (1 - rhoSched m ρ₀ η_m iPenult) / rhoSched m ρ₀ η_m iPenult
          ≤ q * 1 / rhoSched m ρ₀ η_m iPenult := by gcongr; linarith
        _ = x1 := by ring
    have hS1 : roundCoeff r q (rhoSched m ρ₀ η_m iPenult) iPenult.val ≤ 3 * x1 ^ 2 + x1 ^ 3 := by
      calc roundCoeff r q (rhoSched m ρ₀ η_m iPenult) iPenult.val
          ≤ ∑ t ∈ Finset.Icc 2 (ell r iPenult.val),
              ((ell r iPenult.val).choose t : ℝ) * x1 ^ t := by
            unfold roundCoeff
            rw [hℓ_next]
            refine Finset.sum_le_sum fun t _ => ?_
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hc0 hc_le t) (Nat.cast_nonneg _)
        _ ≤ ∑ t ∈ Finset.Icc 2 3, ((3 : ℕ).choose t : ℝ) * x1 ^ t := by
            calc ∑ t ∈ Finset.Icc 2 (ell r iPenult.val),
                    ((ell r iPenult.val).choose t : ℝ) * x1 ^ t
                ≤ ∑ t ∈ Finset.Icc 2 (ell r iPenult.val), ((3 : ℕ).choose t : ℝ) * x1 ^ t := by
                  refine Finset.sum_le_sum fun t _ => ?_
                  exact mul_le_mul_of_nonneg_right
                    (by exact_mod_cast Nat.choose_le_choose t hℓ_prev_le) (pow_nonneg hx1_pos.le t)
              _ ≤ ∑ t ∈ Finset.Icc 2 3, ((3 : ℕ).choose t : ℝ) * x1 ^ t := by
                  refine Finset.sum_le_sum_of_subset_of_nonneg
                    (Finset.Icc_subset_Icc_right hℓ_prev_le) ?_
                  intro t _ _
                  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx1_pos.le t)
        _ = 3 * x1 ^ 2 + x1 ^ 3 := by
            have hIcc : Finset.Icc 2 3 = {2, 3} := by decide
            rw [hIcc, Finset.sum_pair (by decide)]
            norm_num
    have hx1_sq : x1 ^ 2 ≤ (64 / 9 : ℝ) / A ^ 2 := by
      have hsq := pow_le_pow_left₀ hx1_pos.le hx1_le 2
      have heq : (8 / (3 * A)) ^ 2 = (64 / 9 : ℝ) / A ^ 2 := by field_simp [hA_pos.ne']; ring
      linarith
    calc roundCoeff r q (rhoSched m ρ₀ η_m iPenult) iPenult.val
        ≤ x1 ^ 2 * (3 + x1) := by linarith
      _ ≤ ((64 / 9 : ℝ) / A ^ 2) * (3.01051 : ℝ) := by
          exact mul_le_mul hx1_sq (by linarith) (by positivity) (by positivity)
      _ ≤ (21.41 : ℝ) / A ^ 2 := by
          rw [div_mul_eq_mul_div]
          exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg A)
  -- Early rounds I_early = (univ.erase iLast).erase iPenult (k ≥ 2)
  let I_early := (Finset.univ.erase iLast).erase iPenult
  have hEarly_bound :
      ∑ i ∈ I_early, roundCoeff r q (rhoSched m ρ₀ η_m i) i.val ≤ (43.15 : ℝ) / A ^ 2 := by
    have hterm : ∀ i ∈ I_early,
        roundCoeff r q (rhoSched m ρ₀ η_m i) i.val ≤
          tailCoeff (m - 1 - i.val) / A ^ 2 := by
      intro i hi
      have hi_ne_pen : i ≠ iPenult := (Finset.mem_erase.1 hi).1
      have hi_ne_last : i ≠ iLast := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
      have hval_ne1 : i.val ≠ m - 2 := fun h => hi_ne_pen (Fin.ext h)
      have hval_ne2 : i.val ≠ m - 1 := fun h => hi_ne_last (Fin.ext h)
      set k := m - 1 - i.val
      have hk2 : 2 ≤ k := by omega
      have hkm : k ≤ Nat.log 2 r := by omega
      let x := q / rhoSched m ρ₀ η_m i
      have hx_pos : 0 < x := div_pos hq (rhoSched_pos hρ0 hη0 hη1 i)
      have h4x : 4 * x < (0.1539 : ℝ) := h4x_lt i hi_ne_last
      have hx_le1 : x ≤ 1 := by linarith
      have hc0 : 0 ≤ q * (1 - rhoSched m ρ₀ η_m i) / rhoSched m ρ₀ η_m i :=
        div_nonneg (mul_nonneg hq.le (sub_nonneg.2 (rhoSched_lt_one hρ0 hρ1 hη0 hη1 i).le))
          (rhoSched_pos hρ0 hη0 hη1 i).le
      have hc_le : q * (1 - rhoSched m ρ₀ η_m i) / rhoSched m ρ₀ η_m i ≤ x := by
        have hρp := rhoSched_pos hρ0 hη0 hη1 i
        calc q * (1 - rhoSched m ρ₀ η_m i) / rhoSched m ρ₀ η_m i
            ≤ q * 1 / rhoSched m ρ₀ η_m i := by gcongr; linarith
          _ = x := by ring
      set ℓ := ell r (i.val + 1)
      have hℓ_ge : 2 ^ (k - 1) ≤ ℓ := by
        have hidx : i.val + 1 = Nat.log 2 r + 1 - k := by omega
        dsimp only [ℓ]
        rw [hidx]
        exact ell_ge_two_pow hr1 (by omega) hkm
      have hS_le : roundCoeff r q (rhoSched m ρ₀ η_m i) i.val ≤ x * (4 * x) ^ ℓ := by
        calc roundCoeff r q (rhoSched m ρ₀ η_m i) i.val
            ≤ ∑ t ∈ Finset.Icc (ℓ + 1) (ell r i.val),
                ((ell r i.val).choose t : ℝ) * x ^ (ℓ + 1) := by
              unfold roundCoeff
              refine Finset.sum_le_sum fun t ht => ?_
              have ht_ge : ℓ + 1 ≤ t := (Finset.mem_Icc.1 ht).1
              have hpow := (pow_le_pow_left₀ hc0 hc_le t).trans
                (pow_le_pow_of_le_one hx_pos.le hx_le1 ht_ge)
              exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg _)
          _ = (∑ t ∈ Finset.Icc (ℓ + 1) (ell r i.val),
                ((ell r i.val).choose t : ℝ)) * x ^ (ℓ + 1) := by rw [← Finset.sum_mul]
          _ ≤ (4 : ℝ) ^ ℓ * x ^ (ℓ + 1) := by
              refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hx_pos.le _)
              have hle_prev : ell r i.val ≤ 2 * ℓ + 1 := ell_le_two_mul_succ_add_one r i.val
              have hnat : ∑ t ∈ Finset.Icc (ℓ + 1) (ell r i.val), (ell r i.val).choose t ≤
                  4 ^ ℓ := by
                calc ∑ t ∈ Finset.Icc (ℓ + 1) (ell r i.val), (ell r i.val).choose t
                    ≤ ∑ t ∈ Finset.Icc (ℓ + 1) (ell r i.val), (2 * ℓ + 1).choose t :=
                      Finset.sum_le_sum fun t _ => Nat.choose_le_choose t hle_prev
                  _ ≤ ∑ t ∈ Finset.Icc (ℓ + 1) (2 * ℓ + 1), (2 * ℓ + 1).choose t :=
                      Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hle_prev)
                  _ = 4 ^ ℓ := sum_Icc_choose_upper_half ℓ
              exact_mod_cast hnat
          _ = x * (4 * x) ^ ℓ := by rw [pow_succ, mul_pow]; ring
      have hpow_ge1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
      have hx_k : x ≤ 4 * (k : ℝ) * ((k : ℝ) + 1) / (3 * A) := hx_bound_k i hi_ne_last
      have h4x_sq : 4 * x ^ 2 ≤ (64 / 9 : ℝ) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 / A ^ 2 := by
        have hsq := pow_le_pow_left₀ hx_pos.le hx_k 2
        have hmul := mul_le_mul_of_nonneg_left hsq (by norm_num : (0 : ℝ) ≤ 4)
        have heq : 4 * (4 * (k : ℝ) * ((k : ℝ) + 1) / (3 * A)) ^ 2 =
            (64 / 9 : ℝ) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 / A ^ 2 := by
          field_simp [hA_pos.ne']; ring
        linarith
      calc roundCoeff r q (rhoSched m ρ₀ η_m i) i.val
          ≤ x * (4 * x) ^ ℓ := hS_le
        _ ≤ x * (4 * x) ^ (2 ^ (k - 1)) := by
            refine mul_le_mul_of_nonneg_left ?_ hx_pos.le
            exact pow_le_pow_of_le_one (by positivity) (by linarith) hℓ_ge
        _ = (4 * x ^ 2) * (4 * x) ^ (2 ^ (k - 1) - 1) := by
            have h1 : 2 ^ (k - 1) = (2 ^ (k - 1) - 1) + 1 := by omega
            conv_lhs => rw [h1, pow_succ]
            ring
        _ ≤ ((64 / 9 : ℝ) * (k : ℝ) ^ 2 * ((k : ℝ) + 1) ^ 2 / A ^ 2) *
              (0.1539 : ℝ) ^ (2 ^ (k - 1) - 1) := by
            refine mul_le_mul h4x_sq ?_ (by positivity) (by positivity)
            exact pow_le_pow_left₀ (by positivity) h4x.le _
        _ = tailCoeff k / A ^ 2 := by unfold tailCoeff; ring
    have hbij : ∑ i ∈ I_early, tailCoeff (m - 1 - i.val) =
        ∑ k ∈ Finset.Icc 2 (m - 1), tailCoeff k := by
      refine Finset.sum_nbij' (fun i => m - 1 - i.val)
        (fun k => ⟨m - 1 - k, by omega⟩) ?_ ?_ ?_ ?_ ?_
      · intro i hi
        have h1 : i ≠ iPenult := (Finset.mem_erase.1 hi).1
        have h2 : i ≠ iLast := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
        have hv1 : i.val ≠ m - 2 := fun h => h1 (Fin.ext h)
        have hv2 : i.val ≠ m - 1 := fun h => h2 (Fin.ext h)
        exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
      · intro k hk
        rcases Finset.mem_Icc.1 hk with ⟨hk2, hkm⟩
        refine Finset.mem_erase.2 ⟨?_, Finset.mem_erase.2 ⟨?_, Finset.mem_univ _⟩⟩
        · intro heq; have := congrArg Fin.val heq; simp only [iPenult] at this; omega
        · intro heq; have := congrArg Fin.val heq; simp only [iLast] at this; omega
      · intro i hi
        have h1 : i ≠ iPenult := (Finset.mem_erase.1 hi).1
        have h2 : i ≠ iLast := (Finset.mem_erase.1 (Finset.mem_erase.1 hi).2).1
        have hv1 : i.val ≠ m - 2 := fun h => h1 (Fin.ext h)
        have hv2 : i.val ≠ m - 1 := fun h => h2 (Fin.ext h)
        ext; dsimp; omega
      · intro k hk
        rcases Finset.mem_Icc.1 hk with ⟨hk2, hkm⟩
        dsimp; omega
      · intro _ _; rfl
    calc ∑ i ∈ I_early, roundCoeff r q (rhoSched m ρ₀ η_m i) i.val
        ≤ ∑ i ∈ I_early, tailCoeff (m - 1 - i.val) / A ^ 2 := Finset.sum_le_sum hterm
      _ = (∑ i ∈ I_early, tailCoeff (m - 1 - i.val)) / A ^ 2 := by rw [← Finset.sum_div]
      _ = (∑ k ∈ Finset.Icc 2 (m - 1), tailCoeff k) / A ^ 2 := by rw [hbij]
      _ ≤ (43.15 : ℝ) / A ^ 2 :=
          div_le_div_of_nonneg_right (sum_tailCoeff_le (m - 1)) (sq_nonneg A)
  -- Combine penultimate + early rounds
  have hmem : iPenult ∈ Finset.univ.erase iLast :=
    Finset.mem_erase.2 ⟨hiPenult_ne, Finset.mem_univ _⟩
  have hsum_A2 : ∑ i ∈ Finset.univ.erase iLast,
      roundCoeff r q (rhoSched m ρ₀ η_m i) i.val ≤ (64.56 : ℝ) / A ^ 2 := by
    rw [← Finset.add_sum_erase _ _ hmem]
    have hadd : (21.41 : ℝ) / A ^ 2 + (43.15 : ℝ) / A ^ 2 = (64.56 : ℝ) / A ^ 2 := by ring
    linarith [hPenult_bound, hEarly_bound]
  have heq : (64.56 : ℝ) / A ^ 2 = (64.56 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) := by
    dsimp only [A]
    field_simp [hη0.ne', hρ0.ne', hq.ne']
  have hiLast_eq : (⟨Nat.log 2 r, by omega⟩ : Fin m) = iLast := by
    ext; simp only [iLast, m]; omega
  rw [hiLast_eq, ← heq]
  exact hsum_A2

private lemma roundCoeff_last_le_part1 {r : ℕ} {q ρ₀ η_m : ℝ}
    (hr1 : 1 ≤ r) (hq : 0 < q) (hρ0 : 0 < ρ₀) (hη0 : 0 < η_m) (hη1 : η_m < 1) :
    roundCoeff r q (rhoSched (Nat.log 2 r + 1) ρ₀ η_m ⟨Nat.log 2 r, by omega⟩) (Nat.log 2 r) ≤
      (1 / (1 - η_m)) * (q / ρ₀) := by
  set m := Nat.log 2 r + 1
  let iLast : Fin m := ⟨Nat.log 2 r, by omega⟩
  have hcoeff : roundCoeff r q (rhoSched m ρ₀ η_m iLast) (Nat.log 2 r) =
      q * (1 - rhoSched m ρ₀ η_m iLast) / rhoSched m ρ₀ η_m iLast := by
    unfold roundCoeff
    rw [ell_log_eq_one hr1, ell_log_succ_eq_zero r]
    simp
  rw [hcoeff]
  have hρ_ge : (1 - η_m) * ρ₀ ≤ rhoSched m ρ₀ η_m iLast := by
    unfold rhoSched
    split_ifs with hm1 hlast
    · nlinarith
    · exact le_rfl
    · exfalso; dsimp only [iLast, m] at hlast; omega
  have hρ_pos : 0 < rhoSched m ρ₀ η_m iLast := rhoSched_pos hρ0 hη0 hη1 iLast
  calc q * (1 - rhoSched m ρ₀ η_m iLast) / rhoSched m ρ₀ η_m iLast
      ≤ q * 1 / rhoSched m ρ₀ η_m iLast := by gcongr; linarith
    _ ≤ q * 1 / ((1 - η_m) * ρ₀) :=
        div_le_div_of_nonneg_left (by positivity) (mul_pos (sub_pos.2 hη1) hρ0) hρ_ge
    _ = (1 / (1 - η_m)) * (q / ρ₀) := by field_simp [(sub_pos.2 hη1).ne', hρ0.ne']

private lemma roundCoeff_last_le_part2 {r : ℕ} {q ρ₀ η_m : ℝ}
    (hr1 : 1 ≤ r) (hq : 0 < q) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 2 / 3)
    (hη0 : 0 < η_m) (hη1 : η_m < 1) :
    (- Real.log (1 - ρ₀)) *
      roundCoeff r q (rhoSched (Nat.log 2 r + 1) ρ₀ η_m ⟨Nat.log 2 r, by omega⟩) (Nat.log 2 r) ≤
      ((1 + η_m * Real.log 3) / (1 - η_m)) * q := by
  set m := Nat.log 2 r + 1
  let iLast : Fin m := ⟨Nat.log 2 r, by omega⟩
  have hρ_lt1 : ρ₀ < 1 := by linarith
  have hlog_pos : 0 < - Real.log (1 - ρ₀) := by
    have := Real.log_neg (sub_pos.2 hρ_lt1) (by linarith : 1 - ρ₀ < 1)
    linarith
  have hlog_le_log3 : - Real.log (1 - ρ₀) ≤ Real.log 3 := by
    have h13 : (3 : ℝ)⁻¹ ≤ 1 - ρ₀ := by linarith
    have := Real.log_le_log (by norm_num) h13
    rw [Real.log_inv] at this
    linarith
  have h1 : ((1 - ρ₀) / ρ₀) * (- Real.log (1 - ρ₀)) ≤ 1 := by
    have h := neg_log_one_sub_le hρ0 hρ_lt1
    have h1u : 0 < 1 - ρ₀ := sub_pos.2 hρ_lt1
    calc ((1 - ρ₀) / ρ₀) * (- Real.log (1 - ρ₀))
        ≤ ((1 - ρ₀) / ρ₀) * (ρ₀ / (1 - ρ₀)) :=
          mul_le_mul_of_nonneg_left h (div_nonneg h1u.le hρ0.le)
      _ = 1 := by field_simp [hρ0.ne', h1u.ne']
  have hcoeff : roundCoeff r q (rhoSched m ρ₀ η_m iLast) (Nat.log 2 r) =
      q * (1 - rhoSched m ρ₀ η_m iLast) / rhoSched m ρ₀ η_m iLast := by
    unfold roundCoeff
    rw [ell_log_eq_one hr1, ell_log_succ_eq_zero r]
    simp
  rw [hcoeff]
  have hρ_val : rhoSched m ρ₀ η_m iLast = if m = 1 then ρ₀ else (1 - η_m) * ρ₀ := by
    unfold rhoSched
    split_ifs with hm1 hlast
    · rfl
    · rfl
    · exfalso; dsimp only [iLast, m] at hlast; omega
  rw [hρ_val]
  split_ifs with hm1
  · have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    have hge1 : 1 ≤ (1 + η_m * Real.log 3) / (1 - η_m) := by
      rw [le_div_iff₀ (sub_pos.2 hη1)]
      nlinarith
    calc (- Real.log (1 - ρ₀)) * (q * (1 - ρ₀) / ρ₀)
        = (((1 - ρ₀) / ρ₀) * (- Real.log (1 - ρ₀))) * q := by ring
      _ ≤ 1 * q := mul_le_mul_of_nonneg_right h1 hq.le
      _ ≤ ((1 + η_m * Real.log 3) / (1 - η_m)) * q := mul_le_mul_of_nonneg_right hge1 hq.le
  · have hrewrite : (- Real.log (1 - ρ₀)) * (q * (1 - (1 - η_m) * ρ₀) / ((1 - η_m) * ρ₀)) =
        (1 / (1 - η_m)) *
          (((1 - ρ₀) / ρ₀) * (- Real.log (1 - ρ₀)) + η_m * (- Real.log (1 - ρ₀))) * q := by
      field_simp [(sub_pos.2 hη1).ne', hρ0.ne']
      ring
    rw [hrewrite]
    have hinner : ((1 - ρ₀) / ρ₀) * (- Real.log (1 - ρ₀)) + η_m * (- Real.log (1 - ρ₀)) ≤
        1 + η_m * Real.log 3 := by
      nlinarith
    have hdiv : (1 / (1 - η_m)) *
        (((1 - ρ₀) / ρ₀) * (- Real.log (1 - ρ₀)) + η_m * (- Real.log (1 - ρ₀))) ≤
        (1 + η_m * Real.log 3) / (1 - η_m) := by
      rw [one_div_mul_eq_div]
      exact div_le_div_of_nonneg_right hinner (sub_pos.2 hη1).le
    exact mul_le_mul_of_nonneg_right hdiv hq.le

/-! ## 6. General Schedule Reduction and Main Theorems (Lemma 2.3(1)–(2)) -/

private lemma parkPham_weighted_sum_le
    {V : Finset α} {ℱ : Finset (Finset α)} {r : ℕ} {q ρ₀ : ℝ}
    (hℱ : IsHypergraphOn V ℱ) (hbound : ∀ E ∈ ℱ, E.card ≤ r)
    (hq : 0 < q) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (ρ : Fin (Nat.log 2 r + 1) → ℝ)
    (hρ_pos : ∀ j, 0 < ρ j) (hρ_lt : ∀ j, ρ j < 1)
    (hρ_sum : ∑ j, ρ j ≤ ρ₀) :
    minCoverWeight V ℱ q * indepProb V ℱ ρ₀ ≤
      ∑ i : Fin (Nat.log 2 r + 1),
        roundCoeff r q (ρ i) i.val *
          (1 - indepProb V ℱ (1 - ∏ j : Fin (i.val + 1), (1 - ρ (Fin.castLE i.isLt j)))) := by
  let m := Nat.log 2 r + 1
  have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
  have heff_full : 0 < 1 - ∏ j : Fin m, (1 - ρ j) ∧ 1 - ∏ j : Fin m, (1 - ρ j) ≤ ρ₀ := by
    constructor
    · have hlt1 : ∏ j : Fin m, (1 - ρ j) < 1 := by
        let j0 : Fin m := ⟨0, by omega⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
        have h1 : 1 - ρ j0 < 1 := by linarith [hρ_pos j0]
        have h2 : ∏ j ∈ Finset.univ.erase j0, (1 - ρ j) ≤ 1 :=
          prod_one_sub_le_one (Finset.univ.erase j0) ρ
            (fun j _ => (hρ_pos j).le) (fun j _ => (hρ_lt j).le)
        have h3 : 0 ≤ ∏ j ∈ Finset.univ.erase j0, (1 - ρ j) :=
          Finset.prod_nonneg fun j _ => sub_nonneg.2 (hρ_lt j).le
        nlinarith [hρ_lt j0]
      linarith
    · exact (one_sub_prod_le_sum Finset.univ ρ
        (fun j _ => (hρ_pos j).le) (fun j _ => (hρ_lt j).le)).trans hρ_sum
  have hPart1 : minCoverWeight V ℱ q * indepProb V ℱ ρ₀ ≤
      ∑ i : Fin m, ∑ W ∈ prodSpace V m,
        prodWeight V ρ W * coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) := by
    have hind_eq : ∑ W ∈ (prodSpace V m).filter (fun W => unionAll W ∈ indepSets V ℱ),
        prodWeight V ρ W = indepProb V ℱ (1 - ∏ j : Fin m, (1 - ρ j)) := by
      have h := sum_prodWeight_unionAll V ρ (fun U => if U ∈ indepSets V ℱ then (1 : ℝ) else 0)
      simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h
      rw [h]
      unfold indepProb
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext U
      simp only [Finset.mem_filter, Finset.mem_powerset, mem_indepSets]
      tauto
    have hind_ge : indepProb V ℱ ρ₀ ≤ indepProb V ℱ (1 - ∏ j : Fin m, (1 - ρ j)) :=
      indepProb_antitone hℱ heff_full.1 heff_full.2 hρ1
    calc minCoverWeight V ℱ q * indepProb V ℱ ρ₀
        ≤ minCoverWeight V ℱ q *
            ∑ W ∈ (prodSpace V m).filter (fun W => unionAll W ∈ indepSets V ℱ),
              prodWeight V ρ W := by
          rw [hind_eq]
          exact mul_le_mul_of_nonneg_left hind_ge (minCoverWeight_nonneg hq.le)
      _ = ∑ W ∈ (prodSpace V m).filter (fun W => unionAll W ∈ indepSets V ℱ),
            prodWeight V ρ W * minCoverWeight V ℱ q := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun W _ => mul_comm _ _
      _ ≤ ∑ W ∈ (prodSpace V m).filter (fun W => unionAll W ∈ indepSets V ℱ),
            prodWeight V ρ W *
              ∑ i : Fin m, coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) := by
          refine Finset.sum_le_sum fun W hW => ?_
          have hindW : unionAll W ∈ indepSets V ℱ := (Finset.mem_filter.1 hW).2
          have hcov := isCover_biUnion_roundU hbound W hindW
          have hle : minCoverWeight V ℱ q ≤
              ∑ i : Fin m, coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) :=
            (minCoverWeight_le_coverWeight hℱ hq.le hcov).trans
              (coverWeight_biUnion_le Finset.univ _ hq.le)
          exact mul_le_mul_of_nonneg_left hle
            (prodWeight_nonneg V (fun j => (hρ_pos j).le) (fun j => (hρ_lt j).le) W)
      _ ≤ ∑ W ∈ prodSpace V m,
            prodWeight V ρ W *
              ∑ i : Fin m, coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
          intro W _ _
          exact mul_nonneg
            (prodWeight_nonneg V (fun j => (hρ_pos j).le) (fun j => (hρ_lt j).le) W)
            (Finset.sum_nonneg fun i _ => coverWeight_nonneg hq.le _)
      _ = ∑ i : Fin m, ∑ W ∈ prodSpace V m,
            prodWeight V ρ W *
              coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_comm
  have hPart2 : ∀ i : Fin m,
      ∑ W ∈ prodSpace V m,
        prodWeight V ρ W * coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W)) ≤
      roundCoeff r q (ρ i) i.val *
        (1 - indepProb V ℱ (1 - ∏ j : Fin (i.val + 1), (1 - ρ (Fin.castLE i.isLt j)))) := by
    intro i
    let ρ_pre : Fin (i.val + 1) → ℝ := fun j => ρ (Fin.castLE i.isLt j)
    have hρ_last : ρ_pre (Fin.last i.val) = ρ i := rfl
    calc ∑ W ∈ prodSpace V m,
          prodWeight V ρ W * coverWeight q (roundU ℱ r i.val (prefixFun (i.val + 1) i.isLt W))
        = ∑ W' ∈ prodSpace V (i.val + 1),
            prodWeight V ρ_pre W' * coverWeight q (roundU ℱ r i.val W') :=
          sum_prodWeight_prefix V i.isLt ρ (fun W' => coverWeight q (roundU ℱ r i.val W'))
      _ = ∑ W₀ ∈ prodSpace V i.val, prodWeight V (Fin.init ρ_pre) W₀ *
            ∑ X ∈ V.powerset, bernProb V (ρ i) X *
              coverWeight q (roundU_step (ell r (i.val + 1)) (stateH ℱ r i.val W₀) X) := by
          have h := sum_prodWeight_split_succ V ρ_pre
            (fun W₀ X => coverWeight q (roundU_step (ell r (i.val + 1)) (stateH ℱ r i.val W₀) X))
          rw [hρ_last] at h
          exact h
      _ ≤ ∑ W₀ ∈ prodSpace V i.val, prodWeight V (Fin.init ρ_pre) W₀ *
            (roundCoeff r q (ρ i) i.val *
              ∑ Z ∈ V.powerset.filter (fun Z => Z ∉ indepSets V (stateH ℱ r i.val W₀)),
                bernProb V (ρ i) Z) := by
          refine Finset.sum_le_sum fun W₀ _ => ?_
          refine mul_le_mul_of_nonneg_left ?_
            (prodWeight_nonneg V (fun j => (hρ_pos _).le) (fun j => (hρ_lt _).le) W₀)
          exact switching_step_bound
            (stateH_subset_V hℱ i.val W₀)
            (stateH_card_le hbound i.val W₀)
            hq (hρ_pos i) (hρ_lt i)
      _ ≤ ∑ W₀ ∈ prodSpace V i.val, prodWeight V (Fin.init ρ_pre) W₀ *
            (roundCoeff r q (ρ i) i.val *
              ∑ Z ∈ V.powerset.filter (fun Z => unionAll W₀ ∪ Z ∉ indepSets V ℱ),
                bernProb V (ρ i) Z) := by
          refine Finset.sum_le_sum fun W₀ _ => ?_
          refine mul_le_mul_of_nonneg_left ?_
            (prodWeight_nonneg V (fun j => (hρ_pos _).le) (fun j => (hρ_lt _).le) W₀)
          have hrc0 : 0 ≤ roundCoeff r q (ρ i) i.val := by
            unfold roundCoeff
            exact Finset.sum_nonneg fun t _ =>
              mul_nonneg (Nat.cast_nonneg _)
                (pow_nonneg (div_nonneg (mul_nonneg hq.le (sub_nonneg.2 (hρ_lt i).le))
                  (hρ_pos i).le) t)
          refine mul_le_mul_of_nonneg_left ?_ hrc0
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_
            (fun Z _ _ => bernProb_nonneg V (hρ_pos i).le (hρ_lt i).le Z)
          intro Z hZ
          rcases Finset.mem_filter.1 hZ with ⟨hZV, hnotH⟩
          refine Finset.mem_filter.2 ⟨hZV, fun hindF => ?_⟩
          apply hnotH
          refine mem_indepSets.2 ⟨Finset.mem_powerset.1 hZV, fun H hH hHZ => ?_⟩
          rcases stateH_witness ℱ r i.val W₀ H hH with ⟨E, hE, hEsub⟩
          exact (mem_indepSets.1 hindF).2 E hE
            (hEsub.trans (Finset.union_subset (hHZ.trans Finset.subset_union_right)
              Finset.subset_union_left))
      _ = roundCoeff r q (ρ i) i.val *
            ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∉ indepSets V ℱ),
              prodWeight V ρ_pre W' := by
          have hsum_eq : ∑ W₀ ∈ prodSpace V i.val, prodWeight V (Fin.init ρ_pre) W₀ *
              ∑ Z ∈ V.powerset.filter (fun Z => unionAll W₀ ∪ Z ∉ indepSets V ℱ),
                bernProb V (ρ i) Z =
              ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∉ indepSets V ℱ),
                prodWeight V ρ_pre W' := by
            have h := sum_prodWeight_split_succ V ρ_pre
              (fun W₀ Z => if unionAll W₀ ∪ Z ∉ indepSets V ℱ then (1 : ℝ) else 0)
            rw [hρ_last] at h
            have hlhs : ∑ W' ∈ prodSpace V (i.val + 1),
                prodWeight V ρ_pre W' *
                  (if unionAll (Fin.init W') ∪ W' (Fin.last i.val) ∉ indepSets V ℱ then 1 else 0) =
                ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∉ indepSets V ℱ),
                  prodWeight V ρ_pre W' := by
              rw [Finset.sum_filter]
              refine Finset.sum_congr rfl fun W' _ => ?_
              have hu : unionAll W' = unionAll (Fin.init W') ∪ W' (Fin.last i.val) := by
                conv_lhs => rw [← Fin.snoc_init_self W']
                exact unionAll_snoc (Fin.init W') (W' (Fin.last i.val))
              rw [hu]
              split_ifs <;> ring
            rw [← hlhs, h]
            refine Finset.sum_congr rfl fun W₀ _ => ?_
            congr 1
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun Z _ => by split_ifs <;> ring
          rw [← hsum_eq, Finset.mul_sum]
          refine Finset.sum_congr rfl fun W₀ _ => by ring
      _ = roundCoeff r q (ρ i) i.val *
            (1 - indepProb V ℱ (1 - ∏ j : Fin (i.val + 1), (1 - ρ_pre j))) := by
          congr 1
          have hcompl :
              ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∉ indepSets V ℱ),
                prodWeight V ρ_pre W' +
              ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∈ indepSets V ℱ),
                prodWeight V ρ_pre W' = 1 := by
            have h := Finset.sum_filter_add_sum_filter_not (prodSpace V (i.val + 1))
              (fun W' => unionAll W' ∈ indepSets V ℱ) (prodWeight V ρ_pre)
            rw [sum_prodWeight] at h
            linarith
          have hind_pre :
              ∑ W' ∈ (prodSpace V (i.val + 1)).filter (fun W' => unionAll W' ∈ indepSets V ℱ),
                prodWeight V ρ_pre W' =
              indepProb V ℱ (1 - ∏ j : Fin (i.val + 1), (1 - ρ_pre j)) := by
            have h := sum_prodWeight_unionAll V ρ_pre
              (fun U => if U ∈ indepSets V ℱ then (1 : ℝ) else 0)
            simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter] at h
            rw [h]
            unfold indepProb
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext U
            simp only [Finset.mem_filter, Finset.mem_powerset, mem_indepSets]
            tauto
          linarith
  exact hPart1.trans (Finset.sum_le_sum fun i _ => hPart2 i)

private lemma prefix_eff_pos {m : ℕ} {ρ : Fin m → ℝ}
    (hρ_pos : ∀ j, 0 < ρ j) (hρ_lt : ∀ j, ρ j < 1) (i : Fin m) :
    0 < 1 - ∏ j : Fin (i.val + 1), (1 - ρ (Fin.castLE i.isLt j)) := by
  have hlt1 : ∏ j : Fin (i.val + 1), (1 - ρ (Fin.castLE i.isLt j)) < 1 := by
    let j0 : Fin (i.val + 1) := ⟨0, Nat.succ_pos _⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j0)]
    have h1 : 1 - ρ (Fin.castLE i.isLt j0) < 1 := by linarith [hρ_pos (Fin.castLE i.isLt j0)]
    have h2 : ∏ j ∈ Finset.univ.erase j0, (1 - ρ (Fin.castLE i.isLt j)) ≤ 1 :=
      prod_one_sub_le_one (Finset.univ.erase j0) (fun j => ρ (Fin.castLE i.isLt j))
        (fun j _ => (hρ_pos _).le) (fun j _ => (hρ_lt _).le)
    have h3 : 0 ≤ ∏ j ∈ Finset.univ.erase j0, (1 - ρ (Fin.castLE i.isLt j)) :=
      Finset.prod_nonneg fun j _ => sub_nonneg.2 (hρ_lt (Fin.castLE i.isLt j)).le
    nlinarith [hρ_lt (Fin.castLE i.isLt j0)]
  linarith

private lemma roundCoeff_nonneg {r k : ℕ} {q ρ : ℝ}
    (hq : 0 < q) (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    0 ≤ roundCoeff r q ρ k := by
  unfold roundCoeff
  exact Finset.sum_nonneg fun t _ =>
    mul_nonneg (Nat.cast_nonneg _)
      (pow_nonneg (div_nonneg (mul_nonneg hq.le (sub_nonneg.2 hρ1.le)) hρ0.le) t)

private lemma one_sub_indepProb_le_mul_negLogIndep
    {V : Finset α} {ℱ : Finset (Finset α)} {u ρ₀ η : ℝ}
    (hℱ : IsHypergraphOn V ℱ)
    (hu0 : 0 < u) (hu_le : u ≤ η * ρ₀)
    (hη0 : 0 < η) (hη1 : η < 1) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) :
    1 - indepProb V ℱ u ≤ η * negLogIndep V ℱ ρ₀ := by
  have hηρ_pos : 0 < η * ρ₀ := mul_pos hη0 hρ0
  have hηρ_le : η * ρ₀ ≤ ρ₀ := by nlinarith
  have hηρ_lt1 : η * ρ₀ < 1 := lt_of_le_of_lt hηρ_le hρ1
  have hu_lt1 : u < 1 := lt_of_le_of_lt hu_le hηρ_lt1
  have hind_u_pos : 0 < indepProb V ℱ u := indepProb_pos hℱ hu0 hu_lt1
  have h1 : 1 - indepProb V ℱ u ≤ negLogIndep V ℱ u := by
    have hexp : indepProb V ℱ u = Real.exp (- negLogIndep V ℱ u) := by
      unfold negLogIndep
      rw [neg_neg, Real.exp_log hind_u_pos]
    rw [hexp]
    linarith [Real.add_one_le_exp (- negLogIndep V ℱ u)]
  have h2 : negLogIndep V ℱ u ≤ negLogIndep V ℱ (η * ρ₀) := by
    unfold negLogIndep
    have hanti := indepProb_antitone hℱ hu0 hu_le hηρ_lt1
    have hind_ηρ_pos : 0 < indepProb V ℱ (η * ρ₀) := indepProb_pos hℱ hηρ_pos hηρ_lt1
    linarith [Real.log_le_log hind_ηρ_pos hanti]
  have h3 : negLogIndep V ℱ (η * ρ₀) ≤ η * negLogIndep V ℱ ρ₀ := by
    have hmono := monotoneOn_negLogIndep_div_neg_log hℱ ⟨hηρ_pos, hηρ_lt1⟩ ⟨hρ0, hρ1⟩ hηρ_le
    have hlog_ηρ : 0 < - Real.log (1 - η * ρ₀) := by
      linarith [Real.log_neg (sub_pos.2 hηρ_lt1) (by linarith : 1 - η * ρ₀ < 1)]
    have hlog_ρ : 0 < - Real.log (1 - ρ₀) := by
      linarith [Real.log_neg (sub_pos.2 hρ1) (by linarith : 1 - ρ₀ < 1)]
    have hdiv : negLogIndep V ℱ (η * ρ₀) ≤
        (- Real.log (1 - η * ρ₀)) * (negLogIndep V ℱ ρ₀ / (- Real.log (1 - ρ₀))) := by
      exact (div_le_iff₀ hlog_ηρ).1 hmono |>.trans_eq (mul_comm _ _)
    have hM0 : 0 ≤ negLogIndep V ℱ ρ₀ := negLogIndep_nonneg hℱ hρ0 hρ1
    have hlog_mul := neg_log_one_sub_mul_le hη0 hη1 hρ0 hρ1
    calc negLogIndep V ℱ (η * ρ₀)
        ≤ (- Real.log (1 - η * ρ₀)) * (negLogIndep V ℱ ρ₀ / (- Real.log (1 - ρ₀))) := hdiv
      _ ≤ (η * (- Real.log (1 - ρ₀))) * (negLogIndep V ℱ ρ₀ / (- Real.log (1 - ρ₀))) :=
          mul_le_mul_of_nonneg_right hlog_mul (div_nonneg hM0 hlog_ρ.le)
      _ = η * negLogIndep V ℱ ρ₀ := by
          have hlog_ne : Real.log (1 - ρ₀) ≠ 0 := by linarith
          field_simp [hlog_ne]
  linarith

/-- Lemma 2.3(1) (Unified 1-formula floor-free single-log sprinkle bound):
for any $r \ge 1$, $q > 0$, $\rho_0, \eta_m \in (0, 1)$ with
$L := \rho_0 / q \ge \frac{150}{\eta_m}\ln(e r)$,
$$\tau_q(\mathcal{F}) \le \Bigl(\frac{1}{1 - \eta_m} + \frac{65}{\eta_m^2 L}\Bigr)
  \frac{q}{\rho_0}\bigl(e^{M_{\rho_0}(\mathcal{F})} - 1\bigr).$$ -/
theorem parkPham_sprinkle_bound_part1
    {V : Finset α} {ℱ : Finset (Finset α)} {r : ℕ} {q ρ₀ η_m : ℝ}
    (hℱ : IsHypergraphOn V ℱ) (hr1 : 1 ≤ r) (hbound : ∀ E ∈ ℱ, E.card ≤ r)
    (hq : 0 < q) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (hη0 : 0 < η_m) (hη1 : η_m < 1)
    (hL : (150 / η_m) * Real.log (Real.exp 1 * (r : ℝ)) ≤ ρ₀ / q) :
    minCoverWeight V ℱ q ≤
      (1 / (1 - η_m) + 65 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) *
        (Real.exp (negLogIndep V ℱ ρ₀) - 1) := by
  by_cases hℱ0 : ℱ = ∅
  · subst hℱ0
    simp [minCoverWeight_empty V hq.le, negLogIndep_empty]
  · set m := Nat.log 2 r + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    let ρ : Fin m → ℝ := rhoSched m ρ₀ η_m
    have hρ_pos : ∀ j, 0 < ρ j := fun j => rhoSched_pos hρ0 hη0 hη1 j
    have hρ_lt : ∀ j, ρ j < 1 := fun j => rhoSched_lt_one hρ0 hρ1 hη0 hη1 j
    have hρ_sum : ∑ j, ρ j ≤ ρ₀ := sum_rhoSched_le hm1 hρ0 hη0
    have hweighted := parkPham_weighted_sum_le hℱ hbound hq hρ0 hρ1 ρ hρ_pos hρ_lt hρ_sum
    have hCombined : minCoverWeight V ℱ q * indepProb V ℱ ρ₀ ≤
        (∑ i : Fin m, roundCoeff r q (ρ i) i.val) * (1 - indepProb V ℱ ρ₀) := by
      calc minCoverWeight V ℱ q * indepProb V ℱ ρ₀
          ≤ ∑ i : Fin m, roundCoeff r q (ρ i) i.val *
              (1 - indepProb V ℱ (1 - ∏ j : Fin (i.val + 1), (1 - ρ (Fin.castLE i.isLt j)))) :=
            hweighted
        _ ≤ ∑ i : Fin m, roundCoeff r q (ρ i) i.val * (1 - indepProb V ℱ ρ₀) := by
            refine Finset.sum_le_sum fun i _ => ?_
            have heff0 := prefix_eff_pos hρ_pos hρ_lt i
            have heff_le : 1 - ∏ j : Fin (i.val + 1), (1 - ρ (Fin.castLE i.isLt j)) ≤ ρ₀ := by
              calc 1 - ∏ j : Fin (i.val + 1), (1 - ρ (Fin.castLE i.isLt j))
                  ≤ ∑ j : Fin (i.val + 1), ρ (Fin.castLE i.isLt j) :=
                    one_sub_prod_le_sum Finset.univ _
                      (fun j _ => (hρ_pos _).le) (fun j _ => (hρ_lt _).le)
                _ ≤ ∑ j : Fin m, ρ j := by
                    have hinj := Fin.castLE_injective i.isLt
                    rw [← Finset.sum_image (f := ρ) (fun a _ b _ h => hinj h)]
                    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                      (fun j _ _ => (hρ_pos j).le)
                _ ≤ ρ₀ := hρ_sum
            have hanti := indepProb_antitone hℱ heff0 heff_le hρ1
            exact mul_le_mul_of_nonneg_left (by linarith) (roundCoeff_nonneg hq (hρ_pos i) (hρ_lt i))
        _ = (∑ i : Fin m, roundCoeff r q (ρ i) i.val) * (1 - indepProb V ℱ ρ₀) := by
            rw [← Finset.sum_mul]
    let iLast : Fin m := ⟨Nat.log 2 r, by omega⟩
    have hS_bound : ∑ i : Fin m, roundCoeff r q (ρ i) i.val ≤
        (1 / (1 - η_m) + 65 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast)]
      have hLast := roundCoeff_last_le_part1 hr1 hq hρ0 hη0 hη1
      by_cases hm_eq : m = 1
      · have herase : Finset.univ.erase iLast = ∅ := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
            not_not]
          ext; simp only [iLast, m]; omega
        rw [herase, Finset.sum_empty, add_zero]
        have hnonneg : 0 ≤ (65 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) := by positivity
        linarith
      · have hm2 : 2 ≤ m := by omega
        have hEarlier := sum_roundCoeff_earlier_le hr1 hm2 hq hρ0 hρ1 hη0 hη1 hL
        have h65 : (64.56 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) ≤
            (65 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) := by
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hq.le hρ0.le)
          exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
        linarith
    have hind_pos : 0 < indepProb V ℱ ρ₀ := indepProb_pos hℱ hρ0 hρ1
    have hexp_eq : (1 - indepProb V ℱ ρ₀) / indepProb V ℱ ρ₀ =
        Real.exp (negLogIndep V ℱ ρ₀) - 1 := by
      have hexp : Real.exp (negLogIndep V ℱ ρ₀) = (indepProb V ℱ ρ₀)⁻¹ := by
        unfold negLogIndep
        rw [Real.exp_neg, Real.exp_log hind_pos]
      rw [hexp]
      field_simp [hind_pos.ne']
    have hnonneg : 0 ≤ Real.exp (negLogIndep V ℱ ρ₀) - 1 := by
      linarith [Real.one_le_exp (negLogIndep_nonneg hℱ hρ0 hρ1)]
    calc minCoverWeight V ℱ q
        ≤ (∑ i : Fin m, roundCoeff r q (ρ i) i.val) *
            ((1 - indepProb V ℱ ρ₀) / indepProb V ℱ ρ₀) := by
          rw [mul_div_assoc', le_div_iff₀ hind_pos]
          exact hCombined
      _ = (∑ i : Fin m, roundCoeff r q (ρ i) i.val) *
            (Real.exp (negLogIndep V ℱ ρ₀) - 1) := by rw [hexp_eq]
      _ ≤ (1 / (1 - η_m) + 65 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) *
            (Real.exp (negLogIndep V ℱ ρ₀) - 1) :=
          mul_le_mul_of_nonneg_right hS_bound hnonneg

/-- Lemma 2.3(2) (Small-probability single-log sprinkle bound for $\rho_0 \in (0, 2/3]$
and $M_{\rho_0}(\mathcal{F}) \le \delta_M$):
$$\tau_q(\mathcal{F}) \le \Bigl[\frac{1 + \eta_m \ln 3}{1 - \eta_m}\cdot\frac{e^{\delta_M} - 1}{\delta_M}
  + \frac{110 e^{\delta_M}}{\eta_m L}\Bigr]\frac{q}{-\ln(1 - \rho_0)}\,M_{\rho_0}(\mathcal{F}).$$ -/
theorem parkPham_sprinkle_bound_part2
    {V : Finset α} {ℱ : Finset (Finset α)} {r : ℕ} {q ρ₀ η_m δ_M : ℝ}
    (hℱ : IsHypergraphOn V ℱ) (hr1 : 1 ≤ r) (hbound : ∀ E ∈ ℱ, E.card ≤ r)
    (hq : 0 < q) (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ ≤ 2 / 3)
    (hη0 : 0 < η_m) (hη1 : η_m < 1)
    (hL : (150 / η_m) * Real.log (Real.exp 1 * (r : ℝ)) ≤ ρ₀ / q)
    (hδ0 : 0 < δ_M) (hM : negLogIndep V ℱ ρ₀ ≤ δ_M) :
    minCoverWeight V ℱ q ≤
      (((1 + η_m * Real.log 3) / (1 - η_m)) * ((Real.exp δ_M - 1) / δ_M) +
        110 * Real.exp δ_M / (η_m * (ρ₀ / q))) *
        (q / (- Real.log (1 - ρ₀))) * negLogIndep V ℱ ρ₀ := by
  by_cases hℱ0 : ℱ = ∅
  · subst hℱ0
    simp [minCoverWeight_empty V hq.le, negLogIndep_empty]
  · set m := Nat.log 2 r + 1
    have hm1 : 1 ≤ m := Nat.succ_le_succ (Nat.zero_le _)
    have hρ_lt1 : ρ₀ < 1 := by linarith
    have hlog_pos : 0 < - Real.log (1 - ρ₀) := by
      linarith [Real.log_neg (sub_pos.2 hρ_lt1) (by linarith : 1 - ρ₀ < 1)]
    let ρ : Fin m → ℝ := rhoSched m ρ₀ η_m
    have hρ_pos : ∀ j, 0 < ρ j := fun j => rhoSched_pos hρ0 hη0 hη1 j
    have hρ_lt : ∀ j, ρ j < 1 := fun j => rhoSched_lt_one hρ0 hρ_lt1 hη0 hη1 j
    have hρ_sum : ∑ j, ρ j ≤ ρ₀ := sum_rhoSched_le hm1 hρ0 hη0
    have hweighted := parkPham_weighted_sum_le hℱ hbound hq hρ0 hρ_lt1 ρ hρ_pos hρ_lt hρ_sum
    let iLast : Fin m := ⟨Nat.log 2 r, by omega⟩
    have hind_pos : 0 < indepProb V ℱ ρ₀ := indepProb_pos hℱ hρ0 hρ_lt1
    have hM0 : 0 ≤ negLogIndep V ℱ ρ₀ := negLogIndep_nonneg hℱ hρ0 hρ_lt1
    have hexp_inv : (indepProb V ℱ ρ₀)⁻¹ = Real.exp (negLogIndep V ℱ ρ₀) := by
      unfold negLogIndep
      rw [Real.exp_neg, Real.exp_log hind_pos]
    have hexp_eq : (1 - indepProb V ℱ ρ₀) / indepProb V ℱ ρ₀ =
        Real.exp (negLogIndep V ℱ ρ₀) - 1 := by
      rw [div_eq_mul_inv, hexp_inv]
      have hprod : indepProb V ℱ ρ₀ * Real.exp (negLogIndep V ℱ ρ₀) = 1 := by
        rw [← hexp_inv, mul_inv_cancel₀ hind_pos.ne']
      linarith
    -- Split weighted sum into iLast and earlier rounds
    have hSplit : minCoverWeight V ℱ q * indepProb V ℱ ρ₀ ≤
        roundCoeff r q (ρ iLast) iLast.val * (1 - indepProb V ℱ ρ₀) +
        (∑ i ∈ Finset.univ.erase iLast, roundCoeff r q (ρ i) i.val) *
          (η_m * negLogIndep V ℱ ρ₀) := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iLast)] at hweighted
      refine hweighted.trans (add_le_add ?_ ?_)
      · have heff0 := prefix_eff_pos hρ_pos hρ_lt iLast
        have heff_le : 1 - ∏ j : Fin (iLast.val + 1), (1 - ρ (Fin.castLE iLast.isLt j)) ≤ ρ₀ := by
          calc 1 - ∏ j : Fin (iLast.val + 1), (1 - ρ (Fin.castLE iLast.isLt j))
              ≤ ∑ j : Fin (iLast.val + 1), ρ (Fin.castLE iLast.isLt j) :=
                one_sub_prod_le_sum Finset.univ _
                  (fun j _ => (hρ_pos _).le) (fun j _ => (hρ_lt _).le)
            _ ≤ ∑ j : Fin m, ρ j := by
                have hinj := Fin.castLE_injective iLast.isLt
                rw [← Finset.sum_image (f := ρ) (fun a _ b _ h => hinj h)]
                exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
                  (fun j _ _ => (hρ_pos j).le)
            _ ≤ ρ₀ := hρ_sum
        have hanti := indepProb_antitone hℱ heff0 heff_le hρ_lt1
        exact mul_le_mul_of_nonneg_left (by linarith)
          (roundCoeff_nonneg hq (hρ_pos iLast) (hρ_lt iLast))
      · rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun i hi => ?_
        have hne : i ≠ iLast := (Finset.mem_erase.1 hi).1
        have hi_lt : i.val + 1 < m := by
          have : i.val ≠ Nat.log 2 r := fun h => hne (Fin.ext h)
          omega
        have heff0 := prefix_eff_pos hρ_pos hρ_lt i
        have heff_le : 1 - ∏ j : Fin (i.val + 1), (1 - ρ (Fin.castLE i.isLt j)) ≤ η_m * ρ₀ :=
          (one_sub_prod_le_sum Finset.univ _
            (fun j _ => (hρ_pos _).le) (fun j _ => (hρ_lt _).le)).trans
            (sum_rhoSched_prefix_le hρ0 hη0 hη1 hi_lt)
        exact mul_le_mul_of_nonneg_left
          (one_sub_indepProb_le_mul_negLogIndep hℱ heff0 heff_le hη0 hη1 hρ0 hρ_lt1)
          (roundCoeff_nonneg hq (hρ_pos i) (hρ_lt i))
    -- Divide by indepProb V ℱ ρ₀
    have hDiv : minCoverWeight V ℱ q ≤
        roundCoeff r q (ρ iLast) iLast.val * (Real.exp (negLogIndep V ℱ ρ₀) - 1) +
        (∑ i ∈ Finset.univ.erase iLast, roundCoeff r q (ρ i) i.val) *
          (η_m * Real.exp (negLogIndep V ℱ ρ₀) * negLogIndep V ℱ ρ₀) := by
      have h := (le_div_iff₀ hind_pos).2 hSplit
      rw [add_div, mul_div_assoc, hexp_eq] at h
      have hterm2 : (∑ i ∈ Finset.univ.erase iLast, roundCoeff r q (ρ i) i.val) *
            (η_m * negLogIndep V ℱ ρ₀) / indepProb V ℱ ρ₀ =
          (∑ i ∈ Finset.univ.erase iLast, roundCoeff r q (ρ i) i.val) *
            (η_m * Real.exp (negLogIndep V ℱ ρ₀) * negLogIndep V ℱ ρ₀) := by
        rw [div_eq_mul_inv, hexp_inv]; ring
      linarith
    -- Bound Term 1 (iLast)
    have hTerm1 : roundCoeff r q (ρ iLast) iLast.val * (Real.exp (negLogIndep V ℱ ρ₀) - 1) ≤
        ((1 + η_m * Real.log 3) / (1 - η_m)) * ((Real.exp δ_M - 1) / δ_M) *
          (q / (- Real.log (1 - ρ₀))) * negLogIndep V ℱ ρ₀ := by
      have hSlast : roundCoeff r q (ρ iLast) iLast.val ≤
          ((1 + η_m * Real.log 3) / (1 - η_m)) * (q / (- Real.log (1 - ρ₀))) := by
        have h := roundCoeff_last_le_part2 hr1 hq hρ0 hρ1 hη0 hη1
        rw [mul_div_assoc', le_div_iff₀ hlog_pos]
        linarith
      have hexp_le := exp_sub_one_le_mul_div hM0 hM hδ0
      have hnonneg1 : 0 ≤ Real.exp (negLogIndep V ℱ ρ₀) - 1 := by linarith [Real.one_le_exp hM0]
      have hnonneg2 : 0 ≤ ((1 + η_m * Real.log 3) / (1 - η_m)) * (q / (- Real.log (1 - ρ₀))) := by
        have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
        have : 0 < 1 - η_m := sub_pos.2 hη1
        positivity
      calc roundCoeff r q (ρ iLast) iLast.val * (Real.exp (negLogIndep V ℱ ρ₀) - 1)
          ≤ (((1 + η_m * Real.log 3) / (1 - η_m)) * (q / (- Real.log (1 - ρ₀)))) *
              (((Real.exp δ_M - 1) / δ_M) * negLogIndep V ℱ ρ₀) :=
            mul_le_mul hSlast hexp_le hnonneg1 hnonneg2
        _ = ((1 + η_m * Real.log 3) / (1 - η_m)) * ((Real.exp δ_M - 1) / δ_M) *
              (q / (- Real.log (1 - ρ₀))) * negLogIndep V ℱ ρ₀ := by ring
    -- Bound Term 2 (earlier rounds)
    have hTerm2 : (∑ i ∈ Finset.univ.erase iLast, roundCoeff r q (ρ i) i.val) *
          (η_m * Real.exp (negLogIndep V ℱ ρ₀) * negLogIndep V ℱ ρ₀) ≤
        (110 * Real.exp δ_M / (η_m * (ρ₀ / q))) *
          (q / (- Real.log (1 - ρ₀))) * negLogIndep V ℱ ρ₀ := by
      by_cases hm_eq : m = 1
      · have herase : Finset.univ.erase iLast = ∅ := by
          ext i
          simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.notMem_empty, iff_false,
            not_not]
          ext; simp only [iLast, m]; omega
        rw [herase, Finset.sum_empty, zero_mul]
        positivity
      · have hm2 : 2 ≤ m := by omega
        have hEarlier := sum_roundCoeff_earlier_le hr1 hm2 hq hρ0 hρ_lt1 hη0 hη1 hL
        have hexp_le : Real.exp (negLogIndep V ℱ ρ₀) ≤ Real.exp δ_M := Real.exp_le_exp.2 hM
        have hdiv_le : (- Real.log (1 - ρ₀)) / ρ₀ ≤ (3 / 2 : ℝ) * Real.log 3 :=
          neg_log_one_sub_div_le hρ0 hρ1
        have hnum : (64.56 : ℝ) * ((3 / 2 : ℝ) * Real.log 3) ≤ 110 := by
          linarith [log_three_lt]
        have hcoef : (64.56 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) * η_m ≤
            (110 / (η_m * (ρ₀ / q))) * (q / (- Real.log (1 - ρ₀))) := by
          have hlhs : (64.56 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) * η_m =
              ((64.56 : ℝ) * ((- Real.log (1 - ρ₀)) / ρ₀)) / (η_m * (ρ₀ / q)) *
                (q / (- Real.log (1 - ρ₀))) := by
            have hlog_ne : Real.log (1 - ρ₀) ≠ 0 := by linarith
            field_simp [hη0.ne', hρ0.ne', hq.ne', hlog_ne]
          rw [hlhs]
          refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hq.le hlog_pos.le)
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          have h1 : (64.56 : ℝ) * ((- Real.log (1 - ρ₀)) / ρ₀) ≤
              (64.56 : ℝ) * ((3 / 2 : ℝ) * Real.log 3) :=
            mul_le_mul_of_nonneg_left hdiv_le (by norm_num)
          linarith
        calc (∑ i ∈ Finset.univ.erase iLast, roundCoeff r q (ρ i) i.val) *
              (η_m * Real.exp (negLogIndep V ℱ ρ₀) * negLogIndep V ℱ ρ₀)
            ≤ ((64.56 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀)) *
                (η_m * Real.exp δ_M * negLogIndep V ℱ ρ₀) := by
              refine mul_le_mul hEarlier ?_ (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_left hexp_le hη0.le) hM0
          _ = ((64.56 / (η_m ^ 2 * (ρ₀ / q))) * (q / ρ₀) * η_m) *
                (Real.exp δ_M * negLogIndep V ℱ ρ₀) := by ring
          _ ≤ ((110 / (η_m * (ρ₀ / q))) * (q / (- Real.log (1 - ρ₀)))) *
                (Real.exp δ_M * negLogIndep V ℱ ρ₀) :=
              mul_le_mul_of_nonneg_right hcoef (by positivity)
          _ = (110 * Real.exp δ_M / (η_m * (ρ₀ / q))) *
                (q / (- Real.log (1 - ρ₀))) * negLogIndep V ℱ ρ₀ := by ring
    linarith

end ParkPhamBound

end OneDensityUniversality
