module

public import CliffSwitching
public import SmallEdge
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# HarrisThinning: Filtration-Free Single-Window Harris-Thinning Single-Log Bound

Formalizes Section 4.1, Proposition 4.1:
For any antichain $\mathcal{F} \subseteq 2^V \setminus \{\emptyset\}$ of maximum edge size
$r_0 \ge 1$ and maximum degree $\Delta(\mathcal{F}) \le \Delta_0$ ($\Delta_0 \ge 1$), and
$\rho_0 \in (0, \frac{1}{2\Delta_0})$, $q > 0$, $d_{\mathrm{H}} \in (0, 1/10]$,
$K_{\mathrm{sr}} \ge 30$ with
$$L := \frac{\rho_0}{q} \ge \max(180, 6 K_{\mathrm{sr}}, 4 d_{\mathrm{H}}^{-1}) \ln(e r_0 \Delta_0),$$
we have $\tau_q(\mathcal{F}) \le M(K_{\mathrm{sr}}) (1 + d_{\mathrm{H}}) q B_{\rho_0}(\mathcal{F})$.
-/

@[expose] public section

namespace OneDensityUniversality

open scoped BigOperators

section HarrisThinningSection

variable {α : Type*} [DecidableEq α]

/-! ## Analytic & Numeric Helpers -/

private lemma exp_one_third_le : Real.exp (1 / 3 : ℝ) ≤ (14 / 10 : ℝ) := by
  have h := Real.exp_bound (x := (1 / 3 : ℝ)) (n := 4)
    (by rw [abs_of_nonneg (by positivity)]; norm_num) (by norm_num)
  have habs := (abs_sub_le_iff.1 h).1
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_zero] at habs
  norm_num [Nat.factorial] at habs ⊢
  linarith

private lemma exp_four_thirds_le : Real.exp (4 / 3 : ℝ) ≤ (385 / 100 : ℝ) := by
  have h4 : (4 / 3 : ℝ) = (4 : ℕ) * (1 / 3 : ℝ) := by norm_num
  rw [h4, Real.exp_nat_mul]
  have h1 : Real.exp (1 / 3 : ℝ) ≤ (14 / 10 : ℝ) := exp_one_third_le
  have h0 : 0 ≤ Real.exp (1 / 3 : ℝ) := Real.exp_nonneg _
  calc (Real.exp (1 / 3 : ℝ)) ^ 4
      ≤ (14 / 10 : ℝ) ^ 4 := by gcongr
    _ ≤ 385 / 100 := by norm_num

private lemma ten_le_of_three_log_lt {r₀ : ℕ} (hr₀ : 1 ≤ r₀)
    (hlt : 3 * (1 + Real.log (r₀ : ℝ)) < (r₀ : ℝ)) : 10 ≤ r₀ := by
  by_contra h
  push Not at h
  have hlog2 : (0.693 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  by_cases h3 : r₀ ≤ 3
  · have hlog0 : 0 ≤ Real.log (r₀ : ℝ) := Real.log_nonneg (by exact_mod_cast hr₀)
    have hr3 : (r₀ : ℝ) ≤ 3 := by exact_mod_cast h3
    linarith
  · by_cases h7 : r₀ ≤ 7
    · have hr4 : (4 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast (show 4 ≤ r₀ by omega)
      have hlog4 : 2 * Real.log 2 ≤ Real.log (r₀ : ℝ) := by
        calc 2 * Real.log 2 = Real.log ((2 : ℝ) ^ (2 : ℕ)) := by rw [Real.log_pow]; norm_num
          _ = Real.log 4 := by norm_num
          _ ≤ Real.log (r₀ : ℝ) := Real.log_le_log (by positivity) hr4
      have hr7 : (r₀ : ℝ) ≤ 7 := by exact_mod_cast h7
      linarith
    · have hr8 : (8 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast (show 8 ≤ r₀ by omega)
      have hlog8 : 3 * Real.log 2 ≤ Real.log (r₀ : ℝ) := by
        calc 3 * Real.log 2 = Real.log ((2 : ℝ) ^ (3 : ℕ)) := by rw [Real.log_pow]; norm_num
          _ = Real.log 8 := by norm_num
          _ ≤ Real.log (r₀ : ℝ) := Real.log_le_log (by positivity) hr8
      have hr9 : (r₀ : ℝ) ≤ 9 := by exact_mod_cast (show r₀ ≤ 9 by omega)
      linarith

private lemma log_le_quad_of_ten_le {x : ℝ} (hx : 10 ≤ x) :
    (163 / 10 : ℝ) * Real.log x ≤ Real.log 2 * x ^ 2 := by
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog10 : Real.log 10 ≤ 4 * Real.log 2 := by
    calc Real.log 10 ≤ Real.log 16 := Real.log_le_log (by norm_num) (by norm_num)
      _ = Real.log ((2 : ℝ) ^ (4 : ℕ)) := by norm_num
      _ = 4 * Real.log 2 := by rw [Real.log_pow]; norm_num
  have hlog_div : Real.log (x / 10) ≤ x / 10 - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  have hlogx : Real.log x ≤ 1776 / 1000 + x / 10 := by
    have heq : Real.log x = Real.log 10 + Real.log (x / 10) := by
      rw [← Real.log_mul (by norm_num) (by positivity)]
      congr 1; ring
    linarith
  have h1 : (163 / 10 : ℝ) * Real.log x ≤ (453 / 100 : ℝ) * x := by
    nlinarith
  have h2 : (453 / 100 : ℝ) * x ≤ Real.log 2 * x ^ 2 := by
    nlinarith
  linarith

private lemma geom_sum_le_inv_one_sub {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (m : ℕ) :
    ∑ i ∈ Finset.range m, x ^ i ≤ 1 / (1 - x) := by
  rw [geom_sum_eq (ne_of_lt hx1)]
  have hpos : 0 < 1 - x := sub_pos.2 hx1
  have hrew : (x ^ m - 1) / (x - 1) = (1 - x ^ m) / (1 - x) := by
    field_simp [sub_ne_zero.2 (ne_of_lt hx1), ne_of_gt hpos]
    ring
  rw [hrew, div_le_div_iff_of_pos_right hpos]
  linarith [pow_nonneg hx0 m]

private lemma switching_alg_reduction
    {k_cur k_next : ℕ} {R_min : ℝ}
    (hk4 : 4 ≤ k_cur) (hk_half : k_cur - 1 ≤ 2 * k_next) (hRmin_gt1 : 1 < R_min) :
    (2 : ℝ) ^ (k_cur - 1) * ((R_min⁻¹) ^ k_next * (1 / (1 - R_min⁻¹))) ≤
      (4 / (R_min - 1)) * (2 / Real.sqrt R_min) ^ (k_cur - 3) := by
  have hRmin_pos : 0 < R_min := lt_trans zero_lt_one hRmin_gt1
  have hRmin_inv_lt1 : R_min⁻¹ < 1 := inv_lt_one_of_one_lt₀ hRmin_gt1
  have h1m_pos : 0 < 1 - R_min⁻¹ := sub_pos.2 hRmin_inv_lt1
  set sqR := Real.sqrt R_min
  have hsqR_pos : 0 < sqR := Real.sqrt_pos.2 hRmin_pos
  have hsqR_sq : sqR ^ 2 = R_min := Real.sq_sqrt (le_of_lt hRmin_pos)
  set b := 2 / sqR
  have hinv_sq : R_min⁻¹ = sqR⁻¹ ^ 2 := by
    rw [← hsqR_sq, inv_pow]
  have hsqinv_le1 : sqR⁻¹ ≤ 1 := by
    rw [inv_le_one₀ hsqR_pos]
    have : (1 : ℝ) ≤ sqR ^ 2 := by rw [hsqR_sq]; linarith
    nlinarith
  have hpow1 : (R_min⁻¹) ^ k_next ≤ sqR⁻¹ ^ (k_cur - 1) := by
    rw [hinv_sq, ← pow_mul]
    exact pow_le_pow_of_le_one (by positivity) hsqinv_le1 (by omega)
  have hpow2 : (2 : ℝ) ^ (k_cur - 1) * sqR⁻¹ ^ (k_cur - 1) = (sqR / 2) * b ^ k_cur := by
    have hk1 : k_cur = (k_cur - 1) + 1 := by omega
    conv_rhs => rw [hk1, pow_succ]
    rw [← mul_pow]
    have hmul : (2 : ℝ) * sqR⁻¹ = b := by simp [b, div_eq_mul_inv]
    rw [hmul]
    have h2 : sqR * b = 2 := by
      dsimp only [b]; field_simp [ne_of_gt hsqR_pos]
    calc b ^ (k_cur - 1) = (sqR * b / 2) * b ^ (k_cur - 1) := by rw [h2]; norm_num
      _ = (sqR / 2) * (b ^ (k_cur - 1) * b) := by ring
  have hcancel :
      (sqR / 2) * b ^ k_cur * (1 / (1 - R_min⁻¹)) = (4 / (R_min - 1)) * b ^ (k_cur - 3) := by
    have hk3 : k_cur = (k_cur - 3) + 3 := by omega
    conv_lhs => rw [hk3, pow_add]
    have hb3 : b ^ 3 = 8 / (R_min * sqR) := by
      have : b ^ 3 = 8 / sqR ^ 3 := by simp only [b, div_pow]; norm_num
      rw [this, show sqR ^ 3 = sqR ^ 2 * sqR by ring, hsqR_sq]
    rw [hb3]
    have hRne : R_min ≠ 0 := ne_of_gt hRmin_pos
    have hR1ne : R_min - 1 ≠ 0 := ne_of_gt (by linarith)
    have hsqne : sqR ≠ 0 := ne_of_gt hsqR_pos
    have h1inv : 1 - R_min⁻¹ = (R_min - 1) / R_min := by field_simp
    rw [h1inv]
    field_simp
    ring
  calc (2 : ℝ) ^ (k_cur - 1) * ((R_min⁻¹) ^ k_next * (1 / (1 - R_min⁻¹)))
      = ((2 : ℝ) ^ (k_cur - 1) * (R_min⁻¹) ^ k_next) * (1 / (1 - R_min⁻¹)) := by ring
    _ ≤ ((2 : ℝ) ^ (k_cur - 1) * sqR⁻¹ ^ (k_cur - 1)) * (1 / (1 - R_min⁻¹)) := by
        gcongr
    _ = (sqR / 2) * b ^ k_cur * (1 / (1 - R_min⁻¹)) := by rw [hpow2]
    _ = (4 / (R_min - 1)) * b ^ (k_cur - 3) := hcancel

private lemma switching_numeric_bound
    {r₀ Δ₀ s k_cur k_next : ℕ} {d_H K_sr R : ℝ}
    (hr₀ : 10 ≤ r₀) (hΔ₀ : 1 ≤ Δ₀) (hs1 : 1 ≤ s)
    (hs_lt : (s : ℝ) < Real.log (r₀ : ℝ) / Real.log 2)
    (hd0 : 0 < d_H) (hd1 : d_H ≤ 1 / 10)
    (hk4 : 4 ≤ k_cur)
    (hk_gt : 3 + 3 * Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)) < (k_cur : ℝ))
    (hk_half : k_cur - 1 ≤ 2 * k_next)
    (hR : (Real.log 2 / 8) * max 180 (max (6 * K_sr) (4 / d_H)) < R) :
    (Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) *
      ((R⁻¹) ^ k_next * (1 / (1 - R⁻¹))) ≤ d_H / (s : ℝ) := by
  set C_L := max 180 (max (6 * K_sr) (4 / d_H))
  set R_min := (Real.log 2 / 8) * C_L
  have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have h180 : (180 : ℝ) ≤ C_L := le_max_left _ _
  have h4d : 4 / d_H ≤ C_L := le_trans (le_max_right _ _) (le_max_right _ _)
  have hRmin_gt : (155 / 10 : ℝ) < R_min := by
    have : (0.693 / 8 : ℝ) * 180 < R_min := by
      dsimp only [R_min]; nlinarith only [hlog2_gt, h180]
    linarith only [this]
  have hRmin_pos : 0 < R_min := by linarith
  have hRmin_gt1 : 1 < R_min := by linarith
  have hR_gt1 : 1 < R := by linarith
  have hRinv_le : R⁻¹ ≤ R_min⁻¹ := inv_anti₀ hRmin_pos (le_of_lt hR)
  have hRmin_inv_lt1 : R_min⁻¹ < 1 := inv_lt_one_of_one_lt₀ hRmin_gt1
  have h1m_pos : 0 < 1 - R_min⁻¹ := sub_pos.2 hRmin_inv_lt1
  have h1mR_pos : 0 < 1 - R⁻¹ := sub_pos.2 (inv_lt_one_of_one_lt₀ hR_gt1)
  have hstep1 :
      (R⁻¹) ^ k_next * (1 / (1 - R⁻¹)) ≤ (R_min⁻¹) ^ k_next * (1 / (1 - R_min⁻¹)) := by
    have hpow : (R⁻¹) ^ k_next ≤ (R_min⁻¹) ^ k_next := pow_le_pow_left₀ (by positivity) hRinv_le _
    have hdiv : 1 / (1 - R⁻¹) ≤ 1 / (1 - R_min⁻¹) :=
      one_div_le_one_div_of_le h1m_pos (by linarith)
    exact mul_le_mul hpow hdiv (by positivity) (by positivity)
  have h4_le : 4 / (R_min - 1) ≤ (163 / 10 : ℝ) * d_H := by
    have hRmin_d : (0.3465 : ℝ) / d_H < R_min := by
      have h1 : (Real.log 2 / 8) * (4 / d_H) ≤ R_min := by
        dsimp only [R_min]; gcongr
      have h2 : (0.3465 : ℝ) / d_H < (Real.log 2 / 8) * (4 / d_H) := by
        have : (0.3465 : ℝ) < Real.log 2 / 2 := by linarith
        calc (0.3465 : ℝ) / d_H < (Real.log 2 / 2) / d_H := div_lt_div_of_pos_right this hd0
          _ = (Real.log 2 / 8) * (4 / d_H) := by ring
      linarith
    have h1_d : (1 : ℝ) ≤ (1 / 10 : ℝ) / d_H := by rw [le_div_iff₀ hd0]; linarith
    have hsub : (0.2465 : ℝ) / d_H < R_min - 1 := by
      have : (0.3465 : ℝ) / d_H - (1 / 10 : ℝ) / d_H = (0.2465 : ℝ) / d_H := by ring
      linarith
    rw [div_le_iff₀ (by linarith)]
    have h4eq : (163 / 10 : ℝ) * d_H * ((0.2465 : ℝ) / d_H) = 401795 / 100000 := by
      field_simp [ne_of_gt hd0]; norm_num
    have hmul_le : (163 / 10 : ℝ) * d_H * ((0.2465 : ℝ) / d_H) ≤
        (163 / 10 : ℝ) * d_H * (R_min - 1) := by gcongr
    linarith
  set b := 2 / Real.sqrt R_min
  have hb_pos : 0 < b := by positivity
  have hb_le : b ≤ Real.exp (-(2 / 3 : ℝ)) := by
    have h4exp : 4 * Real.exp (4 / 3 : ℝ) ≤ R_min := by linarith [exp_four_thirds_le]
    have hsq : Real.sqrt R_min ^ 2 = R_min := Real.sq_sqrt (le_of_lt hRmin_pos)
    have hb2 : b ^ 2 ≤ (Real.exp (-(2 / 3 : ℝ))) ^ 2 := by
      have h1 : b ^ 2 = 4 / R_min := by simp only [b, div_pow, hsq]; norm_num
      have h2 : (Real.exp (-(2 / 3 : ℝ))) ^ 2 = (Real.exp (4 / 3 : ℝ))⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; norm_num
      rw [h1, h2, div_le_iff₀ hRmin_pos, inv_mul_eq_div, le_div_iff₀ (Real.exp_pos _)]
      linarith
    have hexp_nn : 0 ≤ Real.exp (-(2 / 3 : ℝ)) := Real.exp_nonneg _
    nlinarith
  have hr₀_ge10 : (10 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
  have hΔ₀_ge1 : (1 : ℝ) ≤ (Δ₀ : ℝ) := by exact_mod_cast hΔ₀
  have hb_pow : b ^ (k_cur - 3) ≤ (((r₀ : ℝ) * (Δ₀ : ℝ)) ^ 2)⁻¹ := by
    have hrΔ_pos : 0 < (r₀ : ℝ) * (Δ₀ : ℝ) := by positivity
    have hk3_real : ((k_cur - 3 : ℕ) : ℝ) = (k_cur : ℝ) - 3 := by
      rw [Nat.cast_sub (by omega)]; norm_num
    calc b ^ (k_cur - 3)
        ≤ (Real.exp (-(2 / 3 : ℝ))) ^ (k_cur - 3) := pow_le_pow_left₀ (le_of_lt hb_pos) hb_le _
      _ = Real.exp (((k_cur - 3 : ℕ) : ℝ) * (-(2 / 3 : ℝ))) := by rw [← Real.exp_nat_mul]
      _ ≤ Real.exp (-2 * Real.log ((r₀ : ℝ) * (Δ₀ : ℝ))) := by
          apply Real.exp_le_exp.2; rw [hk3_real]; linarith
      _ = (Real.exp (Real.log ((r₀ : ℝ) * (Δ₀ : ℝ))) ^ 2)⁻¹ := by
          rw [show (-2 : ℝ) * Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)) =
              -((2 : ℕ) * Real.log ((r₀ : ℝ) * (Δ₀ : ℝ))) by norm_num,
              Real.exp_neg, Real.exp_nat_mul]
      _ = (((r₀ : ℝ) * (Δ₀ : ℝ)) ^ 2)⁻¹ := by rw [Real.exp_log hrΔ_pos]
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
  have hfinal : (163 / 10 : ℝ) * d_H / (r₀ : ℝ) ^ 2 ≤ d_H / (s : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hs_pos]
    have hlog_quad := log_le_quad_of_ten_le hr₀_ge10
    have hlog2_pos : 0 < Real.log 2 := by linarith
    have h1 : (s : ℝ) * Real.log 2 < Real.log (r₀ : ℝ) := (lt_div_iff₀ hlog2_pos).1 hs_lt
    have hs_r : (163 / 10 : ℝ) * (s : ℝ) ≤ (r₀ : ℝ) ^ 2 := by
      have h2 : (163 / 10 : ℝ) * (s : ℝ) * Real.log 2 ≤ Real.log 2 * (r₀ : ℝ) ^ 2 := by
        nlinarith only [h1, hlog_quad]
      nlinarith only [h2, hlog2_pos]
    nlinarith only [hs_r, hd0]
  have hΔ_cancel :
      (Δ₀ : ℝ) * ((163 / 10 : ℝ) * d_H * (((r₀ : ℝ) * (Δ₀ : ℝ)) ^ 2)⁻¹) ≤
        (163 / 10 : ℝ) * d_H / (r₀ : ℝ) ^ 2 := by
    have heq : (Δ₀ : ℝ) * ((163 / 10 : ℝ) * d_H * (((r₀ : ℝ) * (Δ₀ : ℝ)) ^ 2)⁻¹) =
        ((163 / 10 : ℝ) * d_H / (r₀ : ℝ) ^ 2) * (Δ₀ : ℝ)⁻¹ := by
      field_simp [show (Δ₀ : ℝ) ≠ 0 by linarith, show (r₀ : ℝ) ≠ 0 by linarith]
    rw [heq]
    have hinv_le : (Δ₀ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hΔ₀_ge1
    have hnn : 0 ≤ (163 / 10 : ℝ) * d_H / (r₀ : ℝ) ^ 2 := by positivity
    nlinarith only [hinv_le, hnn]
  have halg := switching_alg_reduction hk4 hk_half hRmin_gt1
  calc (Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) * ((R⁻¹) ^ k_next * (1 / (1 - R⁻¹)))
      ≤ (Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) * ((R_min⁻¹) ^ k_next * (1 / (1 - R_min⁻¹))) := by
        gcongr
    _ = (Δ₀ : ℝ) * ((2 : ℝ) ^ (k_cur - 1) * ((R_min⁻¹) ^ k_next * (1 / (1 - R_min⁻¹)))) := by ring
    _ ≤ (Δ₀ : ℝ) * ((4 / (R_min - 1)) * b ^ (k_cur - 3)) := by gcongr
    _ ≤ (Δ₀ : ℝ) * ((163 / 10 : ℝ) * d_H * (((r₀ : ℝ) * (Δ₀ : ℝ)) ^ 2)⁻¹) := by gcongr
    _ ≤ (163 / 10 : ℝ) * d_H / (r₀ : ℝ) ^ 2 := hΔ_cancel
    _ ≤ d_H / (s : ℝ) := hfinal

/-! ## Small-Edge & Combinatorial Step Lemmas -/

private lemma smallEdge_cover_le_expectedBlocked
    {V' : Finset α} {ℋ 𝒢 : Finset (Finset α)} {k : ℕ} {q K_sr ρ : ℝ}
    (hℋ : IsAntichainOn V' ℋ) (h𝒢sub : 𝒢 ⊆ ℋ)
    (hbound : ∀ E ∈ 𝒢, E.card ≤ k)
    (hq : 0 < q) (hK : 2 ≤ K_sr)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hgap : K_sr * (k : ℝ) * q ≤ ρ) :
    minCoverWeight V' 𝒢 q ≤ smallEdgeMult K_sr * q * expectedBlocked V' ℋ ρ := by
  have hMpos : 0 < smallEdgeMult K_sr := lt_trans zero_lt_one (smallEdgeMult_gt_one hK)
  by_cases hk0 : k = 0
  · subst hk0
    have h𝒢empty : 𝒢 = ∅ := by
      ext E
      simp only [Finset.notMem_empty, iff_false]
      intro hE
      have hne := (hℋ.1 E (h𝒢sub hE)).1
      have hc := hbound E hE
      exact absurd (Finset.card_pos.2 hne) (by omega)
    rw [h𝒢empty, minCoverWeight_empty V' (le_of_lt hq)]
    exact mul_nonneg (mul_nonneg (le_of_lt hMpos) (le_of_lt hq))
      (expectedBlocked_nonneg hℋ.1 hρ0 hρ1)
  · have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.2 hk0
    have h𝒢 : IsHypergraphOn V' 𝒢 := isHypergraphOn_subset h𝒢sub hℋ.1
    have hsm := smallEdge_mult_bound h𝒢 hk1 hbound hq hK hρ0 hρ1 hgap
    have hmono : negLogIndep V' 𝒢 ρ ≤ negLogIndep V' ℋ ρ :=
      negLogIndep_mono_hypergraph hℋ.1 h𝒢sub hρ0 hρ1
    have hblk := negLogIndep_le_neg_log_one_sub_mul_expectedBlocked hℋ.1 hρ0 hρ1
    have hlog_pos : 0 < -Real.log (1 - ρ) := by
      have : Real.log (1 - ρ) < 0 := Real.log_neg (by linarith) (by linarith)
      linarith
    have hdiv : negLogIndep V' 𝒢 ρ / (-Real.log (1 - ρ)) ≤ expectedBlocked V' ℋ ρ := by
      rw [div_le_iff₀ hlog_pos]
      linarith
    calc minCoverWeight V' 𝒢 q
        ≤ smallEdgeMult K_sr * q * (negLogIndep V' 𝒢 ρ / (-Real.log (1 - ρ))) := hsm
      _ ≤ smallEdgeMult K_sr * q * expectedBlocked V' ℋ ρ := by gcongr

private lemma binomLe_le_two_pow {n j : ℕ} (hj : j ≤ n) :
    (binomLe n j : ℝ) ≤ (2 : ℝ) ^ n := by
  have hnat : binomLe n j ≤ 2 ^ n := by
    unfold binomLe
    calc ∑ b ∈ Finset.range (j + 1), n.choose b
        ≤ ∑ b ∈ Finset.range (n + 1), n.choose b :=
          Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
      _ = 2 ^ n := Nat.sum_range_choose n
  exact_mod_cast hnat

private lemma fTop_subset_cCliff_half
    {V' : Finset α} {ℋ 𝒢 : Finset (Finset α)} {k_next Δ₀ : ℕ} {ρ γ : ℝ} {A : Finset α}
    (hℋ : IsAntichainOn V' ℋ) (hA : A ∈ indepSets V' ℋ)
    (hΔ₀ : 1 ≤ Δ₀) (hdeg : maxDeg ℋ ≤ Δ₀)
    (hk1 : 1 ≤ k_next)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hρ'_lt : thinNextDensity ρ γ < 1 / (2 * (Δ₀ : ℝ))) :
    fTop V' ℋ 𝒢 k_next A ⊆ cCliff V' ℋ 𝒢 k_next ρ γ (1 / 2) A := by
  intro F hF
  classical
  have hF_kA : F ∈ kAStar V' ℋ 𝒢 A := (Finset.mem_filter.1 hF).1
  have hF_card : k_next < F.card := (Finset.mem_filter.1 hF).2
  have hF_rem : F ∈ thinRemHyp ℋ A := (Finset.mem_filter.1 hF_kA).1
  have hℋ_A : IsAntichainOn (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) :=
    thinRemHyp_isAntichainOn hℋ hA
  have hF_sub : F ⊆ thinRemVerts V' ℋ A := (hℋ_A.1 F hF_rem).2
  have hρ'_pos : 0 < thinNextDensity ρ γ := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  simp only [cCliff, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨hF_sub, hF_card, ⟨F, hF, subset_rfl⟩, ?_, ?_⟩
  · have hmarg0 : hcMarg (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) F = 0 := by
      unfold hcMarg
      apply Finset.sum_eq_zero
      intro Y hY
      rcases Finset.mem_filter.1 hY with ⟨hYind, hFY⟩
      exfalso
      exact (mem_indepSets.1 hYind).2 F hF_rem hFY
    rw [hmarg0]
    positivity
  · have hFne : F.Nonempty := Finset.card_pos.1 (by omega)
    rcases hFne with ⟨v, hv⟩
    refine ⟨v, hv, ?_⟩
    set J := F.erase v
    have hJcard : J.card = F.card - 1 := Finset.card_erase_of_mem hv
    have hJne : J.Nonempty := Finset.card_pos.1 (by omega)
    have hJind : J ∈ indepSets (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) := by
      rw [mem_indepSets]
      refine ⟨(Finset.erase_subset v F).trans hF_sub, fun E hE hEJ => ?_⟩
      have hEF : E ⊆ F := hEJ.trans (Finset.erase_subset v F)
      have heq : E = F := hℋ_A.2 E hE F hF_rem hEF
      rw [heq] at hEJ
      exact (Finset.notMem_erase v F) (hEJ hv)
    have hdeg_A : maxDeg (thinRemHyp ℋ A) ≤ Δ₀ :=
      le_trans (thinRemHyp_maxDeg_le ℋ A) hdeg
    have hlt := hcMarg_harris_half_lower_bound hℋ_A.1 hΔ₀ hdeg_A hρ'_pos hρ'_lt hJind hJne
    rw [hJcard] at hlt
    exact le_of_lt hlt

private lemma coverWeight_fTop_eq_sum
    {V' : Finset α} {ℋ 𝒢 : Finset (Finset α)} {k_cur k_next : ℕ} {q : ℝ} {A : Finset α}
    (hrank : ∀ E ∈ 𝒢, E.card ≤ k_cur) :
    coverWeight q (fTop V' ℋ 𝒢 k_next A) =
      ∑ j ∈ Finset.range (k_cur - k_next),
        coverWeight q ((fTop V' ℋ 𝒢 k_next A).filter fun F => F.card = k_cur - j) := by
  set S := fTop V' ℋ 𝒢 k_next A
  have hmem_range : ∀ F ∈ S, k_cur - F.card ∈ Finset.range (k_cur - k_next) := by
    intro F hF
    have hFkA : F ∈ kAStar V' ℋ 𝒢 A := (Finset.mem_filter.1 hF).1
    have hFgt : k_next < F.card := (Finset.mem_filter.1 hF).2
    rcases (Finset.mem_filter.1 hFkA).2 with ⟨G, hG, hFG⟩
    have hGimg : G ∈ 𝒢.image (· \ A) := (Finset.mem_filter.1 (minFamily_subset _ hG)).1
    rcases Finset.mem_image.1 hGimg with ⟨E, hE, rfl⟩
    have hFcard : F.card ≤ k_cur :=
      le_trans (Finset.card_le_card hFG)
        (le_trans (Finset.card_le_card Finset.sdiff_subset) (hrank E hE))
    rw [Finset.mem_range]
    omega
  have hcard_eq : ∀ F ∈ S, F.card = k_cur - (k_cur - F.card) := by
    intro F hF
    have hFkA : F ∈ kAStar V' ℋ 𝒢 A := (Finset.mem_filter.1 hF).1
    rcases (Finset.mem_filter.1 hFkA).2 with ⟨G, hG, hFG⟩
    have hGimg : G ∈ 𝒢.image (· \ A) := (Finset.mem_filter.1 (minFamily_subset _ hG)).1
    rcases Finset.mem_image.1 hGimg with ⟨E, hE, rfl⟩
    have hFcard : F.card ≤ k_cur :=
      le_trans (Finset.card_le_card hFG)
        (le_trans (Finset.card_le_card Finset.sdiff_subset) (hrank E hE))
    omega
  unfold coverWeight
  rw [← Finset.sum_fiberwise_of_maps_to hmem_range]
  refine Finset.sum_congr rfl fun j hj => ?_
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext F
  simp only [Finset.mem_filter, and_congr_right_iff]
  intro hF
  have hj_lt : j < k_cur - k_next := Finset.mem_range.1 hj
  have hFgt : k_next < F.card := (Finset.mem_filter.1 hF).2
  have hFcard : F.card = k_cur - (k_cur - F.card) := hcard_eq F hF
  omega

private lemma minCoverWeight_le_blocked_add_fTop_add_rem
    {V' : Finset α} {ℋ 𝒢 : Finset (Finset α)} {k_next : ℕ} {q : ℝ} {A : Finset α}
    (hℋ : IsAntichainOn V' ℋ) (h𝒢sub : 𝒢 ⊆ ℋ) (hA : A ∈ indepSets V' ℋ) (hq : 0 ≤ q) :
    minCoverWeight V' 𝒢 q ≤
      q * ((blockedSet V' ℋ A).card : ℝ) +
        coverWeight q (fTop V' ℋ 𝒢 k_next A) +
        minCoverWeight (thinRemVerts V' ℋ A)
          ((kAStar V' ℋ 𝒢 A).filter fun F => F.card ≤ k_next) q := by
  set V_A := thinRemVerts V' ℋ A
  set ℋ_A := thinRemHyp ℋ A
  set 𝒢_A := (kAStar V' ℋ 𝒢 A).filter fun F => F.card ≤ k_next
  have hℋ_A : IsAntichainOn V_A ℋ_A := thinRemHyp_isAntichainOn hℋ hA
  have h𝒢_A_sub : 𝒢_A ⊆ ℋ_A := by
    intro F hF
    exact (Finset.mem_filter.1 (Finset.mem_filter.1 hF).1).1
  have h𝒢_A_hyp : IsHypergraphOn V_A 𝒢_A := isHypergraphOn_subset h𝒢_A_sub hℋ_A.1
  rcases exists_minCoverWeight q h𝒢_A_hyp with ⟨𝒞_A, _, h𝒞_A_cov, h𝒞_A_wt⟩
  set 𝒞_blk := (blockedSet V' ℋ A).image (fun v => ({v} : Finset α))
  set 𝒞_top := fTop V' ℋ 𝒢 k_next A
  set 𝒞 := 𝒞_blk ∪ 𝒞_top ∪ 𝒞_A
  have hcov : IsCover 𝒞 𝒢 := by
    intro E hE
    by_cases hdisj : Disjoint (E \ A) (blockedSet V' ℋ A)
    · have hEA_mem : E \ A ∈ (𝒢.image (· \ A)).filter fun G => Disjoint G (blockedSet V' ℋ A) :=
        Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hE, hdisj⟩
      rcases exists_mem_minFamily_subset hEA_mem with ⟨G, hG, hGEA⟩
      have hGfilt := minFamily_subset _ hG
      rcases Finset.mem_filter.1 hGfilt with ⟨hGimg, hGdisj⟩
      rcases Finset.mem_image.1 hGimg with ⟨E', hE', hGE'⟩
      have hG_in_ℋimg : G ∈ ℋ.image (· \ A) := by
        rw [← hGE']
        exact Finset.mem_image_of_mem _ (h𝒢sub hE')
      rcases exists_mem_minFamily_subset hG_in_ℋimg with ⟨F, hFmin, hFG⟩
      have hFimg := minFamily_subset _ hFmin
      rcases Finset.mem_image.1 hFimg with ⟨E'', hE'', hFE''⟩
      have hFne : F.Nonempty := by
        rw [← hFE'', Finset.sdiff_nonempty]
        exact (mem_indepSets.1 hA).2 E'' hE''
      have hFcard2 : 2 ≤ F.card := by
        by_contra hlt
        have hcard1 : F.card = 1 := by
          have := Finset.card_pos.2 hFne; omega
        rcases Finset.card_eq_one.1 hcard1 with ⟨v, hv⟩
        have hvG : v ∈ G := hFG (by rw [hv]; exact Finset.mem_singleton_self v)
        have hv_not_blk : v ∉ blockedSet V' ℋ A := Finset.disjoint_left.1 hGdisj hvG
        have hv_in_sdiff : v ∈ E'' \ A := by
          rw [hFE'', hv]; exact Finset.mem_singleton_self v
        have hvV : v ∈ V' := (hℋ.1 E'' hE'').2 (Finset.mem_sdiff.1 hv_in_sdiff).1
        have hvnotA : v ∉ A := (Finset.mem_sdiff.1 hv_in_sdiff).2
        have hE''_sub : E'' ⊆ insert v A := by
          intro x hx
          by_cases hxA : x ∈ A
          · exact Finset.mem_insert_of_mem hxA
          · have : x ∈ F := by rw [← hFE'']; exact Finset.mem_sdiff.2 ⟨hx, hxA⟩
            rw [hv, Finset.mem_singleton] at this
            rw [this]; exact Finset.mem_insert_self v A
        have hv_blk : v ∈ blockedSet V' ℋ A := by
          rw [blockedSet, Finset.mem_filter]
          refine ⟨Finset.mem_sdiff.2 ⟨hvV, hvnotA⟩, fun hind => ?_⟩
          exact (mem_indepSets.1 hind).2 E'' hE'' hE''_sub
        exact hv_not_blk hv_blk
      have hF_rem : F ∈ ℋ_A := Finset.mem_filter.2 ⟨hFmin, hFcard2⟩
      have hF_kA : F ∈ kAStar V' ℋ 𝒢 A := Finset.mem_filter.2 ⟨hF_rem, G, hG, hFG⟩
      have hFE : F ⊆ E := (hFG.trans hGEA).trans Finset.sdiff_subset
      by_cases hgt : k_next < F.card
      · exact ⟨F, Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_filter.2 ⟨hF_kA, hgt⟩)), hFne, hFE⟩
      · have hF_GA : F ∈ 𝒢_A := Finset.mem_filter.2 ⟨hF_kA, by omega⟩
        rcases h𝒞_A_cov F hF_GA with ⟨C, hC, hCne, hCF⟩
        exact ⟨C, Finset.mem_union_right _ hC, hCne, hCF.trans hFE⟩
    · rw [Finset.not_disjoint_iff] at hdisj
      rcases hdisj with ⟨v, hvEA, hvblk⟩
      refine ⟨{v}, Finset.mem_union_left _ (Finset.mem_union_left _
        (Finset.mem_image_of_mem _ hvblk)), Finset.singleton_nonempty v, ?_⟩
      exact Finset.singleton_subset_iff.2 (Finset.mem_sdiff.1 hvEA).1
  have hwt_blk : coverWeight q 𝒞_blk = q * ((blockedSet V' ℋ A).card : ℝ) := by
    unfold coverWeight
    rw [Finset.sum_image (fun x _ y _ hxy => Finset.singleton_injective hxy)]
    simp [mul_comm]
  calc minCoverWeight V' 𝒢 q
      ≤ coverWeight q 𝒞 := minCoverWeight_le_coverWeight (isHypergraphOn_subset h𝒢sub hℋ.1) hq hcov
    _ ≤ coverWeight q (𝒞_blk ∪ 𝒞_top) + coverWeight q 𝒞_A := coverWeight_union_le hq _ _
    _ ≤ (coverWeight q 𝒞_blk + coverWeight q 𝒞_top) + coverWeight q 𝒞_A := by
        linarith [coverWeight_union_le hq 𝒞_blk 𝒞_top]
    _ = q * ((blockedSet V' ℋ A).card : ℝ) + coverWeight q 𝒞_top +
          minCoverWeight V_A 𝒢_A q := by
        rw [hwt_blk, h𝒞_A_wt]

private lemma expected_fTop_coverWeight_le
    {V' : Finset α} {ℋ 𝒢 : Finset (Finset α)} {k_cur k_next Δ₀ : ℕ} {ρ γ q : ℝ}
    (hℋ : IsAntichainOn V' ℋ) (h𝒢sub : 𝒢 ⊆ ℋ)
    (hdeg : maxDeg ℋ ≤ Δ₀)
    (hrank : ∀ E ∈ 𝒢, E.card ≤ k_cur)
    (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur)
    (hΔ₀ : 1 ≤ Δ₀)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hq : 0 < q)
    (hρ'_lt : thinNextDensity ρ γ < 1 / (2 * (Δ₀ : ℝ)))
    (hR_gt1 : 1 < ((1 / 2 : ℝ) * γ * (ρ / q)) / (1 - γ * ρ)) :
    ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A * coverWeight q (fTop V' ℋ 𝒢 k_next A) ≤
      (Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) *
        (((((1 / 2 : ℝ) * γ * (ρ / q)) / (1 - γ * ρ))⁻¹) ^ k_next *
          (1 / (1 - (((1 / 2 : ℝ) * γ * (ρ / q)) / (1 - γ * ρ))⁻¹))) *
        q * expectedBlocked V' ℋ ρ := by
  set R := ((1 / 2 : ℝ) * γ * (ρ / q)) / (1 - γ * ρ)
  have hR_pos : 0 < R := lt_trans zero_lt_one hR_gt1
  have hRinv_eq : (1 - γ * ρ) / ((1 / 2 : ℝ) * γ * (ρ / q)) = R⁻¹ := by
    simp [R, inv_div]
  have hdeg_𝒢 : (maxDeg 𝒢 : ℝ) ≤ (Δ₀ : ℝ) := by
    exact_mod_cast le_trans (maxDeg_mono h𝒢sub) hdeg
  have hsum_eq :
      ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A * coverWeight q (fTop V' ℋ 𝒢 k_next A) =
      ∑ j ∈ Finset.range (k_cur - k_next),
        ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
          coverWeight q ((fTop V' ℋ 𝒢 k_next A ∩ cCliff V' ℋ 𝒢 k_next ρ γ (1 / 2) A).filter
            fun I => I.card = k_cur - j) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A hA => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [coverWeight_fTop_eq_sum hrank]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hsub := fTop_subset_cCliff_half (𝒢 := 𝒢) hℋ hA hΔ₀ hdeg hk1 hρ0 hρ1 hγ0 hγ1 hρ'_lt
    rw [Finset.inter_eq_left.2 hsub]
  rw [hsum_eq]
  have hper_j :
      ∀ j ∈ Finset.range (k_cur - k_next),
        ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
          coverWeight q ((fTop V' ℋ 𝒢 k_next A ∩ cCliff V' ℋ 𝒢 k_next ρ γ (1 / 2) A).filter
            fun I => I.card = k_cur - j) ≤
        ((Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) * q * expectedBlocked V' ℋ ρ) *
          (R⁻¹) ^ (k_cur - j - 1) := by
    intro j hj
    have hj_lt : j < k_cur - k_next := Finset.mem_range.1 hj
    have hj_le : j ≤ k_cur - k_next - 1 := by omega
    have hsw := fullEdge_cliff_switching_bound hℋ h𝒢sub hrank hk1 hklt hj_le
      hρ0 hρ1 hγ0 hγ1 (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) hq
    rw [hRinv_eq] at hsw
    have hmin_le :
        min (binomLe V'.card j : ℝ) ((maxDeg 𝒢 : ℝ) * (binomLe (k_cur - 1) j : ℝ)) ≤
          (Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) := by
      calc min (binomLe V'.card j : ℝ) ((maxDeg 𝒢 : ℝ) * (binomLe (k_cur - 1) j : ℝ))
          ≤ (maxDeg 𝒢 : ℝ) * (binomLe (k_cur - 1) j : ℝ) := min_le_right _ _
        _ ≤ (Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) := by
            gcongr
            exact binomLe_le_two_pow (by omega)
    have hfac_nonneg : 0 ≤ (R⁻¹) ^ (k_cur - j - 1) * q * expectedBlocked V' ℋ ρ :=
      mul_nonneg (mul_nonneg (by positivity) (le_of_lt hq))
        (expectedBlocked_nonneg hℋ.1 hρ0 hρ1)
    calc _ ≤ min (binomLe V'.card j : ℝ) ((maxDeg 𝒢 : ℝ) * (binomLe (k_cur - 1) j : ℝ)) *
              (R⁻¹) ^ (k_cur - j - 1) * q * expectedBlocked V' ℋ ρ := hsw
      _ = min (binomLe V'.card j : ℝ) ((maxDeg 𝒢 : ℝ) * (binomLe (k_cur - 1) j : ℝ)) *
            ((R⁻¹) ^ (k_cur - j - 1) * q * expectedBlocked V' ℋ ρ) := by ring
      _ ≤ ((Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1)) *
            ((R⁻¹) ^ (k_cur - j - 1) * q * expectedBlocked V' ℋ ρ) := by
          gcongr
      _ = ((Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) * q * expectedBlocked V' ℋ ρ) *
            (R⁻¹) ^ (k_cur - j - 1) := by ring
  have hgeom :
      ∑ j ∈ Finset.range (k_cur - k_next), (R⁻¹) ^ (k_cur - j - 1) ≤
        (R⁻¹) ^ k_next * (1 / (1 - R⁻¹)) := by
    have hrev :
        ∑ j ∈ Finset.range (k_cur - k_next), (R⁻¹) ^ (k_cur - j - 1) =
          ∑ i ∈ Finset.range (k_cur - k_next), (R⁻¹) ^ (k_next + i) := by
      rw [← Finset.sum_range_reflect (fun i => (R⁻¹) ^ (k_next + i)) (k_cur - k_next)]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < k_cur - k_next := Finset.mem_range.1 hj
      congr 1
      omega
    rw [hrev]
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    gcongr
    exact geom_sum_le_inv_one_sub (by positivity) (inv_lt_one_of_one_lt₀ hR_gt1) _
  calc _ ≤ ∑ j ∈ Finset.range (k_cur - k_next),
            ((Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) * q * expectedBlocked V' ℋ ρ) *
              (R⁻¹) ^ (k_cur - j - 1) := Finset.sum_le_sum hper_j
    _ = ((Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) * q * expectedBlocked V' ℋ ρ) *
          ∑ j ∈ Finset.range (k_cur - k_next), (R⁻¹) ^ (k_cur - j - 1) := by
        rw [← Finset.mul_sum]
    _ ≤ ((Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) * q * expectedBlocked V' ℋ ρ) *
          ((R⁻¹) ^ k_next * (1 / (1 - R⁻¹))) := by
        have hnonneg : 0 ≤ (Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) * q * expectedBlocked V' ℋ ρ :=
          mul_nonneg (by positivity) (expectedBlocked_nonneg hℋ.1 hρ0 hρ1)
        gcongr
    _ = (Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) *
          ((R⁻¹) ^ k_next * (1 / (1 - R⁻¹))) * q * expectedBlocked V' ℋ ρ := by ring

/-! ## Halving Rank & Density Schedules -/

private def kSeq (r₀ t : ℕ) : ℕ := r₀ / 2 ^ t

private lemma kSeq_succ (r₀ t : ℕ) : kSeq r₀ (t + 1) = kSeq r₀ t / 2 := by
  unfold kSeq
  rw [pow_succ, Nat.div_div_eq_div_mul]

private noncomputable def rhoSeq (ρ₀ γ : ℝ) : ℕ → ℝ
  | 0 => ρ₀
  | t + 1 => thinNextDensity (rhoSeq ρ₀ γ t) γ

private lemma rhoSeq_bounds {ρ₀ γ : ℝ} (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    ∀ t : ℕ, 0 < rhoSeq ρ₀ γ t ∧ rhoSeq ρ₀ γ t ≤ ρ₀ ∧
      (1 - (t : ℝ) * γ) * ρ₀ ≤ rhoSeq ρ₀ γ t := by
  intro t
  induction t with
  | zero =>
    simp [rhoSeq, hρ0]
  | succ t ih =>
    rcases ih with ⟨ht0, ht_le, ht_ge⟩
    have ht1 : rhoSeq ρ₀ γ t < 1 := lt_of_le_of_lt ht_le hρ1
    refine ⟨thinNextDensity_pos ht0 ht1 hγ0 hγ1, ?_, ?_⟩
    · have hle : thinNextDensity (rhoSeq ρ₀ γ t) γ ≤ rhoSeq ρ₀ γ t := by
        unfold thinNextDensity
        rw [div_le_iff₀ (by nlinarith)]
        have hsq : γ * rhoSeq ρ₀ γ t ^ 2 ≤ γ * rhoSeq ρ₀ γ t := by
          have : rhoSeq ρ₀ γ t ^ 2 ≤ rhoSeq ρ₀ γ t := by nlinarith
          nlinarith
        nlinarith
      exact le_trans hle ht_le
    · have hge := thinNextDensity_ge_mul ht0 ht1 hγ0 hγ1
      have h1 : (1 - ((t + 1 : ℕ) : ℝ) * γ) * ρ₀ ≤ (1 - γ) * ((1 - (t : ℝ) * γ) * ρ₀) := by
        push_cast
        have hsq : 0 ≤ (t : ℝ) * γ ^ 2 * ρ₀ := by positivity
        nlinarith
      have h2 : (1 - γ) * ((1 - (t : ℝ) * γ) * ρ₀) ≤ (1 - γ) * rhoSeq ρ₀ γ t := by
        have : 0 < 1 - γ := sub_pos.2 hγ1
        gcongr
      exact le_trans h1 (le_trans h2 hge)

/-- Single backward-induction step from rank `k_next` at `ρ' = thinNextDensity ρ γ`
to rank `k_cur` at `ρ`. -/
private lemma harris_thinning_step
    {V' : Finset α} {ℋ 𝒢 : Finset (Finset α)} {k_next : ℕ}
    {ρ γ q M α_next δ : ℝ}
    (hℋ : IsAntichainOn V' ℋ) (h𝒢sub : 𝒢 ⊆ ℋ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1) (hq : 0 < q)
    (hM1 : 1 < M) (hα1 : 1 ≤ α_next) (hδ0 : 0 ≤ δ)
    (hsw : ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
        coverWeight q (fTop V' ℋ 𝒢 k_next A) ≤ δ * q * expectedBlocked V' ℋ ρ)
    (hih : ∀ A ∈ indepSets V' ℋ,
      minCoverWeight (thinRemVerts V' ℋ A)
        ((kAStar V' ℋ 𝒢 A).filter fun F => F.card ≤ k_next) q ≤
      M * α_next * q *
        expectedBlocked (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) :
    minCoverWeight V' 𝒢 q ≤ M * (α_next + δ) * q * expectedBlocked V' ℋ ρ := by
  have hMα_ge1 : 1 ≤ M * α_next := by nlinarith
  have hper_A : ∀ A ∈ indepSets V' ℋ,
      thinLaw V' ℋ ρ γ A * minCoverWeight V' 𝒢 q ≤
        thinLaw V' ℋ ρ γ A *
          (M * α_next * q *
            (((blockedSet V' ℋ A).card : ℝ) +
              expectedBlocked (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) +
            coverWeight q (fTop V' ℋ 𝒢 k_next A)) := by
    intro A hA
    have hlaw_nn : 0 ≤ thinLaw V' ℋ ρ γ A :=
      thinLaw_nonneg hℋ.1 hρ0 hρ1 hγ0 hγ1 A
    have hdecomp := minCoverWeight_le_blocked_add_fTop_add_rem (k_next := k_next)
      hℋ h𝒢sub hA (le_of_lt hq)
    have hihA := hih A hA
    have hblk_le : q * ((blockedSet V' ℋ A).card : ℝ) ≤
        M * α_next * q * ((blockedSet V' ℋ A).card : ℝ) := by
      have hnn : 0 ≤ q * ((blockedSet V' ℋ A).card : ℝ) := by positivity
      nlinarith
    have hinner : minCoverWeight V' 𝒢 q ≤
        M * α_next * q *
          (((blockedSet V' ℋ A).card : ℝ) +
            expectedBlocked (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) +
          coverWeight q (fTop V' ℋ 𝒢 k_next A) := by
      linarith
    exact mul_le_mul_of_nonneg_left hinner hlaw_nn
  have hsum_law := sum_thinLaw hℋ.1 hρ0 hρ1 hγ0 hγ1
  have hexp_blk := expectedBlocked_thin_decomp hℋ hρ0 hρ1 hγ0 hγ1
  have hstep_sum :
      minCoverWeight V' 𝒢 q ≤
        M * α_next * q * expectedBlocked V' ℋ ρ + δ * q * expectedBlocked V' ℋ ρ := by
    calc minCoverWeight V' 𝒢 q
        = (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A) * minCoverWeight V' 𝒢 q := by
            rw [hsum_law, one_mul]
      _ = ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A * minCoverWeight V' 𝒢 q :=
            Finset.sum_mul _ _ _
      _ ≤ ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
            (M * α_next * q *
              (((blockedSet V' ℋ A).card : ℝ) +
                expectedBlocked (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ)) +
              coverWeight q (fTop V' ℋ 𝒢 k_next A)) := Finset.sum_le_sum hper_A
      _ = (M * α_next * q) *
            (∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
              (((blockedSet V' ℋ A).card : ℝ) +
                expectedBlocked (thinRemVerts V' ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ))) +
            ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
              coverWeight q (fTop V' ℋ 𝒢 k_next A) := by
            rw [Finset.mul_sum]
            conv_lhs => arg 2; ext A; rw [mul_add]
            rw [Finset.sum_add_distrib]
            congr 1
            refine Finset.sum_congr rfl fun A _ => by ring
      _ = M * α_next * q * expectedBlocked V' ℋ ρ +
            ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ ρ γ A *
              coverWeight q (fTop V' ℋ 𝒢 k_next A) := by
            rw [← hexp_blk]
      _ ≤ M * α_next * q * expectedBlocked V' ℋ ρ + δ * q * expectedBlocked V' ℋ ρ := by
            linarith
  have hblk_nn : 0 ≤ expectedBlocked V' ℋ ρ := expectedBlocked_nonneg hℋ.1 hρ0 hρ1
  have hM_sw : δ * q * expectedBlocked V' ℋ ρ ≤ M * δ * q * expectedBlocked V' ℋ ρ := by
    have hnn : 0 ≤ δ * q * expectedBlocked V' ℋ ρ := by positivity
    nlinarith
  have hcomb :
      M * α_next * q * expectedBlocked V' ℋ ρ + M * δ * q * expectedBlocked V' ℋ ρ =
        M * (α_next + δ) * q * expectedBlocked V' ℋ ρ := by ring
  linarith

/-! ## Main Theorem (Proposition 4.1) -/

/-- Proposition 4.1 (10-Line Filtration-Free Harris-Thinning Single-Log Bound). -/
theorem harris_thinning_bound
    {V : Finset α} {ℱ : Finset (Finset α)} {r₀ Δ₀ : ℕ} {ρ₀ q d_H K_sr : ℝ}
    (hℱ : IsAntichainOn V ℱ)
    (hr₀ : 1 ≤ r₀) (hbound : ∀ E ∈ ℱ, E.card ≤ r₀)
    (hΔ₀ : 1 ≤ Δ₀) (hdeg : maxDeg ℱ ≤ Δ₀)
    (hρ0 : 0 < ρ₀) (hρ_lt : ρ₀ < 1 / (2 * (Δ₀ : ℝ)))
    (hq : 0 < q) (hd0 : 0 < d_H) (hd1 : d_H ≤ 1 / 10)
    (hK : 30 ≤ K_sr)
    (hL : max 180 (max (6 * K_sr) (4 / d_H)) *
        Real.log (Real.exp 1 * (r₀ : ℝ) * (Δ₀ : ℝ)) ≤ ρ₀ / q) :
    minCoverWeight V ℱ q ≤
      smallEdgeMult K_sr * (1 + d_H) * q * expectedBlocked V ℱ ρ₀ := by
  have hK2 : 2 ≤ K_sr := by linarith
  have hM_gt1 : 1 < smallEdgeMult K_sr := smallEdgeMult_gt_one hK2
  have hM_pos : 0 < smallEdgeMult K_sr := lt_trans zero_lt_one hM_gt1
  have hΔ_ge1 : (1 : ℝ) ≤ (Δ₀ : ℝ) := by exact_mod_cast hΔ₀
  have hr_ge1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
  have hρ1 : ρ₀ < 1 := by
    have : 1 / (2 * (Δ₀ : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  have hlog_eq : Real.log (Real.exp 1 * (r₀ : ℝ) * (Δ₀ : ℝ)) =
      1 + Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)) := by
    rw [mul_assoc, Real.log_mul (ne_of_gt (Real.exp_pos 1)) (by positivity), Real.log_exp]
  have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 * (r₀ : ℝ) * (Δ₀ : ℝ)) := by
    rw [hlog_eq]
    have : 0 ≤ Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)) := Real.log_nonneg (by nlinarith)
    linarith
  set C_L := max 180 (max (6 * K_sr) (4 / d_H))
  set L := ρ₀ / q
  set K_floor := L / (2 * K_sr)
  have h6K : 6 * K_sr ≤ C_L := le_trans (le_max_left _ _) (le_max_right _ _)
  have hKfloor_ge : 3 * Real.log (Real.exp 1 * (r₀ : ℝ) * (Δ₀ : ℝ)) ≤ K_floor := by
    have h1 : 6 * K_sr * Real.log (Real.exp 1 * (r₀ : ℝ) * (Δ₀ : ℝ)) ≤ L :=
      le_trans (mul_le_mul_of_nonneg_right h6K (by linarith)) hL
    rw [show K_floor = L / (2 * K_sr) from rfl, le_div_iff₀ (by linarith)]
    linarith
  have hKfloor_ge3 : 3 ≤ K_floor := by linarith
  by_cases hbase : (r₀ : ℝ) ≤ K_floor
  · have hgap : K_sr * (r₀ : ℝ) * q ≤ ρ₀ := by
      have h1 : K_sr * (r₀ : ℝ) ≤ K_sr * K_floor := by gcongr
      have h2 : K_sr * K_floor = L / 2 := by
        dsimp [K_floor]; field_simp [show K_sr ≠ 0 by linarith]
      have h3 : (L / 2) * q = ρ₀ / 2 := by
        dsimp [L]; field_simp [ne_of_gt hq]
      nlinarith
    have hsm := smallEdge_cover_le_expectedBlocked hℱ subset_rfl hbound hq hK2 hρ0 hρ1 hgap
    have hblk_nn : 0 ≤ expectedBlocked V ℱ ρ₀ := expectedBlocked_nonneg hℱ.1 hρ0 hρ1
    calc minCoverWeight V ℱ q
        ≤ smallEdgeMult K_sr * q * expectedBlocked V ℱ ρ₀ := hsm
      _ ≤ smallEdgeMult K_sr * (1 + d_H) * q * expectedBlocked V ℱ ρ₀ := by
          have : smallEdgeMult K_sr * (1 + d_H) * q * expectedBlocked V ℱ ρ₀ -
              smallEdgeMult K_sr * q * expectedBlocked V ℱ ρ₀ =
              smallEdgeMult K_sr * d_H * q * expectedBlocked V ℱ ρ₀ := by ring
          have hnn : 0 ≤ smallEdgeMult K_sr * d_H * q * expectedBlocked V ℱ ρ₀ := by positivity
          linarith
  · push Not at hbase
    have hr₀_ge10 : 10 ≤ r₀ := by
      apply ten_le_of_three_log_lt hr₀
      have hlog_r : 1 + Real.log (r₀ : ℝ) ≤ Real.log (Real.exp 1 * (r₀ : ℝ) * (Δ₀ : ℝ)) := by
        rw [hlog_eq, Real.log_mul (by positivity) (by positivity)]
        have : 0 ≤ Real.log (Δ₀ : ℝ) := Real.log_nonneg hΔ_ge1
        linarith
      linarith
    have h_ex : ∃ t : ℕ, 1 ≤ t ∧ (kSeq r₀ t : ℝ) ≤ K_floor := by
      refine ⟨r₀, hr₀, ?_⟩
      have h0 : kSeq r₀ r₀ = 0 := Nat.div_eq_of_lt Nat.lt_two_pow_self
      rw [h0]; push_cast; linarith
    classical
    let s : ℕ := Nat.find h_ex
    have hs_spec : 1 ≤ s ∧ (kSeq r₀ s : ℝ) ≤ K_floor := Nat.find_spec h_ex
    have hs1 : 1 ≤ s := hs_spec.1
    have hks_le : (kSeq r₀ s : ℝ) ≤ K_floor := hs_spec.2
    have hkt_gt : ∀ t < s, K_floor < (kSeq r₀ t : ℝ) := by
      intro t ht
      by_cases ht0 : t = 0
      · subst ht0; simpa [kSeq] using hbase
      · have hnot := Nat.find_min h_ex ht
        push Not at hnot
        exact hnot (Nat.one_le_iff_ne_zero.2 ht0)
    have hs_pow : 2 ^ s < r₀ := by
      have hprev : K_floor < (kSeq r₀ (s - 1) : ℝ) := hkt_gt (s - 1) (by omega)
      have h4 : 4 ≤ kSeq r₀ (s - 1) := by
        have : (3 : ℝ) < (kSeq r₀ (s - 1) : ℝ) := by linarith
        have : 3 < kSeq r₀ (s - 1) := by exact_mod_cast this
        omega
      have hmul : 4 * 2 ^ (s - 1) ≤ r₀ := by
        have := Nat.mul_div_le r₀ (2 ^ (s - 1))
        unfold kSeq at h4
        nlinarith
      have hpow_eq : 4 * 2 ^ (s - 1) = 2 * 2 ^ s := by
        have : s = (s - 1) + 1 := by omega
        conv_rhs => rw [this, pow_succ]
        ring
      have hpos : 0 < 2 ^ s := by positivity
      omega
    have hs_lt : (s : ℝ) < Real.log (r₀ : ℝ) / Real.log 2 := by
      have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      rw [lt_div_iff₀ hlog2_pos]
      have h2s : (2 : ℝ) ^ s < (r₀ : ℝ) := by exact_mod_cast hs_pow
      calc (s : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ s) := by rw [Real.log_pow]
        _ < Real.log (r₀ : ℝ) := Real.log_lt_log (by positivity) h2s
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (show 0 < s by omega)
    set γ : ℝ := 1 / (2 * (s : ℝ))
    have hγ0 : 0 < γ := by positivity
    have hγ_le_half : γ ≤ 1 / 2 := by
      have hs_ge1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs1
      dsimp only [γ]
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hγ1 : γ < 1 := by linarith
    have hrho_all := rhoSeq_bounds hρ0 hρ1 hγ0 hγ1
    have hrho_half : ∀ t ≤ s, ρ₀ / 2 ≤ rhoSeq ρ₀ γ t := by
      intro t ht
      have ht_le : (t : ℝ) ≤ (s : ℝ) := by exact_mod_cast ht
      have h1 : (t : ℝ) * γ ≤ 1 / 2 := by
        dsimp only [γ]
        rw [mul_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith
      have hge := (hrho_all t).2.2
      nlinarith
    have hL_gt : (Real.log 2 / 8) * C_L < L / (8 * (s : ℝ)) := by
      have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
      have hs_log : (s : ℝ) * Real.log 2 < Real.log (Real.exp 1 * (r₀ : ℝ) * (Δ₀ : ℝ)) := by
        have h1 : (s : ℝ) * Real.log 2 < Real.log (r₀ : ℝ) := (lt_div_iff₀ hlog2_pos).1 hs_lt
        have h2 : Real.log (r₀ : ℝ) < Real.log (Real.exp 1 * (r₀ : ℝ) * (Δ₀ : ℝ)) := by
          rw [hlog_eq, Real.log_mul (by positivity) (by positivity)]
          have : 0 ≤ Real.log (Δ₀ : ℝ) := Real.log_nonneg hΔ_ge1
          linarith
        linarith
      have hCL_pos : 0 < C_L := by
        have : (180 : ℝ) ≤ C_L := le_max_left _ _; linarith
      rw [lt_div_iff₀ (by positivity)]
      calc (Real.log 2 / 8) * C_L * (8 * (s : ℝ))
          = C_L * ((s : ℝ) * Real.log 2) := by ring
        _ < C_L * Real.log (Real.exp 1 * (r₀ : ℝ) * (Δ₀ : ℝ)) := by gcongr
        _ ≤ L := hL
    let αSeq : ℕ → ℝ := fun t => 1 + d_H * ((s - t : ℕ) : ℝ) / (s : ℝ)
    have hind : ∀ rem : ℕ, rem ≤ s →
        ∀ (V' : Finset α) (ℋ 𝒢 : Finset (Finset α)),
          IsAntichainOn V' ℋ → 𝒢 ⊆ ℋ → maxDeg ℋ ≤ Δ₀ →
          (∀ E ∈ 𝒢, E.card ≤ kSeq r₀ (s - rem)) →
          minCoverWeight V' 𝒢 q ≤
            smallEdgeMult K_sr * αSeq (s - rem) * q *
              expectedBlocked V' ℋ (rhoSeq ρ₀ γ (s - rem)) := by
      intro rem
      induction rem with
      | zero =>
        intro _ V' ℋ 𝒢 hℋ h𝒢sub _ hrank
        simp only [Nat.sub_zero] at hrank ⊢
        have hαs : αSeq s = 1 := by simp [αSeq]
        rw [hαs, mul_one]
        have hρs_pos : 0 < rhoSeq ρ₀ γ s := (hrho_all s).1
        have hρs_lt1 : rhoSeq ρ₀ γ s < 1 := lt_of_le_of_lt (hrho_all s).2.1 hρ1
        have hgap : K_sr * (kSeq r₀ s : ℝ) * q ≤ rhoSeq ρ₀ γ s := by
          have h1 : K_sr * (kSeq r₀ s : ℝ) ≤ K_sr * K_floor := by gcongr
          have h2 : K_sr * K_floor * q = ρ₀ / 2 := by
            dsimp [K_floor, L]; field_simp [show K_sr ≠ 0 by linarith, ne_of_gt hq]
          have h3 : ρ₀ / 2 ≤ rhoSeq ρ₀ γ s := hrho_half s le_rfl
          nlinarith
        exact smallEdge_cover_le_expectedBlocked hℋ h𝒢sub hrank hq hK2 hρs_pos hρs_lt1 hgap
      | succ rem ih =>
        intro hrem_le V' ℋ 𝒢 hℋ h𝒢sub hdeg' hrank
        set t := s - (rem + 1)
        have ht_lt : t < s := by omega
        have ht_succ : t + 1 = s - rem := by omega
        set k_cur := kSeq r₀ t
        set k_next := kSeq r₀ (t + 1)
        have hk_next_eq : k_next = k_cur / 2 := kSeq_succ r₀ t
        have hk_gt_floor : K_floor < (k_cur : ℝ) := hkt_gt t ht_lt
        have hk4 : 4 ≤ k_cur := by
          have : (3 : ℝ) < (k_cur : ℝ) := by linarith
          have : 3 < k_cur := by exact_mod_cast this
          omega
        have hk1 : 1 ≤ k_next := by omega
        have hklt : k_next < k_cur := by omega
        have hk_half : k_cur - 1 ≤ 2 * k_next := by omega
        have hρt_pos : 0 < rhoSeq ρ₀ γ t := (hrho_all t).1
        have hρt_lt1 : rhoSeq ρ₀ γ t < 1 := lt_of_le_of_lt (hrho_all t).2.1 hρ1
        have hρ'_lt : thinNextDensity (rhoSeq ρ₀ γ t) γ < 1 / (2 * (Δ₀ : ℝ)) :=
          lt_of_le_of_lt (hrho_all (t + 1)).2.1 hρ_lt
        set R := ((1 / 2 : ℝ) * γ * (rhoSeq ρ₀ γ t / q)) / (1 - γ * rhoSeq ρ₀ γ t)
        have hR_gt : (Real.log 2 / 8) * C_L < R := by
          have hden_pos : 0 < 1 - γ * rhoSeq ρ₀ γ t := by
            nlinarith only [hγ0, hγ1, hρt_pos, hρt_lt1]
          have hden_lt1 : 1 - γ * rhoSeq ρ₀ γ t < 1 := by
            nlinarith only [hγ0, hρt_pos]
          have hρt_half : ρ₀ / 2 ≤ rhoSeq ρ₀ γ t := hrho_half t (by omega)
          have h1 : L / 2 ≤ rhoSeq ρ₀ γ t / q := by
            dsimp only [L]
            rw [div_div, div_le_div_iff₀ (by positivity) hq]
            nlinarith only [hρt_half, hq]
          have hnum : L / (8 * (s : ℝ)) ≤ (1 / 2 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) := by
            calc L / (8 * (s : ℝ)) = (1 / 2 : ℝ) * (1 / (2 * (s : ℝ))) * (L / 2) := by ring
              _ ≤ (1 / 2 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) := by gcongr
          have hdiv_ge : (1 / 2 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) ≤ R := by
            dsimp only [R]
            rw [le_div_iff₀ hden_pos]
            have hnn : 0 ≤ (1 / 2 : ℝ) * γ * (rhoSeq ρ₀ γ t / q) := by positivity
            nlinarith only [hden_lt1, hnn]
          linarith only [hL_gt, hnum, hdiv_ge]
        have hR_gt1 : 1 < R := by
          have h180 : (180 : ℝ) ≤ C_L := le_max_left _ _
          have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith only [Real.log_two_gt_d9]
          nlinarith only [hR_gt, h180, hlog2_gt]
        have hsw_fTop :
            ∑ A ∈ indepSets V' ℋ, thinLaw V' ℋ (rhoSeq ρ₀ γ t) γ A *
              coverWeight q (fTop V' ℋ 𝒢 k_next A) ≤
            (d_H / (s : ℝ)) * q * expectedBlocked V' ℋ (rhoSeq ρ₀ γ t) := by
          have h1 := expected_fTop_coverWeight_le hℋ h𝒢sub hdeg' hrank hk1 hklt hΔ₀
            hρt_pos hρt_lt1 hγ0 hγ1 hq hρ'_lt hR_gt1
          have hk_gt : 3 + 3 * Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)) < (k_cur : ℝ) := by
            linarith only [hk_gt_floor, hKfloor_ge, hlog_eq]
          have hnum := switching_numeric_bound hr₀_ge10 hΔ₀ hs1 hs_lt hd0 hd1 hk4 hk_gt hk_half hR_gt
          have hnn : 0 ≤ q * expectedBlocked V' ℋ (rhoSeq ρ₀ γ t) :=
            mul_nonneg (le_of_lt hq) (expectedBlocked_nonneg hℋ.1 hρt_pos hρt_lt1)
          calc _ ≤ (Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) *
                    ((R⁻¹) ^ k_next * (1 / (1 - R⁻¹))) * q *
                    expectedBlocked V' ℋ (rhoSeq ρ₀ γ t) := h1
            _ = ((Δ₀ : ℝ) * (2 : ℝ) ^ (k_cur - 1) *
                  ((R⁻¹) ^ k_next * (1 / (1 - R⁻¹)))) *
                  (q * expectedBlocked V' ℋ (rhoSeq ρ₀ γ t)) := by ring
            _ ≤ (d_H / (s : ℝ)) * (q * expectedBlocked V' ℋ (rhoSeq ρ₀ γ t)) := by gcongr
            _ = (d_H / (s : ℝ)) * q * expectedBlocked V' ℋ (rhoSeq ρ₀ γ t) := by ring
        have hα_ge1 : 1 ≤ αSeq (t + 1) := by
          dsimp only [αSeq]
          have : 0 ≤ d_H * ((s - (t + 1) : ℕ) : ℝ) / (s : ℝ) := by positivity
          linarith
        have hα_step : αSeq t = αSeq (t + 1) + d_H / (s : ℝ) := by
          dsimp only [αSeq]
          have hsub : s - t = (s - (t + 1)) + 1 := by omega
          rw [hsub]; push_cast; ring
        have hstep := harris_thinning_step (k_next := k_next)
          hℋ h𝒢sub hρt_pos hρt_lt1 hγ0 hγ1 hq hM_gt1 hα_ge1 (by positivity) hsw_fTop
          (fun A hA => by
            have hihA := ih (by omega) (thinRemVerts V' ℋ A) (thinRemHyp ℋ A)
              ((kAStar V' ℋ 𝒢 A).filter fun F => F.card ≤ k_next)
              (thinRemHyp_isAntichainOn hℋ hA)
              (fun F hF => (Finset.mem_filter.1 (Finset.mem_filter.1 hF).1).1)
              (le_trans (thinRemHyp_maxDeg_le ℋ A) hdeg')
              (fun E hE => by rw [← ht_succ]; exact (Finset.mem_filter.1 hE).2)
            rw [← ht_succ] at hihA
            exact hihA)
        rw [← hα_step] at hstep
        exact hstep
    have h0 := hind s le_rfl V ℱ ℱ hℱ subset_rfl hdeg (by simpa [kSeq] using hbound)
    simp only [Nat.sub_self, rhoSeq] at h0
    have hα0 : αSeq 0 = 1 + d_H := by
      dsimp only [αSeq]
      rw [Nat.sub_zero]
      field_simp [ne_of_gt hs_pos]
    rw [hα0] at h0
    exact h0

end HarrisThinningSection

end OneDensityUniversality
