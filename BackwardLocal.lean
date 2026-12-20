module

public import BackwardCore
public import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# BackwardLocal: Proposition 4.3(b) (Local-Degree / Edge-Count 1-Pass Backward Bound)

Formalizes Section 4.2, Proposition 4.3(b) in parameterized form supporting both
Theorem 1.1(a) ($C_{\mathrm{scale}} = 1, K_{\mathrm{sr}} = 100, d_{\mathrm{sw}} = 1/100, P_{\mathrm{tail}} = 105$)
and Theorem 1.1(b) ($C_{\mathrm{scale}} = (3\varepsilon)^{-2}, K_{\mathrm{sr}} = \lceil 10 \varepsilon^{-1} \ln(e/\varepsilon) \rceil, d_{\mathrm{sw}} = \varepsilon / 20, P_{\mathrm{tail}} = 110 + 2 \ln(1/\varepsilon)$).

## Structure
- **Section 1 (Elementary Numerical & Binomial Inequalities):** `log_e_mul_47035_gt`,
  `log_gt_four_of_gt_141`, `binomLe_le_pow_div_pow`, exponential comparison lemmas, and
  polynomial-vs-exponential tail bounds.
- **Section 2 (Rank Schedule `kSeq`):** Geometric 4/5-decay rank sequence and its stopping
  index `s`, lower/upper bounds, and step-difference ratios.
- **Section 3 (Per-Step Local-Degree Switching Bound):** Cardinality decomposition of
  `cCliff` and application of `unified_cliff_switching_bound` across all buckets.
- **Section 4 (Maximal Pairwise-Disjoint Packing & `negLogIndep` Lower Bound):**
  Exact product formula for `indepProb` on pairwise-disjoint edges and maximal packing
  lower bound on `negLogIndep`.
- **Section 5 (Main Theorem `backward_local_bound`):** Instantiation of `PassSpec` and
  assembly via `cover_cost_backward_ind` and `unresolved_le_of_min_stalls`.
-/

@[expose] public section

namespace OneDensityUniversality

open scoped BigOperators

section BackwardLocalSection

variable {α : Type*} [DecidableEq α]

/-! ## Section 1: Elementary Numerical & Binomial Inequalities -/

private lemma exp_one_lt_d9' : Real.exp 1 < (27182818286 / 10000000000 : ℝ) := by
  have h := Real.exp_one_lt_d9
  linarith

private lemma exp_one_gt_d9' : (27182818283 / 10000000000 : ℝ) < Real.exp 1 := by
  have h := Real.exp_one_gt_d9
  linarith

private lemma log_e_mul_47035_gt {r₀ : ℕ} (hr₀ : 47035 ≤ r₀) :
    (47 / 4 : ℝ) < Real.log (Real.exp 1 * (r₀ : ℝ)) := by
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
  have hlog_eq : Real.log (Real.exp 1 * (r₀ : ℝ)) = 1 + Real.log (r₀ : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hr₀_pos.ne', Real.log_exp]
  rw [hlog_eq]
  have h43 : (43 / 4 : ℝ) < Real.log (47035 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    have hpow : (Real.exp (43 / 4 : ℝ)) ^ (4 : ℕ) < (47035 : ℝ) ^ (4 : ℕ) := by
      rw [← Real.exp_nat_mul]
      have h43' : (4 : ℕ) * (43 / 4 : ℝ) = (43 : ℕ) * (1 : ℝ) := by norm_num
      rw [h43', Real.exp_nat_mul]
      have h1 : (Real.exp 1) ^ (43 : ℕ) < (27182818286 / 10000000000 : ℝ) ^ (43 : ℕ) :=
        pow_lt_pow_left₀ exp_one_lt_d9' (Real.exp_pos 1).le (by norm_num)
      have h2 : (27182818286 / 10000000000 : ℝ) ^ (43 : ℕ) < (47035 : ℝ) ^ (4 : ℕ) := by
        norm_num
      linarith
    exact lt_of_pow_lt_pow_left₀ 4 (by norm_num) hpow
  have hr_ge : (47035 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
  have hlog_le : Real.log (47035 : ℝ) ≤ Real.log (r₀ : ℝ) :=
    Real.log_le_log (by norm_num) hr_ge
  linarith

private lemma log_gt_four_of_gt_141 {x : ℝ} (hx : 141 < x) : (4 : ℝ) < Real.log x := by
  rw [Real.lt_log_iff_exp_lt (by linarith)]
  have h1 : Real.exp (4 : ℝ) = (Real.exp 1) ^ (4 : ℕ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h1]
  have h2 : (Real.exp 1) ^ (4 : ℕ) < (27182818286 / 10000000000 : ℝ) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ exp_one_lt_d9' (Real.exp_pos 1).le (by norm_num)
  have h3 : (27182818286 / 10000000000 : ℝ) ^ (4 : ℕ) < 141 := by norm_num
  linarith

private lemma binomLe_le_pow_div_pow {n j : ℕ} {x : ℝ}
    (hj : j ≤ n) (hx0 : 0 < x) (hx1 : x ≤ 1) :
    (binomLe n j : ℝ) ≤ (1 + x) ^ n / x ^ j := by
  rw [le_div_iff₀ (pow_pos hx0 j)]
  unfold binomLe
  rw [Nat.cast_sum, Finset.sum_mul]
  calc ∑ b ∈ Finset.range (j + 1), (n.choose b : ℝ) * x ^ j
      ≤ ∑ b ∈ Finset.range (j + 1), (n.choose b : ℝ) * x ^ b := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hbj : b ≤ j := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hx0.le hx1 hbj) (Nat.cast_nonneg _)
    _ ≤ ∑ b ∈ Finset.range (n + 1), (n.choose b : ℝ) * x ^ b := by
        refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hj)) ?_
        intro b _ _
        exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx0.le b)
    _ = (x + 1) ^ n := by
        rw [add_pow]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = (1 + x) ^ n := by ring

private lemma taylor4_le_exp {x : ℝ} (hx : 0 ≤ x) :
    1 + x + x ^ 2 / 2 + x ^ 3 / 6 + x ^ 4 / 24 ≤ Real.exp x := by
  have h := Real.sum_le_exp_of_nonneg hx 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_2505_div_1000_ge :
    (3125 / 256 : ℝ) ≤ Real.exp (2505 / 1000 : ℝ) := by
  have hsplit : Real.exp (2505 / 1000 : ℝ) = (Real.exp 1) ^ (2 : ℕ) * Real.exp (505 / 1000 : ℝ) := by
    rw [← Real.exp_nat_mul, ← Real.exp_add]
    congr 1; norm_num
  rw [hsplit]
  have h1 : (27182818283 / 10000000000 : ℝ) ^ (2 : ℕ) ≤ (Real.exp 1) ^ (2 : ℕ) :=
    pow_le_pow_left₀ (by norm_num) exp_one_gt_d9'.le 2
  have h2 : (1 + (505 / 1000 : ℝ) + (505 / 1000 : ℝ) ^ 2 / 2 +
      (505 / 1000 : ℝ) ^ 3 / 6 + (505 / 1000 : ℝ) ^ 4 / 24) ≤ Real.exp (505 / 1000 : ℝ) :=
    taylor4_le_exp (by norm_num)
  have h3 : (3125 / 256 : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ (2 : ℕ) *
      (1 + (505 / 1000 : ℝ) + (505 / 1000 : ℝ) ^ 2 / 2 +
        (505 / 1000 : ℝ) ^ 3 / 6 + (505 / 1000 : ℝ) ^ 4 / 24) := by norm_num
  have h4 := mul_le_mul h1 h2 (by norm_num) (pow_nonneg (Real.exp_pos 1).le 2)
  linarith

private lemma exp_1104_div_1000_le :
    Real.exp (1104 / 1000 : ℝ) ≤ 100 * Real.exp (-7 / 2 : ℝ) := by
  have hpos : 0 < Real.exp (7 / 2 : ℝ) := Real.exp_pos _
  have hgoal : Real.exp (4604 / 1000 : ℝ) ≤ 100 := by
    have hsplit : Real.exp (4604 / 1000 : ℝ) * Real.exp (396 / 1000 : ℝ) = (Real.exp 1) ^ (5 : ℕ) := by
      rw [← Real.exp_add, ← Real.exp_nat_mul]
      congr 1; norm_num
    have h1 : (Real.exp 1) ^ (5 : ℕ) ≤ (27182818286 / 10000000000 : ℝ) ^ (5 : ℕ) :=
      pow_le_pow_left₀ (Real.exp_pos 1).le exp_one_lt_d9'.le 5
    have h2 : (1 + (396 / 1000 : ℝ) + (396 / 1000 : ℝ) ^ 2 / 2 +
        (396 / 1000 : ℝ) ^ 3 / 6 + (396 / 1000 : ℝ) ^ 4 / 24) ≤ Real.exp (396 / 1000 : ℝ) :=
      taylor4_le_exp (by norm_num)
    have h3 : (27182818286 / 10000000000 : ℝ) ^ (5 : ℕ) ≤ 100 *
        (1 + (396 / 1000 : ℝ) + (396 / 1000 : ℝ) ^ 2 / 2 +
          (396 / 1000 : ℝ) ^ 3 / 6 + (396 / 1000 : ℝ) ^ 4 / 24) := by norm_num
    have h4 : Real.exp (4604 / 1000 : ℝ) * Real.exp (396 / 1000 : ℝ) ≤
        100 * Real.exp (396 / 1000 : ℝ) := by
      nlinarith [hsplit, h1, h2, h3]
    exact le_of_mul_le_mul_right h4 (Real.exp_pos _)
  have hmul : Real.exp (1104 / 1000 : ℝ) = Real.exp (4604 / 1000 : ℝ) * Real.exp (-7 / 2 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hmul]
  exact mul_le_mul_of_nonneg_right hgoal (Real.exp_pos _).le

private lemma inv_one_sub_exp_neg7div2_le :
    (1 : ℝ) / (1 - Real.exp (-7 / 2 : ℝ)) ≤ 11 / 10 := by
  have hexp_le : Real.exp (-7 / 2 : ℝ) ≤ 1 / 11 := by
    have hneg : (-7 / 2 : ℝ) = -(7 / 2 : ℝ) := by ring
    rw [hneg, Real.exp_neg]
    have h1 : (11 : ℝ) ≤ Real.exp (7 / 2 : ℝ) := by
      have h2 : (Real.exp 1) ^ (3 : ℕ) ≤ Real.exp (7 / 2 : ℝ) := by
        rw [← Real.exp_nat_mul]
        exact Real.exp_le_exp.2 (by norm_num)
      have h3 : (27182818283 / 10000000000 : ℝ) ^ (3 : ℕ) ≤ (Real.exp 1) ^ (3 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) exp_one_gt_d9'.le 3
      have h4 : (11 : ℝ) ≤ (27182818283 / 10000000000 : ℝ) ^ (3 : ℕ) := by norm_num
      linarith
    have hpos : (0 : ℝ) < Real.exp (7 / 2 : ℝ) := Real.exp_pos _
    rw [inv_eq_one_div, div_le_div_iff₀ hpos (by norm_num : (0 : ℝ) < 11)]
    linarith
  have hden : 0 < 1 - Real.exp (-7 / 2 : ℝ) := by linarith
  rw [div_le_iff₀ hden]
  linarith

private lemma four_le_exp_142_div_100 : (4 : ℝ) ≤ Real.exp (142 / 100 : ℝ) := by
  have hsplit : Real.exp (142 / 100 : ℝ) = Real.exp 1 * Real.exp (42 / 100 : ℝ) := by
    rw [← Real.exp_add]; congr 1; norm_num
  rw [hsplit]
  have h1 := exp_one_gt_d9'.le
  have h2 : 1 + (42 / 100 : ℝ) + (42 / 100 : ℝ) ^ 2 / 2 + (42 / 100 : ℝ) ^ 3 / 6 +
      (42 / 100 : ℝ) ^ 4 / 24 ≤ Real.exp (42 / 100 : ℝ) :=
    taylor4_le_exp (by norm_num)
  have h3 : (4 : ℝ) ≤ (27182818283 / 10000000000 : ℝ) *
      (1 + (42 / 100 : ℝ) + (42 / 100 : ℝ) ^ 2 / 2 + (42 / 100 : ℝ) ^ 3 / 6 +
        (42 / 100 : ℝ) ^ 4 / 24) := by norm_num
  have h4 := mul_le_mul h1 h2 (by norm_num) (Real.exp_pos 1).le
  linarith

private lemma cube_mul_exp_switching_le {x : ℝ} (hx : 142 ≤ x) :
    (6 / 100 : ℝ) * x ^ 3 * Real.exp (-(292 / 1000 : ℝ) * x) ≤ (1e-12 : ℝ) := by
  set d := x - 142
  have hd : 0 ≤ d := by linarith
  have hratio : x / 142 ≤ Real.exp (d / 142) := by
    have h := Real.add_one_le_exp (d / 142)
    have heq : x / 142 = d / 142 + 1 := by simp only [d]; ring
    linarith
  have hcube : (x / 142) ^ (3 : ℕ) ≤ Real.exp ((292 / 1000 : ℝ) * d) := by
    calc (x / 142) ^ (3 : ℕ)
        ≤ (Real.exp (d / 142)) ^ (3 : ℕ) :=
          pow_le_pow_left₀ (by linarith) hratio 3
      _ = Real.exp ((3 : ℕ) * (d / 142)) := (Real.exp_nat_mul _ 3).symm
      _ ≤ Real.exp ((292 / 1000 : ℝ) * d) := by
          apply Real.exp_le_exp.2
          push_cast
          linarith
  have hstep1 : x ^ 3 * Real.exp (-(292 / 1000 : ℝ) * x) ≤
      142 ^ 3 * Real.exp (-(292 / 1000 : ℝ) * 142) := by
    have hmul := mul_le_mul_of_nonneg_right hcube
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 142 ^ 3) (Real.exp_pos (-(292 / 1000 : ℝ) * x)).le)
    have hlhs : (x / 142) ^ (3 : ℕ) * (142 ^ 3 * Real.exp (-(292 / 1000 : ℝ) * x)) =
        x ^ 3 * Real.exp (-(292 / 1000 : ℝ) * x) := by ring
    have hrhs : Real.exp ((292 / 1000 : ℝ) * d) * (142 ^ 3 * Real.exp (-(292 / 1000 : ℝ) * x)) =
        142 ^ 3 * Real.exp (-(292 / 1000 : ℝ) * 142) := by
      have harg : (292 / 1000 : ℝ) * d + (-(292 / 1000 : ℝ) * x) = -(292 / 1000 : ℝ) * 142 := by
        simp only [d]; ring
      calc Real.exp ((292 / 1000 : ℝ) * d) * (142 ^ 3 * Real.exp (-(292 / 1000 : ℝ) * x))
          = 142 ^ 3 * (Real.exp ((292 / 1000 : ℝ) * d) * Real.exp (-(292 / 1000 : ℝ) * x)) := by ring
        _ = 142 ^ 3 * Real.exp ((292 / 1000 : ℝ) * d + -(292 / 1000 : ℝ) * x) := by rw [← Real.exp_add]
        _ = 142 ^ 3 * Real.exp (-(292 / 1000 : ℝ) * 142) := by rw [harg]
    linarith
  have hstep2 : (6 / 100 : ℝ) * 142 ^ 3 * Real.exp (-(292 / 1000 : ℝ) * 142) ≤ (1e-12 : ℝ) := by
    have hexp41 : (6 / 100 : ℝ) * 142 ^ 3 * (10 : ℝ) ^ (12 : ℕ) ≤ Real.exp (41 : ℝ) := by
      have h1 : Real.exp (41 : ℝ) = (Real.exp 1) ^ (41 : ℕ) := by
        rw [← Real.exp_nat_mul]; norm_num
      rw [h1]
      have h2 : (27182818283 / 10000000000 : ℝ) ^ (41 : ℕ) ≤ (Real.exp 1) ^ (41 : ℕ) :=
        pow_le_pow_left₀ (by norm_num) exp_one_gt_d9'.le 41
      have h3 : (6 / 100 : ℝ) * 142 ^ 3 * (10 : ℝ) ^ (12 : ℕ) ≤
          (27182818283 / 10000000000 : ℝ) ^ (41 : ℕ) := by norm_num
      linarith
    have hexp_le : Real.exp (41 : ℝ) ≤ Real.exp ((292 / 1000 : ℝ) * 142) :=
      Real.exp_le_exp.2 (by norm_num)
    have hpos : 0 < Real.exp ((292 / 1000 : ℝ) * 142) := Real.exp_pos _
    have hinv : Real.exp (-(292 / 1000 : ℝ) * 142) = (Real.exp ((292 / 1000 : ℝ) * 142))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hinv, mul_inv_le_iff₀ hpos]
    have h12 : (1e-12 : ℝ) * (10 : ℝ) ^ (12 : ℕ) = 1 := by norm_num
    nlinarith [hexp41, hexp_le, h12]
  nlinarith

private lemma mul_exp_neg_div_eight_le_log_two {K : ℝ} (hK : 141 < K) :
    K * Real.exp (-(1 / 8 : ℝ) * K) ≤ Real.log 2 := by
  set u := K / 8
  have hu : (17 : ℝ) < u := by simp only [u]; linarith
  have hsum := Real.sum_le_exp_of_nonneg (by linarith : 0 ≤ u) 4
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  have hcub : u ^ 3 / 6 ≤ Real.exp u := by
    have h1 : 0 ≤ 1 + u + u ^ 2 / 2 := by nlinarith
    linarith
  have hexp_pos : 0 < Real.exp u := Real.exp_pos u
  have hle_half : K * Real.exp (-(1 / 8 : ℝ) * K) ≤ 1 / 2 := by
    have hinv : Real.exp (-(1 / 8 : ℝ) * K) = (Real.exp u)⁻¹ := by
      rw [← Real.exp_neg]; congr 1; simp only [u]; ring
    rw [hinv, mul_inv_le_iff₀ hexp_pos]
    have hKu : K = 8 * u := by simp only [u]; ring
    rw [hKu]
    have hsq : (96 : ℝ) ≤ u ^ 2 := by nlinarith
    have hmul : 8 * u ≤ (1 / 2 : ℝ) * (u ^ 3 / 6) := by nlinarith
    linarith
  have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  linarith

/-! ## Section 2: Geometric Rank Sequence `kSeq` -/

private def kSeq (r₀ : ℕ) : ℕ → ℕ
  | 0 => r₀
  | i + 1 => (4 * kSeq r₀ i) / 5

private lemma kSeq_step_lt (r₀ i : ℕ) (hpos : 1 ≤ kSeq r₀ i) :
    kSeq r₀ (i + 1) < kSeq r₀ i := by
  simp only [kSeq]
  omega

private lemma kSeq_le_pow (r₀ i : ℕ) :
    (kSeq r₀ i : ℝ) ≤ (4 / 5 : ℝ) ^ i * (r₀ : ℝ) := by
  induction i with
  | zero => simp [kSeq]
  | succ i ih =>
    simp only [kSeq]
    have hdiv : (((4 * kSeq r₀ i) / 5 : ℕ) : ℝ) ≤ (4 / 5 : ℝ) * (kSeq r₀ i : ℝ) := by
      have hnat : 5 * ((4 * kSeq r₀ i) / 5) ≤ 4 * kSeq r₀ i := Nat.mul_div_le _ 5
      have hreal : (5 : ℝ) * (((4 * kSeq r₀ i) / 5 : ℕ) : ℝ) ≤ 4 * (kSeq r₀ i : ℝ) := by
        exact_mod_cast hnat
      linarith
    calc (((4 * kSeq r₀ i) / 5 : ℕ) : ℝ)
        ≤ (4 / 5 : ℝ) * (kSeq r₀ i : ℝ) := hdiv
      _ ≤ (4 / 5 : ℝ) * ((4 / 5 : ℝ) ^ i * (r₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = (4 / 5 : ℝ) ^ (i + 1) * (r₀ : ℝ) := by rw [pow_succ']; ring

private lemma kSeq_le_sub (r₀ i : ℕ) : kSeq r₀ i ≤ r₀ - i := by
  induction i with
  | zero => simp [kSeq]
  | succ i ih =>
    by_cases h0 : kSeq r₀ i = 0
    · simp [kSeq, h0]
    · have hlt := kSeq_step_lt r₀ i (Nat.pos_of_ne_zero h0)
      omega

private lemma exists_kSeq_le (r₀ : ℕ) {K_floor : ℝ} (hK : 0 ≤ K_floor) :
    ∃ i, 1 ≤ i ∧ (kSeq r₀ i : ℝ) ≤ K_floor := by
  refine ⟨r₀ + 1, by omega, ?_⟩
  have h0 : kSeq r₀ (r₀ + 1) = 0 := by
    have := kSeq_le_sub r₀ (r₀ + 1)
    omega
  rw [h0]
  simpa using hK

private lemma kSeq_lower_bound {k : ℕ} (hk : 142 ≤ k) :
    (794 / 1000 : ℝ) * (k : ℝ) ≤ (((4 * k) / 5 : ℕ) : ℝ) := by
  have hnat : 4 * k - 4 ≤ 5 * ((4 * k) / 5) := by omega
  have hreal : (4 : ℝ) * (k : ℝ) - 4 ≤ 5 * (((4 * k) / 5 : ℕ) : ℝ) := by
    have h1 : (4 * k - 4 : ℕ) + 4 = 4 * k := by omega
    have h2 : ((4 * k - 4 : ℕ) : ℝ) ≤ (5 : ℝ) * (((4 * k) / 5 : ℕ) : ℝ) := by
      exact_mod_cast hnat
    have h3 : ((4 * k - 4 : ℕ) : ℝ) + 4 = 4 * (k : ℝ) := by exact_mod_cast h1
    linarith
  have hk_real : (142 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  linarith

private lemma binomLe_k_diff_le_exp {k j : ℕ} (hj : 5 * j ≤ k - 1) :
    (binomLe (k - 1) j : ℝ) ≤ Real.exp ((501 / 1000 : ℝ) * (k : ℝ)) := by
  have hjn : j ≤ k - 1 := by omega
  have h1 := binomLe_le_pow_div_pow hjn (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hpow5 : (binomLe (k - 1) j : ℝ) ^ (5 : ℕ) ≤
      (Real.exp ((501 / 1000 : ℝ) * (k : ℝ))) ^ (5 : ℕ) := by
    have hbase : (binomLe (k - 1) j : ℝ) ≤ (5 / 4 : ℝ) ^ (k - 1) * (4 : ℝ) ^ j := by
      have heq : (1 + (1 / 4 : ℝ)) ^ (k - 1) / (1 / 4 : ℝ) ^ j =
          (5 / 4 : ℝ) ^ (k - 1) * (4 : ℝ) ^ j := by
        rw [one_div, inv_pow, div_inv_eq_mul]; norm_num
      linarith
    calc (binomLe (k - 1) j : ℝ) ^ (5 : ℕ)
        ≤ ((5 / 4 : ℝ) ^ (k - 1) * (4 : ℝ) ^ j) ^ (5 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 5
      _ = (5 / 4 : ℝ) ^ (5 * (k - 1)) * (4 : ℝ) ^ (5 * j) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm (k - 1) 5, mul_comm j 5]
      _ ≤ (5 / 4 : ℝ) ^ (5 * (k - 1)) * (4 : ℝ) ^ (k - 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
          exact pow_le_pow_right₀ (by norm_num) hj
      _ = (3125 / 256 : ℝ) ^ (k - 1) := by
          rw [pow_mul, ← mul_pow]
          congr 1; norm_num
      _ ≤ (Real.exp (2505 / 1000 : ℝ)) ^ (k - 1) :=
          pow_le_pow_left₀ (by norm_num) exp_2505_div_1000_ge (k - 1)
      _ = Real.exp (((k - 1 : ℕ) : ℝ) * (2505 / 1000 : ℝ)) := (Real.exp_nat_mul _ _).symm
      _ ≤ Real.exp ((5 : ℕ) * ((501 / 1000 : ℝ) * (k : ℝ))) := by
          apply Real.exp_le_exp.2
          have hkle : ((k - 1 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast Nat.sub_le k 1
          push_cast
          linarith
      _ = (Real.exp ((501 / 1000 : ℝ) * (k : ℝ))) ^ (5 : ℕ) := Real.exp_nat_mul _ 5
  exact le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0) (Real.exp_pos _).le hpow5

private lemma binomLe_full_diff_le_exp {k : ℕ} (hk : 142 ≤ k) :
    (binomLe k (k - (4 * k) / 5) : ℝ) ≤ Real.exp ((511 / 1000 : ℝ) * (k : ℝ)) := by
  set d := k - (4 * k) / 5
  have hdn : d ≤ k := Nat.sub_le k _
  have h5d : 5 * d ≤ k + 4 := by simp only [d]; omega
  have h1 := binomLe_le_pow_div_pow hdn (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
  have hbase : (binomLe k d : ℝ) ≤ (5 / 4 : ℝ) ^ k * (4 : ℝ) ^ d := by
    have heq : (1 + (1 / 4 : ℝ)) ^ k / (1 / 4 : ℝ) ^ d =
        (5 / 4 : ℝ) ^ k * (4 : ℝ) ^ d := by
      rw [one_div, inv_pow, div_inv_eq_mul]; norm_num
    linarith
  have hpow5 : (binomLe k d : ℝ) ^ (5 : ℕ) ≤
      (4 * Real.exp ((501 / 1000 : ℝ) * (k : ℝ))) ^ (5 : ℕ) := by
    calc (binomLe k d : ℝ) ^ (5 : ℕ)
        ≤ ((5 / 4 : ℝ) ^ k * (4 : ℝ) ^ d) ^ (5 : ℕ) :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) hbase 5
      _ = (5 / 4 : ℝ) ^ (5 * k) * (4 : ℝ) ^ (5 * d) := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 5, mul_comm d 5]
      _ ≤ (5 / 4 : ℝ) ^ (5 * k) * (4 : ℝ) ^ (k + 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (by norm_num) _)
          exact pow_le_pow_right₀ (by norm_num) h5d
      _ = (4 : ℝ) ^ 4 * (3125 / 256 : ℝ) ^ k := by
          rw [pow_add, pow_mul]
          have : (5 / 4 : ℝ) ^ 5 * 4 = 3125 / 256 := by norm_num
          calc ((5 / 4 : ℝ) ^ 5) ^ k * ((4 : ℝ) ^ k * (4 : ℝ) ^ 4)
              = (4 : ℝ) ^ 4 * (((5 / 4 : ℝ) ^ 5) ^ k * (4 : ℝ) ^ k) := by ring
            _ = (4 : ℝ) ^ 4 * (((5 / 4 : ℝ) ^ 5 * 4) ^ k) := by rw [← mul_pow]
            _ = (4 : ℝ) ^ 4 * (3125 / 256 : ℝ) ^ k := by rw [this]
      _ ≤ (4 : ℝ) ^ 5 * (Real.exp (2505 / 1000 : ℝ)) ^ k := by
          refine mul_le_mul (by norm_num)
            (pow_le_pow_left₀ (by norm_num) exp_2505_div_1000_ge k)
            (pow_nonneg (by norm_num) k) (by norm_num)
      _ = (4 : ℝ) ^ 5 * (Real.exp ((501 / 1000 : ℝ) * (k : ℝ))) ^ (5 : ℕ) := by
          congr 1
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          congr 1; push_cast; ring
      _ = (4 * Real.exp ((501 / 1000 : ℝ) * (k : ℝ))) ^ (5 : ℕ) := (mul_pow _ _ 5).symm
  have hle4 : (binomLe k d : ℝ) ≤ 4 * Real.exp ((501 / 1000 : ℝ) * (k : ℝ)) :=
    le_of_pow_le_pow_left₀ (by norm_num : 5 ≠ 0)
      (mul_nonneg (by norm_num) (Real.exp_pos _).le) hpow5
  have h4exp : (4 : ℝ) ≤ Real.exp ((10 / 1000 : ℝ) * (k : ℝ)) := by
    have hk_real : (142 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact four_le_exp_142_div_100.trans (Real.exp_le_exp.2 (by linarith))
  calc (binomLe k d : ℝ)
      ≤ 4 * Real.exp ((501 / 1000 : ℝ) * (k : ℝ)) := hle4
    _ ≤ Real.exp ((10 / 1000 : ℝ) * (k : ℝ)) * Real.exp ((501 / 1000 : ℝ) * (k : ℝ)) :=
        mul_le_mul_of_nonneg_right h4exp (Real.exp_pos _).le
    _ = Real.exp ((511 / 1000 : ℝ) * (k : ℝ)) := by
        rw [← Real.exp_add]; congr 1; ring

/-! ## Section 3: Per-Step Local-Degree Switching Bound Helpers -/

private lemma bucketEdges_card_bounds (P : PassSpec α) (𝒢 : Finset (Finset α))
    {i : ℕ} (hi : i < P.s) {E : Finset α} (hE : E ∈ bucketEdges P 𝒢 i) :
    P.k (i + 1) < E.card ∧ E.card ≤ P.k i := by
  have hbkt : bktIdx P E.card = i := (Finset.mem_filter.1 hE).2
  unfold bktIdx at hbkt
  split_ifs at hbkt with h
  · have hspec := Nat.find_spec h
    rw [hbkt] at hspec
    exact hspec.2
  · omega

private lemma cCliff_card_le_of_rank
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_cur k_next : ℕ} {ρ γ c : ℝ} {A I : Finset α}
    (hrank : ∀ E ∈ 𝒢_rem, E.card ≤ k_cur)
    (hI : I ∈ cCliff V ℋ 𝒢_rem k_next ρ γ c A) :
    k_next < I.card ∧ I.card ≤ k_cur := by
  rcases Finset.mem_filter.1 hI with ⟨_, hgt, ⟨F, hF, hIF⟩, _, _⟩
  refine ⟨hgt, ?_⟩
  have hFkA : F ∈ kAStar V ℋ 𝒢_rem A := (Finset.mem_filter.1 hF).1
  rcases (Finset.mem_filter.1 hFkA).2 with ⟨G, hG, hFG⟩
  have hGmem : G ∈ (𝒢_rem.image (· \ A)).filter fun G => Disjoint G (blockedSet V ℋ A) :=
    minFamily_subset _ hG
  rcases Finset.mem_image.1 (Finset.mem_filter.1 hGmem).1 with ⟨E, hE, rfl⟩
  exact (Finset.card_le_card ((hIF.trans hFG).trans Finset.sdiff_subset)).trans (hrank E hE)

private lemma coverWeight_cCliff_eq_sum
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_cur k_next : ℕ} {ρ γ c q : ℝ} {A : Finset α}
    (hrank : ∀ E ∈ 𝒢_rem, E.card ≤ k_cur) :
    coverWeight q (cCliff V ℋ 𝒢_rem k_next ρ γ c A) =
      ∑ j ∈ Finset.range (k_cur - k_next),
        coverWeight q ((cCliff V ℋ 𝒢_rem k_next ρ γ c A).filter fun I => I.card = k_cur - j) := by
  set C := cCliff V ℋ 𝒢_rem k_next ρ γ c A
  have hpart : C = (Finset.range (k_cur - k_next)).biUnion
      (fun j => C.filter fun I => I.card = k_cur - j) := by
    ext I
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter]
    constructor
    · intro hI
      have ⟨hgt, hle⟩ := cCliff_card_le_of_rank hrank hI
      exact ⟨k_cur - I.card, by omega, hI, by omega⟩
    · rintro ⟨_, _, hI, _⟩
      exact hI
  have hdisj : Set.PairwiseDisjoint (Finset.range (k_cur - k_next) : Set ℕ)
      (fun j => C.filter fun I => I.card = k_cur - j) := by
    intro j₁ hj₁ j₂ hj₂ hne
    rw [Finset.mem_coe, Finset.mem_range] at hj₁ hj₂
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro I h1 h2
    have c1 := (Finset.mem_filter.1 h1).2
    have c2 := (Finset.mem_filter.1 h2).2
    omega
  unfold coverWeight
  conv_lhs => rw [hpart]
  rw [Finset.sum_biUnion hdisj]

/-! ## Section 4: Maximal Pairwise-Disjoint Packing & `negLogIndep` Lower Bound -/

private lemma bernProb_union_disjoint
    {V₁ V₂ X Z : Finset α} {ρ : ℝ}
    (hdisj : Disjoint V₁ V₂) (hX : X ⊆ V₁) (hZ : Z ⊆ V₂) :
    bernProb (V₁ ∪ V₂) ρ (X ∪ Z) = bernProb V₁ ρ X * bernProb V₂ ρ Z := by
  have hXZ : Disjoint X Z := hdisj.mono hX hZ
  have hsub : X ∪ Z ⊆ V₁ ∪ V₂ := Finset.union_subset_union hX hZ
  simp only [bernProb, hX, hZ, hsub, ↓reduceIte]
  have hcV : (V₁ ∪ V₂).card = V₁.card + V₂.card := Finset.card_union_of_disjoint hdisj
  have hcXZ : (X ∪ Z).card = X.card + Z.card := Finset.card_union_of_disjoint hXZ
  have hXle : X.card ≤ V₁.card := Finset.card_le_card hX
  have hZle : Z.card ≤ V₂.card := Finset.card_le_card hZ
  have hsub_eq : (V₁ ∪ V₂).card - (X ∪ Z).card = (V₁.card - X.card) + (V₂.card - Z.card) := by
    omega
  rw [hsub_eq, hcXZ, pow_add, pow_add]
  ring

private lemma indepProb_pairwise_disjoint
    {V : Finset α} {𝒬 : Finset (Finset α)} {ρ : ℝ}
    (h𝒬 : IsHypergraphOn V 𝒬) (hpair : Set.Pairwise (𝒬 : Set (Finset α)) Disjoint) :
    indepProb V 𝒬 ρ = ∏ P ∈ 𝒬, (1 - ρ ^ P.card) := by
  induction 𝒬 using Finset.induction_on generalizing V with
  | empty =>
    simp [indepProb, indepSets_empty, sum_bernProb]
  | @insert P 𝒬' hPnot ih =>
    rw [Finset.prod_insert hPnot]
    have hPV : P ⊆ V := (h𝒬 P (Finset.mem_insert_self P 𝒬')).2
    have hPdisj : ∀ Q ∈ 𝒬', Disjoint P Q := fun Q hQ =>
      hpair (Finset.mem_insert_self P 𝒬') (Finset.mem_insert_of_mem hQ)
        (fun h => hPnot (h ▸ hQ))
    have h𝒬' : IsHypergraphOn (V \ P) 𝒬' := by
      intro Q hQ
      refine ⟨(h𝒬 Q (Finset.mem_insert_of_mem hQ)).1, ?_⟩
      exact Finset.subset_sdiff.2 ⟨(h𝒬 Q (Finset.mem_insert_of_mem hQ)).2, (hPdisj Q hQ).symm⟩
    have hpair' : Set.Pairwise (𝒬' : Set (Finset α)) Disjoint :=
      hpair.mono (Finset.subset_insert P 𝒬')
    have hdisj_VP : Disjoint P (V \ P) := Finset.disjoint_sdiff
    have hunion_VP : P ∪ (V \ P) = V := Finset.union_sdiff_of_subset hPV
    have hfactor : indepProb V (insert P 𝒬') ρ =
        (∑ X ∈ P.powerset.erase P, bernProb P ρ X) * indepProb (V \ P) 𝒬' ρ := by
      unfold indepProb
      rw [Finset.sum_mul_sum, ← Finset.sum_product']
      symm
      refine Finset.sum_bij (fun p _ => p.1 ∪ p.2) ?_ ?_ ?_ ?_
      · rintro ⟨X, Z⟩ hp
        rcases Finset.mem_product.1 hp with ⟨hX, hZ⟩
        rcases Finset.mem_erase.1 hX with ⟨hXne, hXpow⟩
        have hXP : X ⊆ P := Finset.mem_powerset.1 hXpow
        rcases mem_indepSets.1 hZ with ⟨hZVP, hZno⟩
        rw [mem_indepSets]
        refine ⟨(Finset.union_subset_union hXP hZVP).trans (by rw [hunion_VP]), fun E hE hEXZ => ?_⟩
        rcases Finset.mem_insert.1 hE with hEP | hE'
        · subst hEP
          have hPX : E ⊆ X := fun x hx => by
            rcases Finset.mem_union.1 (hEXZ hx) with hxX | hxZ
            · exact hxX
            · exact absurd hx (Finset.mem_sdiff.1 (hZVP hxZ)).2
          exact hXne (Finset.Subset.antisymm hXP hPX)
        · have hEZ : E ⊆ Z := fun x hx => by
            rcases Finset.mem_union.1 (hEXZ hx) with hxX | hxZ
            · exact absurd (hXP hxX) (Finset.disjoint_right.1 (hPdisj E hE') hx)
            · exact hxZ
          exact hZno E hE' hEZ
      · rintro ⟨X₁, Z₁⟩ hp₁ ⟨X₂, Z₂⟩ hp₂ heq
        rcases Finset.mem_product.1 hp₁ with ⟨hX₁, hZ₁⟩
        rcases Finset.mem_product.1 hp₂ with ⟨hX₂, hZ₂⟩
        have hX₁P : X₁ ⊆ P := Finset.mem_powerset.1 (Finset.mem_erase.1 hX₁).2
        have hX₂P : X₂ ⊆ P := Finset.mem_powerset.1 (Finset.mem_erase.1 hX₂).2
        have hZ₁VP : Z₁ ⊆ V \ P := (mem_indepSets.1 hZ₁).1
        have hZ₂VP : Z₂ ⊆ V \ P := (mem_indepSets.1 hZ₂).1
        have hXeq : X₁ = X₂ := by
          calc X₁ = (X₁ ∪ Z₁) ∩ P := by
                rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hX₁P,
                  Finset.disjoint_iff_inter_eq_empty.1 (hdisj_VP.symm.mono_left hZ₁VP),
                  Finset.union_empty]
            _ = (X₂ ∪ Z₂) ∩ P := by rw [heq]
            _ = X₂ := by
                rw [Finset.union_inter_distrib_right, Finset.inter_eq_left.2 hX₂P,
                  Finset.disjoint_iff_inter_eq_empty.1 (hdisj_VP.symm.mono_left hZ₂VP),
                  Finset.union_empty]
        have hZeq : Z₁ = Z₂ := by
          calc Z₁ = (X₁ ∪ Z₁) \ P := by
                rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hX₁P,
                  Finset.empty_union, Finset.sdiff_eq_self_of_disjoint (hdisj_VP.symm.mono_left hZ₁VP)]
            _ = (X₂ ∪ Z₂) \ P := by rw [heq]
            _ = Z₂ := by
                rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_empty_iff_subset.2 hX₂P,
                  Finset.empty_union, Finset.sdiff_eq_self_of_disjoint (hdisj_VP.symm.mono_left hZ₂VP)]
        exact Prod.ext hXeq hZeq
      · intro Y hY
        rcases mem_indepSets.1 hY with ⟨hYV, hYno⟩
        refine ⟨(Y ∩ P, Y \ P), Finset.mem_product.2 ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.mem_erase, Finset.mem_powerset]
          refine ⟨fun heq => hYno P (Finset.mem_insert_self P 𝒬') ?_, Finset.inter_subset_right⟩
          rw [← heq]; exact Finset.inter_subset_left
        · rw [mem_indepSets]
          refine ⟨Finset.sdiff_subset_sdiff hYV (Finset.Subset.refl P), fun Q hQ hQsub => ?_⟩
          exact hYno Q (Finset.mem_insert_of_mem hQ) (hQsub.trans Finset.sdiff_subset)
        · ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]; tauto
      · rintro ⟨X, Z⟩ hp
        rcases Finset.mem_product.1 hp with ⟨hX, hZ⟩
        have hXP : X ⊆ P := Finset.mem_powerset.1 (Finset.mem_erase.1 hX).2
        have hZVP : Z ⊆ V \ P := (mem_indepSets.1 hZ).1
        have h := bernProb_union_disjoint hdisj_VP hXP hZVP (ρ := ρ)
        rw [hunion_VP] at h
        exact h.symm
    have hPsum : ∑ X ∈ P.powerset.erase P, bernProb P ρ X = 1 - ρ ^ P.card := by
      have hmem : P ∈ P.powerset := Finset.mem_powerset.2 (Finset.Subset.refl P)
      have htot := sum_bernProb P ρ
      have hadd := Finset.add_sum_erase P.powerset (bernProb P ρ) hmem
      have hself : bernProb P ρ P = ρ ^ P.card := by
        simp [bernProb]
      linarith
    rw [hfactor, hPsum, ih h𝒬' hpair']

private lemma exists_maximal_packing_card_ge
    {V : Finset α} {ℱ : Finset (Finset α)} {r₀ Δ₀ : ℕ}
    (hℱ : IsHypergraphOn V ℱ)
    (hbound : ∀ E ∈ ℱ, E.card ≤ r₀) (hdeg : maxDeg ℱ ≤ Δ₀) :
    ∃ 𝒬 ⊆ ℱ, Set.Pairwise (𝒬 : Set (Finset α)) Disjoint ∧
      ℱ.card ≤ 𝒬.card * (r₀ * Δ₀) := by
  classical
  let S : Finset (Finset (Finset α)) :=
    ℱ.powerset.filter fun 𝒬 => Set.Pairwise (𝒬 : Set (Finset α)) Disjoint
  have hemp : ∅ ∈ S := by
    simp [S]
  rcases Finset.exists_max_image S Finset.card ⟨∅, hemp⟩ with ⟨𝒬, h𝒬S, hmax⟩
  rcases Finset.mem_filter.1 h𝒬S with ⟨h𝒬pow, hpair⟩
  have h𝒬sub : 𝒬 ⊆ ℱ := Finset.mem_powerset.1 h𝒬pow
  refine ⟨𝒬, h𝒬sub, hpair, ?_⟩
  have hcov : ℱ ⊆ 𝒬.biUnion fun P => P.biUnion fun v => ℱ.filter (fun E => v ∈ E) := by
    intro E hE
    by_contra hnot
    have hdisj_all : ∀ P ∈ 𝒬, Disjoint E P := by
      intro P hP
      rw [Finset.disjoint_left]
      intro v hvE hvP
      exact hnot (Finset.mem_biUnion.2 ⟨P, hP, Finset.mem_biUnion.2
        ⟨v, hvP, Finset.mem_filter.2 ⟨hE, hvE⟩⟩⟩)
    have hEnot : E ∉ 𝒬 := by
      intro hEP
      rcases (hℱ E hE).1 with ⟨v, hv⟩
      exact Finset.disjoint_left.1 (hdisj_all E hEP) hv hv
    have hinsS : insert E 𝒬 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_powerset]
      refine ⟨Finset.insert_subset hE h𝒬sub, ?_⟩
      intro A hA B hB hne
      rcases Finset.mem_insert.1 hA with rfl | hA'
      · rcases Finset.mem_insert.1 hB with rfl | hB'
        · exact absurd rfl hne
        · exact hdisj_all B hB'
      · rcases Finset.mem_insert.1 hB with rfl | hB'
        · exact (hdisj_all A hA').symm
        · exact hpair hA' hB' hne
    have hle := hmax (insert E 𝒬) hinsS
    rw [Finset.card_insert_of_notMem hEnot] at hle
    omega
  calc ℱ.card
      ≤ (𝒬.biUnion fun P => P.biUnion fun v => ℱ.filter (fun E => v ∈ E)).card :=
        Finset.card_le_card hcov
    _ ≤ ∑ P ∈ 𝒬, (P.biUnion fun v => ℱ.filter (fun E => v ∈ E)).card :=
        Finset.card_biUnion_le
    _ ≤ ∑ P ∈ 𝒬, ∑ v ∈ P, (ℱ.filter (fun E => v ∈ E)).card :=
        Finset.sum_le_sum fun P _ => Finset.card_biUnion_le
    _ ≤ ∑ P ∈ 𝒬, ∑ _v ∈ P, Δ₀ :=
        Finset.sum_le_sum fun P _ => Finset.sum_le_sum fun v _ =>
          (vertexDeg_le_maxDeg ℱ v).trans hdeg
    _ = ∑ P ∈ 𝒬, P.card * Δ₀ := by
        refine Finset.sum_congr rfl fun P _ => ?_
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ ∑ _P ∈ 𝒬, r₀ * Δ₀ :=
        Finset.sum_le_sum fun P hP => Nat.mul_le_mul_right Δ₀ (hbound P (h𝒬sub hP))
    _ = 𝒬.card * (r₀ * Δ₀) := by
        rw [Finset.sum_const, smul_eq_mul]

private lemma negLogIndep_ge_of_local_packing
    {V : Finset α} {ℱ : Finset (Finset α)} {r₀ Δ₀ : ℕ} {ρ₀ : ℝ}
    (hℱ : IsHypergraphOn V ℱ)
    (hbound : ∀ E ∈ ℱ, E.card ≤ r₀) (hΔ₀ : 1 ≤ Δ₀) (hdeg : maxDeg ℱ ≤ Δ₀)
    (hρ0 : 1 / (2 * (Δ₀ : ℝ)) ≤ ρ₀) (hρ1 : ρ₀ < 1) :
    ((ℱ.card : ℝ) / ((r₀ : ℝ) * (Δ₀ : ℝ))) * (1 / (2 * (Δ₀ : ℝ))) ^ r₀ ≤
      negLogIndep V ℱ ρ₀ := by
  have hΔpos : (0 : ℝ) < (Δ₀ : ℝ) := by exact_mod_cast (by omega : 0 < Δ₀)
  have hρpos : 0 < ρ₀ := lt_of_lt_of_le (by positivity) hρ0
  rcases exists_maximal_packing_card_ge hℱ hbound hdeg with ⟨𝒬, h𝒬sub, hpair, hcard⟩
  have h𝒬 : IsHypergraphOn V 𝒬 := isHypergraphOn_subset h𝒬sub hℱ
  have hindep_le : indepProb V ℱ ρ₀ ≤ Real.exp (-((𝒬.card : ℝ) * ρ₀ ^ r₀)) := by
    calc indepProb V ℱ ρ₀
        ≤ indepProb V 𝒬 ρ₀ :=
          Finset.sum_le_sum_of_subset_of_nonneg (indepSets_subset_of_hypergraph_subset h𝒬sub)
            (fun Y _ _ => bernProb_nonneg V hρpos.le hρ1.le Y)
      _ = ∏ P ∈ 𝒬, (1 - ρ₀ ^ P.card) := indepProb_pairwise_disjoint h𝒬 hpair
      _ ≤ ∏ _P ∈ 𝒬, Real.exp (-(ρ₀ ^ r₀)) := by
          have hstep : ∀ (S : Finset (Finset α)), (∀ P ∈ S, P.card ≤ r₀) →
              ∏ P ∈ S, (1 - ρ₀ ^ P.card) ≤ ∏ _P ∈ S, Real.exp (-(ρ₀ ^ r₀)) := by
            intro S
            induction S using Finset.induction_on with
            | empty => intro _; simp
            | @insert P S' hPnot ih =>
              intro hS
              rw [Finset.prod_insert hPnot, Finset.prod_insert hPnot]
              have hP0 : 0 ≤ 1 - ρ₀ ^ P.card := by
                have hlt : ρ₀ ^ P.card ≤ 1 := pow_le_one₀ hρpos.le hρ1.le
                linarith
              have hPle : 1 - ρ₀ ^ P.card ≤ Real.exp (-(ρ₀ ^ r₀)) := by
                have hpow : ρ₀ ^ r₀ ≤ ρ₀ ^ P.card :=
                  pow_le_pow_of_le_one hρpos.le hρ1.le (hS P (Finset.mem_insert_self P S'))
                have hexp := Real.add_one_le_exp (-(ρ₀ ^ r₀))
                linarith
              have hS'0 : 0 ≤ ∏ Q ∈ S', (1 - ρ₀ ^ Q.card) :=
                Finset.prod_nonneg fun Q _ => by
                  have hlt : ρ₀ ^ Q.card ≤ 1 := pow_le_one₀ hρpos.le hρ1.le
                  linarith
              exact mul_le_mul hPle
                (ih fun Q hQ => hS Q (Finset.mem_insert_of_mem hQ))
                hS'0 (Real.exp_pos _).le
          exact hstep 𝒬 fun P hP => hbound P (h𝒬sub hP)
      _ = (Real.exp (-(ρ₀ ^ r₀))) ^ 𝒬.card := Finset.prod_const _
      _ = Real.exp (-((𝒬.card : ℝ) * ρ₀ ^ r₀)) := by
          rw [← Real.exp_nat_mul]; congr 1; ring
  have hMge : (𝒬.card : ℝ) * ρ₀ ^ r₀ ≤ negLogIndep V ℱ ρ₀ := by
    unfold negLogIndep
    have hlog := Real.log_le_log (indepProb_pos hℱ hρpos hρ1) hindep_le
    rw [Real.log_exp] at hlog
    linarith
  by_cases hr0 : r₀ = 0
  · subst hr0
    simp only [Nat.cast_zero, zero_mul, div_zero, zero_mul]
    exact negLogIndep_nonneg hℱ hρpos hρ1
  · have hrpos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hr0
    have hPcard_ge : (ℱ.card : ℝ) / ((r₀ : ℝ) * (Δ₀ : ℝ)) ≤ (𝒬.card : ℝ) := by
      rw [div_le_iff₀ (mul_pos hrpos hΔpos)]
      exact_mod_cast hcard
    have hpow_ge : (1 / (2 * (Δ₀ : ℝ))) ^ r₀ ≤ ρ₀ ^ r₀ :=
      pow_le_pow_left₀ (by positivity) hρ0 r₀
    calc ((ℱ.card : ℝ) / ((r₀ : ℝ) * (Δ₀ : ℝ))) * (1 / (2 * (Δ₀ : ℝ))) ^ r₀
        ≤ (𝒬.card : ℝ) * ρ₀ ^ r₀ :=
          mul_le_mul hPcard_ge hpow_ge (by positivity) (Nat.cast_nonneg _)
      _ ≤ negLogIndep V ℱ ρ₀ := hMge

/-! ## Section 5: Modular Assembly & Main Theorem (Proposition 4.3(b)) -/

/-- Per-step switching bound for `PassSpec` in the local-degree regime (Section 4.2, Prop 4.3(b)). -/
private lemma local_switching_step_bound
    (P : PassSpec α) {r₀ : ℕ} {X₀ K_floor C_scale : ℝ}
    (hk_eq : P.k = kSeq r₀)
    (hc_eq : P.c = Real.exp (-7 / 2 : ℝ))
    (hσ_eq : P.σ = 2 / 3)
    (hΔ_pos : (0 : ℝ) < (P.Δ₀ : ℝ))
    (hX₀_pos : 0 < X₀)
    (hX₀_log_Δ : Real.log (Real.exp 1 * (P.Δ₀ : ℝ)) ≤ X₀)
    (hC : 1 ≤ C_scale)
    (hL_ge : 1800 * C_scale * X₀ ≤ P.ρ₀ / P.q)
    (hKfloor_ge : 12 * X₀ ≤ K_floor)
    (hT_le : (P.T : ℝ) ≤ 6 * X₀)
    (hsT : P.s ≤ P.T)
    (hk_gt_Kfloor : ∀ i < P.s, K_floor < (P.k i : ℝ))
    (hk_ge_142 : ∀ i < P.s, 142 ≤ P.k i)
    (hsw : (1e-12 : ℝ) / C_scale ≤ P.d_sw)
    {t : ℕ} (ht : t < P.T) {st : TreeState α} (hst : st.Valid P) :
    ∑ i ∈ Finset.range P.s,
      ∑ A ∈ indepSets st.V st.ℋ,
        thinLaw st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) A *
          coverWeight P.q
            (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1))
              (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) P.c A) ≤
      (P.d_sw / (P.T : ℝ)) * P.q *
        expectedBlocked st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t) := by
  set ρ_t := linDensity P.ρ₀ P.σ P.T t
  set γ_tp1 := linGamma P.σ P.T (t + 1)
  have hρt0 : 0 < ρ_t := linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 ht.le
  have hρt1 : ρ_t < 1 := linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 ht.le
  have hγ0 : 0 < γ_tp1 := linGamma_pos P.hσ0 P.hσ1 P.hT1 (by omega) (by omega)
  have hγ1 : γ_tp1 < 1 := linGamma_lt_one P.hσ0 P.hσ1 P.hT1 (by omega) (by omega)
  have hc1 : P.c < 1 := by rw [hc_eq]; exact Real.exp_lt_one_iff.2 (by norm_num)
  have hB_nonneg : 0 ≤ expectedBlocked st.V st.ℋ ρ_t :=
    expectedBlocked_nonneg hst.2.1.1 hρt0 hρt1
  have h1γρ : 0 < 1 - γ_tp1 * ρ_t := by nlinarith only [hγ0, hγ1, hρt0, hρt1]
  have hTpos : (0 : ℝ) < (P.T : ℝ) := by exact_mod_cast (by have := P.hT1; omega : 0 < P.T)
  have hspos : (0 : ℝ) < (P.s : ℝ) := by exact_mod_cast (by have := P.hs1; omega : 0 < P.s)
  have hCpos : 0 < C_scale := by linarith only [hC]
  have hR_ge : Real.exp (1104 / 1000 : ℝ) * C_scale ≤
      P.c * γ_tp1 * (ρ_t / P.q) / (1 - γ_tp1 * ρ_t) := by
    have hrat := linGamma_ratio_gt P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 ht
    have h1 : P.c * (((1 - P.σ) / (P.T : ℝ)) * (P.ρ₀ / P.q)) <
        P.c * γ_tp1 * (ρ_t / P.q) / (1 - γ_tp1 * ρ_t) := by
      have hmul := mul_lt_mul_of_pos_left hrat (div_pos P.hc0 P.hq0)
      have hlhs : (P.c / P.q) * ((1 - P.σ) / (P.T : ℝ) * P.ρ₀) =
          P.c * (((1 - P.σ) / (P.T : ℝ)) * (P.ρ₀ / P.q)) := by ring
      have hrhs : (P.c / P.q) * (γ_tp1 * ρ_t / (1 - γ_tp1 * ρ_t)) =
          P.c * γ_tp1 * (ρ_t / P.q) / (1 - γ_tp1 * ρ_t) := by ring
      linarith only [hmul, hlhs, hrhs]
    have h2 : (100 * Real.exp (-7 / 2 : ℝ)) * C_scale ≤
        P.c * (((1 - P.σ) / (P.T : ℝ)) * (P.ρ₀ / P.q)) := by
      have hinv : 1 / (6 * X₀) ≤ 1 / (P.T : ℝ) := one_div_le_one_div_of_le hTpos hT_le
      have hdiv_le : (1 / 3 : ℝ) / (6 * X₀) ≤ (1 / 3 : ℝ) / (P.T : ℝ) := by
        rw [div_eq_mul_inv, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left (by simpa [one_div] using hinv) (by norm_num)
      have hstep : (1 / 3 : ℝ) / (6 * X₀) * (1800 * C_scale * X₀) ≤
          ((1 - P.σ) / (P.T : ℝ)) * (P.ρ₀ / P.q) := by
        rw [hσ_eq, show (1 : ℝ) - 2 / 3 = 1 / 3 by norm_num]
        exact mul_le_mul hdiv_le hL_ge (by positivity) (by positivity)
      have hsimp : (1 / 3 : ℝ) / (6 * X₀) * (1800 * C_scale * X₀) = 100 * C_scale := by
        field_simp [hX₀_pos.ne']; ring
      have hmul := mul_le_mul_of_nonneg_left (hsimp ▸ hstep) P.hc0.le
      rw [hc_eq] at hmul ⊢
      linarith only [hmul]
    have h3 : Real.exp (1104 / 1000 : ℝ) * C_scale ≤ (100 * Real.exp (-7 / 2 : ℝ)) * C_scale :=
      mul_le_mul_of_nonneg_right exp_1104_div_1000_le hCpos.le
    linarith only [h1, h2, h3]
  have hRinv_le : (1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q)) ≤
      Real.exp (-(1104 / 1000 : ℝ)) * C_scale⁻¹ := by
    have hEpos : 0 < Real.exp (1104 / 1000 : ℝ) * C_scale := mul_pos (Real.exp_pos _) hCpos
    have hinv := inv_anti₀ hEpos hR_ge
    rw [inv_div] at hinv
    have hrhs : (Real.exp (1104 / 1000 : ℝ) * C_scale)⁻¹ =
        Real.exp (-(1104 / 1000 : ℝ)) * C_scale⁻¹ := by
      rw [mul_inv, Real.exp_neg]
    linarith only [hinv, hrhs]
  have hbucket : ∀ i ∈ Finset.range P.s,
      ∑ A ∈ indepSets st.V st.ℋ,
        thinLaw st.V st.ℋ ρ_t γ_tp1 A *
          coverWeight P.q
            (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A) ≤
        ((1e-12 : ℝ) / ((P.T : ℝ) * (P.s : ℝ) * C_scale)) * P.q *
          expectedBlocked st.V st.ℋ ρ_t := by
    intro i hi
    have hi_lt : i < P.s := Finset.mem_range.1 hi
    set 𝒢i := bucketEdges P st.𝒢 i
    set ki := P.k i
    set kn := P.k (i + 1)
    have hki_ge : 142 ≤ ki := hk_ge_142 i hi_lt
    have hkn_eq : kn = (4 * ki) / 5 := by simp only [kn, ki, hk_eq, kSeq]
    have hkn_ge : 1 ≤ kn := by omega
    have hkn_lt : kn < ki := P.hk_dec i hi_lt
    have h𝒢i_sub : 𝒢i ⊆ st.ℋ := (Finset.filter_subset _ _).trans hst.2.2.1
    have h𝒢i_rank : ∀ E ∈ 𝒢i, E.card ≤ ki := fun E hE => (bucketEdges_card_bounds P st.𝒢 hi_lt hE).2
    have h𝒢i_deg : (maxDeg 𝒢i : ℝ) ≤ Real.exp ((1 / 12 : ℝ) * (ki : ℝ)) := by
      have h1 : maxDeg 𝒢i ≤ P.Δ₀ := (maxDeg_mono (Finset.filter_subset _ _)).trans hst.2.2.2.2.1
      have h2 : (maxDeg 𝒢i : ℝ) ≤ (P.Δ₀ : ℝ) := by exact_mod_cast h1
      have h3 : (P.Δ₀ : ℝ) ≤ Real.exp X₀ := by
        have he : (P.Δ₀ : ℝ) ≤ Real.exp 1 * (P.Δ₀ : ℝ) := by
          have : (1 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_d9']
          nlinarith only [this, hΔ_pos]
        have h4 : Real.exp 1 * (P.Δ₀ : ℝ) ≤ Real.exp X₀ := by
          rw [← Real.log_le_iff_le_exp (mul_pos (Real.exp_pos 1) hΔ_pos)]
          exact hX₀_log_Δ
        linarith only [he, h4]
      have h4 : X₀ ≤ (1 / 12 : ℝ) * (ki : ℝ) := by
        have hgt := hk_gt_Kfloor i hi_lt
        linarith only [hKfloor_ge, hgt]
      exact h2.trans (h3.trans (Real.exp_le_exp.2 h4))
    have hrew : ∑ A ∈ indepSets st.V st.ℋ,
        thinLaw st.V st.ℋ ρ_t γ_tp1 A *
          coverWeight P.q (cCliff st.V st.ℋ 𝒢i kn ρ_t γ_tp1 P.c A) =
        ∑ j ∈ Finset.range (ki - kn),
          ∑ A ∈ indepSets st.V st.ℋ,
            thinLaw st.V st.ℋ ρ_t γ_tp1 A *
              coverWeight P.q
                ((cCliff st.V st.ℋ 𝒢i kn ρ_t γ_tp1 P.c A).filter fun I => I.card = ki - j) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A _ => ?_
      rw [coverWeight_cCliff_eq_sum h𝒢i_rank, Finset.mul_sum]
    rw [hrew]
    have hkn_low : (794 / 1000 : ℝ) * (ki : ℝ) ≤ (kn : ℝ) := by
      rw [hkn_eq]; exact kSeq_lower_bound hki_ge
    have hj_term : ∀ j ∈ Finset.range (ki - kn),
        ∑ A ∈ indepSets st.V st.ℋ,
          thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            coverWeight P.q
              ((cCliff st.V st.ℋ 𝒢i kn ρ_t γ_tp1 P.c A).filter fun I => I.card = ki - j) ≤
        ((11 / 10 : ℝ) * C_scale⁻¹ * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ))) *
          P.q * expectedBlocked st.V st.ℋ ρ_t := by
      intro j hj
      have hj_lt : j < ki - kn := Finset.mem_range.1 hj
      have hj_le : j ≤ ki - kn - 1 := by omega
      have h5j : 5 * j ≤ ki - 1 := by omega
      have huni := unified_cliff_switching_bound hst.2.1 h𝒢i_sub h𝒢i_rank hkn_ge hkn_lt hj_le
        hρt0 hρt1 hγ0 hγ1 P.hc0 hc1 P.hq0
      have hmin : min (binomLe st.V.card j : ℝ) ((maxDeg 𝒢i : ℝ) * (binomLe (ki - 1) j : ℝ)) ≤
          (maxDeg 𝒢i : ℝ) * (binomLe (ki - 1) j : ℝ) := min_le_right _ _
      have hbinom : (binomLe (ki - 1) j : ℝ) ≤ Real.exp ((501 / 1000 : ℝ) * (ki : ℝ)) :=
        binomLe_k_diff_le_exp h5j
      have hpow_ge1 : 1 ≤ ki - j - 1 := by omega
      have hpow_kn : kn ≤ ki - j - 1 := by omega
      have hRinv_nonneg : 0 ≤ (1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q)) :=
        div_nonneg h1γρ.le (mul_pos (mul_pos P.hc0 hγ0) (div_pos hρt0 P.hq0)).le
      have hRpow : ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (ki - j - 1) ≤
          C_scale⁻¹ * Real.exp (-(1104 / 1000 : ℝ) * ((794 / 1000 : ℝ) * (ki : ℝ))) := by
        have h1 : ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (ki - j - 1) ≤
            (Real.exp (-(1104 / 1000 : ℝ)) * C_scale⁻¹) ^ (ki - j - 1) :=
          pow_le_pow_left₀ hRinv_nonneg hRinv_le _
        rw [mul_pow, ← Real.exp_nat_mul] at h1
        have hCinv_pow : (C_scale⁻¹) ^ (ki - j - 1) ≤ C_scale⁻¹ := by
          have hCinv_le1 : C_scale⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
          calc (C_scale⁻¹) ^ (ki - j - 1)
              ≤ (C_scale⁻¹) ^ 1 := pow_le_pow_of_le_one (by positivity) hCinv_le1 hpow_ge1
            _ = C_scale⁻¹ := pow_one _
        have hexp_le : Real.exp (((ki - j - 1 : ℕ) : ℝ) * -(1104 / 1000 : ℝ)) ≤
            Real.exp (-(1104 / 1000 : ℝ) * ((794 / 1000 : ℝ) * (ki : ℝ))) := by
          apply Real.exp_le_exp.2
          have hkn_le_real : (kn : ℝ) ≤ ((ki - j - 1 : ℕ) : ℝ) := by exact_mod_cast hpow_kn
          linarith only [hkn_le_real, hkn_low]
        calc ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (ki - j - 1)
            ≤ Real.exp (((ki - j - 1 : ℕ) : ℝ) * -(1104 / 1000 : ℝ)) * (C_scale⁻¹) ^ (ki - j - 1) := h1
          _ ≤ Real.exp (-(1104 / 1000 : ℝ) * ((794 / 1000 : ℝ) * (ki : ℝ))) * C_scale⁻¹ :=
              mul_le_mul hexp_le hCinv_pow (by positivity) (Real.exp_pos _).le
          _ = C_scale⁻¹ * Real.exp (-(1104 / 1000 : ℝ) * ((794 / 1000 : ℝ) * (ki : ℝ))) := mul_comm _ _
      have hcoef : (1 / (1 - P.c)) *
          min (binomLe st.V.card j : ℝ) ((maxDeg 𝒢i : ℝ) * (binomLe (ki - 1) j : ℝ)) *
          ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (ki - j - 1) ≤
          (11 / 10 : ℝ) * C_scale⁻¹ * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ)) := by
        have hprod : (maxDeg 𝒢i : ℝ) * (binomLe (ki - 1) j : ℝ) *
            ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (ki - j - 1) ≤
            C_scale⁻¹ * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ)) := by
          calc (maxDeg 𝒢i : ℝ) * (binomLe (ki - 1) j : ℝ) *
                ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (ki - j - 1)
              ≤ (Real.exp ((1 / 12 : ℝ) * (ki : ℝ)) * Real.exp ((501 / 1000 : ℝ) * (ki : ℝ))) *
                  (C_scale⁻¹ * Real.exp (-(1104 / 1000 : ℝ) * ((794 / 1000 : ℝ) * (ki : ℝ)))) := by
                refine mul_le_mul
                  (mul_le_mul h𝒢i_deg hbinom (Nat.cast_nonneg _) (Real.exp_pos _).le)
                  hRpow (pow_nonneg hRinv_nonneg _)
                  (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
            _ = C_scale⁻¹ * Real.exp (((1 / 12 : ℝ) + 501 / 1000 -
                  (1104 / 1000) * (794 / 1000)) * (ki : ℝ)) := by
                rw [← Real.exp_add, mul_left_comm, ← Real.exp_add]
                congr 2; ring
            _ ≤ C_scale⁻¹ * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ)) := by
                refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) (by positivity)
                have hki_nonneg : (0 : ℝ) ≤ (ki : ℝ) := Nat.cast_nonneg _
                linarith only [hki_nonneg]
        have h1c : (1 : ℝ) / (1 - P.c) ≤ 11 / 10 := by rw [hc_eq]; exact inv_one_sub_exp_neg7div2_le
        have h1c_pos : 0 ≤ (1 : ℝ) / (1 - P.c) := div_nonneg zero_le_one (sub_pos.2 hc1).le
        calc (1 / (1 - P.c)) *
              min (binomLe st.V.card j : ℝ) ((maxDeg 𝒢i : ℝ) * (binomLe (ki - 1) j : ℝ)) *
              ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (ki - j - 1)
            ≤ (1 / (1 - P.c)) * ((maxDeg 𝒢i : ℝ) * (binomLe (ki - 1) j : ℝ)) *
                ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (ki - j - 1) := by
              gcongr
          _ = (1 / (1 - P.c)) * ((maxDeg 𝒢i : ℝ) * (binomLe (ki - 1) j : ℝ) *
                ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (ki - j - 1)) := by ring
          _ ≤ (11 / 10 : ℝ) * (C_scale⁻¹ * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ))) :=
              mul_le_mul h1c hprod
                (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
                  (pow_nonneg hRinv_nonneg _)) (by norm_num)
          _ = (11 / 10 : ℝ) * C_scale⁻¹ * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ)) := by ring
      calc ∑ A ∈ indepSets st.V st.ℋ,
            thinLaw st.V st.ℋ ρ_t γ_tp1 A *
              coverWeight P.q
                ((cCliff st.V st.ℋ 𝒢i kn ρ_t γ_tp1 P.c A).filter fun I => I.card = ki - j)
          ≤ (1 / (1 - P.c)) *
              min (binomLe st.V.card j : ℝ) ((maxDeg 𝒢i : ℝ) * (binomLe (ki - 1) j : ℝ)) *
              ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (ki - j - 1) * P.q *
              expectedBlocked st.V st.ℋ ρ_t := huni
        _ ≤ ((11 / 10 : ℝ) * C_scale⁻¹ * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ))) *
              P.q * expectedBlocked st.V st.ℋ ρ_t := by
            have hq0 := P.hq0
            gcongr
    calc ∑ j ∈ Finset.range (ki - kn),
          ∑ A ∈ indepSets st.V st.ℋ,
            thinLaw st.V st.ℋ ρ_t γ_tp1 A *
              coverWeight P.q
                ((cCliff st.V st.ℋ 𝒢i kn ρ_t γ_tp1 P.c A).filter fun I => I.card = ki - j)
        ≤ ∑ _j ∈ Finset.range (ki - kn),
            ((11 / 10 : ℝ) * C_scale⁻¹ * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ))) *
              P.q * expectedBlocked st.V st.ℋ ρ_t := Finset.sum_le_sum hj_term
      _ = ((ki - kn : ℕ) : ℝ) *
            ((11 / 10 : ℝ) * C_scale⁻¹ * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ))) *
            P.q * expectedBlocked st.V st.ℋ ρ_t := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ ((1e-12 : ℝ) / ((P.T : ℝ) * (P.s : ℝ) * C_scale)) * P.q *
            expectedBlocked st.V st.ℋ ρ_t := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ P.hq0.le) hB_nonneg
          rw [le_div_iff₀ (mul_pos (mul_pos hTpos hspos) hCpos)]
          have hT_half : (P.T : ℝ) ≤ (1 / 2 : ℝ) * (ki : ℝ) := by
            have hgt := hk_gt_Kfloor i hi_lt
            linarith only [hT_le, hKfloor_ge, hgt]
          have hs_half : (P.s : ℝ) ≤ (1 / 2 : ℝ) * (ki : ℝ) := by
            have hle : (P.s : ℝ) ≤ (P.T : ℝ) := by exact_mod_cast hsT
            linarith only [hle, hT_half]
          have hdiff_le : ((ki - kn : ℕ) : ℝ) ≤ (21 / 100 : ℝ) * (ki : ℝ) := by
            have hcast : ((ki - kn : ℕ) : ℝ) = (ki : ℝ) - (kn : ℝ) := Nat.cast_sub hkn_lt.le
            linarith only [hkn_low, hcast]
          have hki_real : (142 : ℝ) ≤ (ki : ℝ) := by exact_mod_cast hki_ge
          have hprod_le : ((ki - kn : ℕ) : ℝ) * (11 / 10 : ℝ) * ((P.T : ℝ) * (P.s : ℝ)) ≤
              (6 / 100 : ℝ) * (ki : ℝ) ^ 3 := by
            have h1 : (P.T : ℝ) * (P.s : ℝ) ≤ ((1 / 2 : ℝ) * (ki : ℝ)) * ((1 / 2 : ℝ) * (ki : ℝ)) :=
              mul_le_mul hT_half hs_half hspos.le (by positivity)
            have h2 : ((ki - kn : ℕ) : ℝ) * (11 / 10 : ℝ) ≤
                (21 / 100 : ℝ) * (ki : ℝ) * (11 / 10 : ℝ) :=
              mul_le_mul_of_nonneg_right hdiff_le (by norm_num)
            have h3 := mul_le_mul h2 h1 (mul_nonneg hTpos.le hspos.le) (by positivity)
            have hki3_nonneg : (0 : ℝ) ≤ (ki : ℝ) ^ 3 := pow_nonneg (Nat.cast_nonneg _) 3
            have hring : (21 / 100 : ℝ) * (ki : ℝ) * (11 / 10 : ℝ) *
                ((1 / 2 : ℝ) * (ki : ℝ) * ((1 / 2 : ℝ) * (ki : ℝ))) =
                (231 / 4000 : ℝ) * (ki : ℝ) ^ 3 := by ring
            linarith only [h3, hring, hki3_nonneg]
          have hcancel : ((ki - kn : ℕ) : ℝ) *
              ((11 / 10 : ℝ) * C_scale⁻¹ * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ))) *
              ((P.T : ℝ) * (P.s : ℝ) * C_scale) =
              (((ki - kn : ℕ) : ℝ) * (11 / 10 : ℝ) * ((P.T : ℝ) * (P.s : ℝ))) *
                Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ)) := by
            field_simp [hCpos.ne']
          rw [hcancel]
          calc (((ki - kn : ℕ) : ℝ) * (11 / 10 : ℝ) * ((P.T : ℝ) * (P.s : ℝ))) *
                Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ))
              ≤ ((6 / 100 : ℝ) * (ki : ℝ) ^ 3) * Real.exp (-(292 / 1000 : ℝ) * (ki : ℝ)) :=
                mul_le_mul_of_nonneg_right hprod_le (Real.exp_pos _).le
            _ ≤ (1e-12 : ℝ) := cube_mul_exp_switching_le hki_real
  calc ∑ i ∈ Finset.range P.s,
        ∑ A ∈ indepSets st.V st.ℋ,
          thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            coverWeight P.q
              (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)
      ≤ ∑ _i ∈ Finset.range P.s,
          ((1e-12 : ℝ) / ((P.T : ℝ) * (P.s : ℝ) * C_scale)) * P.q *
            expectedBlocked st.V st.ℋ ρ_t := Finset.sum_le_sum hbucket
    _ = ((1e-12 : ℝ) / C_scale / (P.T : ℝ)) * P.q * expectedBlocked st.V st.ℋ ρ_t := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        field_simp [hspos.ne', hTpos.ne', hCpos.ne']
    _ ≤ (P.d_sw / (P.T : ℝ)) * P.q * expectedBlocked st.V st.ℋ ρ_t := by
        have hq0 := P.hq0
        gcongr

/-- Step 4 stall-tail bound on `stepUnresolved P 0 st₀` in the local-degree regime. -/
private lemma local_unresolved_bound
    (P : PassSpec α) {r₀ T_extra : ℕ} {K_floor E_eff P_tail : ℝ}
    (hk_eq : P.k = kSeq r₀)
    (hc_eq : P.c = Real.exp (-7 / 2 : ℝ))
    (hβ_eq : P.β = Real.exp (-5 / 2 : ℝ))
    (hT_eq : P.T = P.s + T_extra)
    (hTextra_eq : T_extra = Nat.ceil ((E_eff + P_tail) / ((1 / 8 : ℝ) * K_floor)))
    (hKfloor_gt : 141 < K_floor)
    (hT_lt_Kfloor : (P.T : ℝ) < K_floor)
    (hk_gt_Kfloor : ∀ i < P.s, K_floor < (P.k i : ℝ))
    (hk_ge_142 : ∀ i < P.s, 142 ≤ P.k i)
    {st₀ : TreeState α} (hst₀ : st₀.Valid P) :
    stepUnresolved P 0 st₀ ≤ 2 * (P.M₀ : ℝ) * Real.exp (-E_eff - P_tail) := by
  set w_c : ℝ := (1 / 8 : ℝ) * K_floor
  set ε_step : ℝ := Real.exp (-((1 / 8 : ℝ) * K_floor))
  have hsT : P.s ≤ P.T := by omega
  have hKfloor_pos : 0 < K_floor := by linarith only [hKfloor_gt]
  have hstall : ∀ r < P.s,
      Real.exp w_c *
        ((binomLe (P.k r) (P.k r - P.k (r + 1)) : ℝ) * (P.c / P.β) ^ P.k (r + 1)) ≤ ε_step := by
    intro r hr
    have hkr_ge : 142 ≤ P.k r := hk_ge_142 r hr
    have hkn_eq : P.k (r + 1) = (4 * P.k r) / 5 := by simp only [hk_eq, kSeq]
    have hbinom : (binomLe (P.k r) (P.k r - P.k (r + 1)) : ℝ) ≤
        Real.exp ((511 / 1000 : ℝ) * (P.k r : ℝ)) := by
      rw [hkn_eq]; exact binomLe_full_diff_le_exp hkr_ge
    have hcβ_eq : (P.c / P.β) ^ P.k (r + 1) = Real.exp (-(P.k (r + 1) : ℝ)) := by
      have hdiv : P.c / P.β = Real.exp (-1 : ℝ) := by
        rw [hc_eq, hβ_eq, ← Real.exp_sub]; congr 1; norm_num
      rw [hdiv, ← Real.exp_nat_mul]
      congr 1; ring
    have hkn_low : (794 / 1000 : ℝ) * (P.k r : ℝ) ≤ (P.k (r + 1) : ℝ) := by
      rw [hkn_eq]; exact kSeq_lower_bound hkr_ge
    have hkr_gt : K_floor < (P.k r : ℝ) := hk_gt_Kfloor r hr
    rw [hcβ_eq]
    calc Real.exp w_c * ((binomLe (P.k r) (P.k r - P.k (r + 1)) : ℝ) * Real.exp (-(P.k (r + 1) : ℝ)))
        ≤ Real.exp w_c * (Real.exp ((511 / 1000 : ℝ) * (P.k r : ℝ)) * Real.exp (-(P.k (r + 1) : ℝ))) := by
          gcongr
      _ = Real.exp (w_c + (511 / 1000 : ℝ) * (P.k r : ℝ) - (P.k (r + 1) : ℝ)) := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-((1 / 8 : ℝ) * K_floor)) := by
          apply Real.exp_le_exp.2
          simp only [w_c]
          linarith only [hkn_low, hkr_gt]
  have hunres_raw := unresolved_le_of_min_stalls P w_c ε_step (by positivity)
    (Real.exp_pos _).le hsT hstall hst₀
  have hcard_le : ((largeEdges P st₀.𝒢).card : ℝ) ≤ (P.M₀ : ℝ) := by
    have h1 : (largeEdges P st₀.𝒢).card ≤ st₀.𝒢.card := Finset.card_le_card (Finset.filter_subset _ _)
    exact_mod_cast h1.trans hst₀.2.2.2.2.2
  have hstalls_ge : E_eff + P_tail ≤ ((P.T - (P.s - 1) : ℕ) : ℝ) * w_c := by
    have hsub_ge : T_extra ≤ P.T - (P.s - 1) := by have := P.hs1; omega
    have hceil : (E_eff + P_tail) / w_c ≤ (T_extra : ℝ) := by
      rw [hTextra_eq]; exact Nat.le_ceil _
    have h1 : (E_eff + P_tail) / w_c ≤ ((P.T - (P.s - 1) : ℕ) : ℝ) :=
      hceil.trans (by exact_mod_cast hsub_ge)
    rwa [div_le_iff₀ (by positivity : 0 < w_c)] at h1
  have hexp_tail : Real.exp (-(((P.T - (P.s - 1) : ℕ) : ℝ) * w_c)) ≤
      Real.exp (-E_eff - P_tail) :=
    Real.exp_le_exp.2 (by linarith only [hstalls_ge])
  have hexp_eps : Real.exp (ε_step * (P.T : ℝ)) ≤ 2 := by
    have h1 : ε_step * (P.T : ℝ) ≤ K_floor * Real.exp (-(1 / 8 : ℝ) * K_floor) := by
      have heq : ε_step = Real.exp (-(1 / 8 : ℝ) * K_floor) := by
        simp only [ε_step]; congr 1; ring
      rw [heq]
      have hmul := mul_le_mul_of_nonneg_left hT_lt_Kfloor.le (Real.exp_pos (-(1 / 8 : ℝ) * K_floor)).le
      linarith only [hmul]
    have h2 := mul_exp_neg_div_eight_le_log_two hKfloor_gt
    calc Real.exp (ε_step * (P.T : ℝ))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 (h1.trans h2)
      _ = 2 := Real.exp_log (by norm_num)
  calc stepUnresolved P 0 st₀
      ≤ ((largeEdges P st₀.𝒢).card : ℝ) *
          Real.exp (-(((P.T - (P.s - 1) : ℕ) : ℝ) * w_c)) *
          Real.exp (ε_step * (P.T : ℝ)) := hunres_raw
    _ ≤ (P.M₀ : ℝ) * Real.exp (-E_eff - P_tail) * 2 := by gcongr
    _ = 2 * (P.M₀ : ℝ) * Real.exp (-E_eff - P_tail) := by ring

/-- Final two-case split on `E_eff` converting the unresolved tail bound into Proposition 4.3(b). -/
private lemma local_close_cases
    {V : Finset α} {ℱ : Finset (Finset α)} {r₀ Δ₀ : ℕ} {ρ₀ q K_sr d_sw P_tail U₀ : ℝ}
    (hℱ : IsHypergraphOn V ℱ)
    (hr₀ : 2 ≤ r₀) (hbound : ∀ E ∈ ℱ, E.card ≤ r₀)
    (hΔ₀ : 1 ≤ Δ₀) (hdeg : maxDeg ℱ ≤ Δ₀)
    (hρ0 : 1 / (2 * (Δ₀ : ℝ)) ≤ ρ₀) (hρ1 : ρ₀ < 2 / 3) (hq : 0 < q) (hd0 : 0 < d_sw)
    (hcover : minCoverWeight V ℱ q ≤
      smallEdgeMult K_sr * q *
        ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) + q * U₀)
    (hU_le : U₀ ≤ 2 * ((max 2 ℱ.card : ℕ) : ℝ) *
      Real.exp (-min (Real.log ((max 2 ℱ.card : ℕ) : ℝ))
        ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ)) + Real.log ((r₀ : ℝ) * (Δ₀ : ℝ))) - P_tail)) :
    minCoverWeight V ℱ q ≤
      (smallEdgeMult K_sr + 2 * Real.exp (-P_tail) * Real.log 3) * q *
        ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
      (2 * Real.exp (-P_tail)) * q := by
  set M₀ : ℕ := max 2 ℱ.card
  set E_eff : ℝ := min (Real.log (M₀ : ℝ))
    ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ)) + Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)))
  have hΔ_pos : (0 : ℝ) < (Δ₀ : ℝ) := by exact_mod_cast (by omega : 0 < Δ₀)
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left 2 ℱ.card
  have hM₀_pos : (0 : ℝ) < (M₀ : ℝ) := by exact_mod_cast (by omega : 0 < M₀)
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le (by positivity) hρ0
  have hρ_lt1 : ρ₀ < 1 := by linarith only [hρ1]
  have hB0_nonneg : 0 ≤ expectedBlocked V ℱ ρ₀ := expectedBlocked_nonneg hℱ hρ_pos hρ_lt1
  have hD0_nonneg : 0 ≤ hcSlack V ℱ ρ₀ := hcSlack_nonneg hℱ hρ_pos hρ_lt1
  have hlog3_pos : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  by_cases hcase : Real.log (M₀ : ℝ) ≤
      (r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ)) + Real.log ((r₀ : ℝ) * (Δ₀ : ℝ))
  · have hE_eq : E_eff = Real.log (M₀ : ℝ) := min_eq_left hcase
    have hU_case1 : U₀ ≤ 2 * Real.exp (-P_tail) := by
      calc U₀
          ≤ 2 * (M₀ : ℝ) * Real.exp (-Real.log (M₀ : ℝ) - P_tail) := hE_eq ▸ hU_le
        _ = 2 * ((M₀ : ℝ) * Real.exp (-Real.log (M₀ : ℝ))) * Real.exp (-P_tail) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ = 2 * Real.exp (-P_tail) := by
            rw [Real.exp_neg, Real.exp_log hM₀_pos, mul_inv_cancel₀ hM₀_pos.ne', mul_one]
    have hextra_nonneg : 0 ≤ (2 * Real.exp (-P_tail) * Real.log 3) * q *
        ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) := by
      have h1 : 0 ≤ 1 + d_sw := by linarith only [hd0]
      have h2 : 0 ≤ expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀ := add_nonneg hB0_nonneg hD0_nonneg
      positivity
    have hstep := calc minCoverWeight V ℱ q
        ≤ smallEdgeMult K_sr * q *
            ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) + q * U₀ := hcover
      _ ≤ smallEdgeMult K_sr * q *
            ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
          q * (2 * Real.exp (-P_tail)) := by gcongr
    have hring : (smallEdgeMult K_sr + 2 * Real.exp (-P_tail) * Real.log 3) * q *
          ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
          (2 * Real.exp (-P_tail)) * q =
        smallEdgeMult K_sr * q * ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
          q * (2 * Real.exp (-P_tail)) +
          (2 * Real.exp (-P_tail) * Real.log 3) * q *
            ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) := by ring
    linarith only [hstep, hextra_nonneg, hring]
  · push Not at hcase
    have hE_eq : E_eff = (r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ)) + Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)) :=
      min_eq_right hcase.le
    have hM₀_eq : M₀ = ℱ.card := by
      have hlog2_lt : Real.log (2 : ℝ) < Real.log (M₀ : ℝ) := by
        have hΔ1 : (1 : ℝ) ≤ (Δ₀ : ℝ) := by exact_mod_cast hΔ₀
        have hr1 : (2 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hr₀
        have h1 : Real.log (2 : ℝ) ≤ Real.log (2 * (Δ₀ : ℝ)) :=
          Real.log_le_log (by norm_num) (by linarith only [hΔ1])
        have h2 : 0 ≤ Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)) :=
          Real.log_nonneg (by nlinarith only [hr1, hΔ1])
        have hlog2_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
        nlinarith only [h1, h2, hr1, hlog2_pos, hcase]
      have h2_lt : (2 : ℝ) < (M₀ : ℝ) := (Real.log_lt_log_iff (by norm_num) hM₀_pos).1 hlog2_lt
      have h2_lt_nat : 2 < M₀ := by exact_mod_cast h2_lt
      simp only [M₀] at h2_lt_nat ⊢
      omega
    have hpack := negLogIndep_ge_of_local_packing hℱ hbound hΔ₀ hdeg hρ0 hρ_lt1
    have hexp_E : (M₀ : ℝ) * Real.exp (-E_eff) =
        ((ℱ.card : ℝ) / ((r₀ : ℝ) * (Δ₀ : ℝ))) * (1 / (2 * (Δ₀ : ℝ))) ^ r₀ := by
      rw [hM₀_eq, hE_eq, neg_add, Real.exp_add, Real.exp_neg, Real.exp_neg,
        Real.exp_log (mul_pos hr₀_pos hΔ_pos), Real.exp_nat_mul, Real.exp_log (by positivity),
        one_div, inv_pow, div_eq_mul_inv]
      ring
    have hM_le_B : negLogIndep V ℱ ρ₀ ≤
        Real.log 3 * ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) := by
      have hKL := negLogIndep_le_neg_log_one_sub_mul_expectedBlocked hℱ hρ_pos hρ_lt1
      have hlog_le : -Real.log (1 - ρ₀) ≤ Real.log 3 := by
        have h13 : (1 / 3 : ℝ) < 1 - ρ₀ := by linarith only [hρ1]
        have hlog := Real.log_le_log (by norm_num) h13.le
        rw [one_div, Real.log_inv] at hlog
        linarith only [hlog]
      have hB_le : expectedBlocked V ℱ ρ₀ ≤
          (1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀) := by
        nlinarith only [hd0, hB0_nonneg, hD0_nonneg]
      calc negLogIndep V ℱ ρ₀
          ≤ (-Real.log (1 - ρ₀)) * expectedBlocked V ℱ ρ₀ := hKL
        _ ≤ Real.log 3 * expectedBlocked V ℱ ρ₀ := mul_le_mul_of_nonneg_right hlog_le hB0_nonneg
        _ ≤ Real.log 3 * ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) :=
            mul_le_mul_of_nonneg_left hB_le hlog3_pos
    have hU_case2 : U₀ ≤ (2 * Real.exp (-P_tail) * Real.log 3) *
        ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) := by
      calc U₀
          ≤ 2 * (M₀ : ℝ) * Real.exp (-E_eff - P_tail) := hU_le
        _ = 2 * Real.exp (-P_tail) * ((M₀ : ℝ) * Real.exp (-E_eff)) := by
            rw [sub_eq_add_neg, Real.exp_add]; ring
        _ ≤ 2 * Real.exp (-P_tail) * negLogIndep V ℱ ρ₀ := by
            rw [hexp_E]
            exact mul_le_mul_of_nonneg_left hpack (by positivity)
        _ ≤ 2 * Real.exp (-P_tail) *
              (Real.log 3 * ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀))) :=
            mul_le_mul_of_nonneg_left hM_le_B (by positivity)
        _ = (2 * Real.exp (-P_tail) * Real.log 3) *
              ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) := by ring
    have htail_nonneg : 0 ≤ (2 * Real.exp (-P_tail)) * q := by positivity
    have hstep := calc minCoverWeight V ℱ q
        ≤ smallEdgeMult K_sr * q *
            ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) + q * U₀ := hcover
      _ ≤ smallEdgeMult K_sr * q *
            ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
          q * ((2 * Real.exp (-P_tail) * Real.log 3) *
            ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀))) := by gcongr
    have hring : (smallEdgeMult K_sr + 2 * Real.exp (-P_tail) * Real.log 3) * q *
          ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
          (2 * Real.exp (-P_tail)) * q =
        smallEdgeMult K_sr * q * ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
          q * ((2 * Real.exp (-P_tail) * Real.log 3) *
            ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀))) +
          (2 * Real.exp (-P_tail)) * q := by ring
    linarith only [hstep, htail_nonneg, hring]

/-- Proposition 4.3(b) (Local-degree / edge-count regime, parameterized for Theorems 1.1(a)–(b)):
for an antichain $\mathcal{F}$ of rank $\le r_0$ ($r_0 \ge 47{,}035$), degree $\le \Delta_0$ ($\Delta_0 \ge 1$),
edge count $M_0 = \max(2, |\mathcal{F}|)$, and $\rho_0 \in [\frac{1}{2\Delta_0}, 2/3)$ with
$L = \rho_0 / q \ge 1{,}800 C_{\mathrm{scale}} X_0$, $K_{\mathrm{floor}} = \frac{2}{3 K_{\mathrm{sr}}} L \in [12 X_0, r_0)$,
$P_{\mathrm{tail}} \in [105, K_{\mathrm{floor}}]$, and $d_{\mathrm{sw}} \ge 10^{-12} / C_{\mathrm{scale}}$,
$$\tau_q(\mathcal{F}) \le \bigl(M(K_{\mathrm{sr}}) + 2 e^{-P_{\mathrm{tail}}} \ln 3\bigr) q
    (1 + d_{\mathrm{sw}})(B_{\rho_0}(\mathcal{F}) + \widetilde{D}(\mathcal{F}, \rho_0))
  + 2 e^{-P_{\mathrm{tail}}} q.$$ -/
theorem backward_local_bound
    {V : Finset α} {ℱ : Finset (Finset α)} {r₀ Δ₀ : ℕ} {ρ₀ q K_sr d_sw C_scale P_tail : ℝ}
    (hℱ : IsAntichainOn V ℱ)
    (hr₀ : 47035 ≤ r₀) (hbound : ∀ E ∈ ℱ, E.card ≤ r₀)
    (hΔ₀ : 1 ≤ Δ₀) (hdeg : maxDeg ℱ ≤ Δ₀)
    (hρ0 : 1 / (2 * (Δ₀ : ℝ)) ≤ ρ₀) (hρ1 : ρ₀ < 2 / 3) (hq : 0 < q)
    (hK : 30 ≤ K_sr) (hd0 : 0 < d_sw) (hd1 : d_sw ≤ 1 / 100)
    (hC : 1 ≤ C_scale) (hP : 105 ≤ P_tail)
    (hL : 1800 * C_scale *
      max (Real.log (Real.exp 1 * (r₀ : ℝ)))
        (max (Real.log (Real.exp 1 * (Δ₀ : ℝ)))
          (min (Real.sqrt (Real.log ((max 2 ℱ.card : ℕ) : ℝ)))
            (Real.sqrt ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ)))))) ≤ ρ₀ / q)
    (hKfloor : 12 *
      max (Real.log (Real.exp 1 * (r₀ : ℝ)))
        (max (Real.log (Real.exp 1 * (Δ₀ : ℝ)))
          (min (Real.sqrt (Real.log ((max 2 ℱ.card : ℕ) : ℝ)))
            (Real.sqrt ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ)))))) ≤
      ((2 / 3 : ℝ) / K_sr) * (ρ₀ / q))
    (hr_large : ((2 / 3 : ℝ) / K_sr) * (ρ₀ / q) < (r₀ : ℝ))
    (hP_ratio : P_tail ≤ ((2 / 3 : ℝ) / K_sr) * (ρ₀ / q))
    (hsw : (1e-12 : ℝ) / C_scale ≤ d_sw) :
    minCoverWeight V ℱ q ≤
      (smallEdgeMult K_sr + 2 * Real.exp (-P_tail) * Real.log 3) * q *
        ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
      (2 * Real.exp (-P_tail)) * q := by
  -- Step 1: Core quantities and basic numerical bounds.
  set M₀ : ℕ := max 2 ℱ.card
  set X₀ : ℝ :=
    max (Real.log (Real.exp 1 * (r₀ : ℝ)))
      (max (Real.log (Real.exp 1 * (Δ₀ : ℝ)))
        (min (Real.sqrt (Real.log (M₀ : ℝ)))
          (Real.sqrt ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ))))))
  set L : ℝ := ρ₀ / q
  set K_floor : ℝ := ((2 / 3 : ℝ) / K_sr) * L
  have hΔ_pos : (0 : ℝ) < (Δ₀ : ℝ) := by exact_mod_cast (by omega : 0 < Δ₀)
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (by omega : 0 < r₀)
  have hM₀_ge2 : 2 ≤ M₀ := le_max_left 2 ℱ.card
  have hρ_pos : 0 < ρ₀ := lt_of_lt_of_le (by positivity) hρ0
  have hρ_lt1 : ρ₀ < 1 := by linarith only [hρ1]
  have hX₀_log_r : Real.log (Real.exp 1 * (r₀ : ℝ)) ≤ X₀ := le_max_left _ _
  have hX₀_log_Δ : Real.log (Real.exp 1 * (Δ₀ : ℝ)) ≤ X₀ :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hX₀_sqrt : min (Real.sqrt (Real.log (M₀ : ℝ)))
      (Real.sqrt ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ)))) ≤ X₀ :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hX₀_gt : (47 / 4 : ℝ) < X₀ := lt_of_lt_of_le (log_e_mul_47035_gt hr₀) hX₀_log_r
  have hX₀_pos : 0 < X₀ := by linarith only [hX₀_gt]
  have hKfloor_gt : (141 : ℝ) < K_floor := by linarith only [hKfloor, hX₀_gt]
  have hKfloor_pos : 0 < K_floor := by linarith only [hKfloor_gt]
  have hq_lt1 : q < 1 := by
    have hL_gt1 : 1 < L := by nlinarith only [hL, hC, hX₀_gt]
    have hqρ : q < ρ₀ := by
      have h1 : 1 * q < (ρ₀ / q) * q := mul_lt_mul_of_pos_right hL_gt1 hq
      rwa [one_mul, div_mul_cancel₀ _ hq.ne'] at h1
    linarith only [hqρ, hρ_lt1]
  -- Step 2: Geometric rank sequence `kSeq r₀` and stopping time `s`.
  have h_ex : ∃ i, 1 ≤ i ∧ (kSeq r₀ i : ℝ) ≤ K_floor := exists_kSeq_le r₀ hKfloor_pos.le
  set s : ℕ := Nat.find h_ex
  have hs_spec : 1 ≤ s ∧ (kSeq r₀ s : ℝ) ≤ K_floor := Nat.find_spec h_ex
  have hs1 : 1 ≤ s := hs_spec.1
  have hks_le : (kSeq r₀ s : ℝ) ≤ K_floor := hs_spec.2
  have hk_gt_Kfloor : ∀ i < s, K_floor < (kSeq r₀ i : ℝ) := by
    intro i hi
    by_cases hi0 : i = 0
    · subst hi0; simpa [kSeq] using hr_large
    · have hnot := Nat.find_min h_ex hi
      push Not at hnot
      exact hnot (Nat.pos_of_ne_zero hi0)
  have hk_ge_142 : ∀ i < s, 142 ≤ kSeq r₀ i := by
    intro i hi
    have hgt : (141 : ℝ) < (kSeq r₀ i : ℝ) := lt_trans hKfloor_gt (hk_gt_Kfloor i hi)
    have hnat : 141 < kSeq r₀ i := by exact_mod_cast hgt
    omega
  have hks_ge_113 : 113 ≤ kSeq r₀ s := by
    have hpred : 142 ≤ kSeq r₀ (s - 1) := hk_ge_142 (s - 1) (by omega)
    have hstep : kSeq r₀ s = (4 * kSeq r₀ (s - 1)) / 5 := by
      have : s = (s - 1) + 1 := by omega
      conv_lhs => rw [this]
      rfl
    omega
  have hk_dec : ∀ i < s, kSeq r₀ (i + 1) < kSeq r₀ i := fun i hi =>
    kSeq_step_lt r₀ i (by have := hk_ge_142 i hi; omega)
  have hks_floor : K_sr * (kSeq r₀ s : ℝ) * q ≤ (2 / 3 : ℝ) * ρ₀ := by
    have hKpos : 0 < K_sr := by linarith only [hK]
    calc K_sr * (kSeq r₀ s : ℝ) * q
        ≤ K_sr * K_floor * q := by gcongr
      _ = (2 / 3 : ℝ) * ρ₀ := by
          simp only [K_floor, L]
          field_simp [hKpos.ne', hq.ne']
  have hs_sub1_bound : ((s - 1 : ℕ) : ℝ) < 5 * (X₀ - 5) := by
    have h1 : K_floor < (4 / 5 : ℝ) ^ (s - 1) * (r₀ : ℝ) :=
      lt_of_lt_of_le (hk_gt_Kfloor (s - 1) (by omega)) (kSeq_le_pow r₀ (s - 1))
    have hpow : (5 / 4 : ℝ) ^ (s - 1) < (r₀ : ℝ) / K_floor := by
      rw [lt_div_iff₀ hKfloor_pos]
      have hmul := mul_lt_mul_of_pos_left h1 (pow_pos (by norm_num : (0 : ℝ) < 5 / 4) (s - 1))
      have hcancel : (5 / 4 : ℝ) ^ (s - 1) * ((4 / 5 : ℝ) ^ (s - 1) * (r₀ : ℝ)) = (r₀ : ℝ) := by
        rw [← mul_assoc, ← mul_pow]; norm_num
      linarith only [hmul, hcancel]
    have hlog_pow : ((s - 1 : ℕ) : ℝ) * Real.log (5 / 4 : ℝ) <
        Real.log ((r₀ : ℝ) / K_floor) := by
      have h := Real.log_lt_log (pow_pos (by norm_num) (s - 1)) hpow
      rwa [Real.log_pow] at h
    have hlog54 : (1 / 5 : ℝ) ≤ Real.log (5 / 4 : ℝ) := by
      have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 5 / 4)
      norm_num at h; linarith only [h]
    have hlog_num : Real.log ((r₀ : ℝ) / K_floor) < X₀ - 5 := by
      rw [Real.log_div hr₀_pos.ne' hKfloor_pos.ne']
      have hlogr : Real.log (r₀ : ℝ) ≤ X₀ - 1 := by
        have hEq : Real.log (Real.exp 1 * (r₀ : ℝ)) = 1 + Real.log (r₀ : ℝ) := by
          rw [Real.log_mul (Real.exp_pos 1).ne' hr₀_pos.ne', Real.log_exp]
        linarith only [hEq, hX₀_log_r]
      have hlogK : (4 : ℝ) < Real.log K_floor := log_gt_four_of_gt_141 hKfloor_gt
      linarith only [hlogr, hlogK]
    have hmul : ((s - 1 : ℕ) : ℝ) * (1 / 5 : ℝ) ≤ ((s - 1 : ℕ) : ℝ) * Real.log (5 / 4 : ℝ) :=
      mul_le_mul_of_nonneg_left hlog54 (Nat.cast_nonneg _)
    linarith only [hmul, hlog_pow, hlog_num]
  -- Step 3: `E_eff`, `T_extra`, `T`, and `T ≤ 6 * X₀ < K_floor`.
  set E_eff : ℝ :=
    min (Real.log (M₀ : ℝ))
      ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ)) + Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)))
  have hE_eff_le : E_eff ≤ X₀ ^ 2 + 2 * X₀ := by
    have hlogM_nonneg : 0 ≤ Real.log (M₀ : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M₀))
    have hlog2Δ_nonneg : 0 ≤ Real.log (2 * (Δ₀ : ℝ)) :=
      Real.log_nonneg (by linarith only [show (1 : ℝ) ≤ (Δ₀ : ℝ) by exact_mod_cast hΔ₀])
    have hmin_sq : min (Real.log (M₀ : ℝ)) ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ))) ≤ X₀ ^ 2 := by
      have hsq := pow_le_pow_left₀ (le_min (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)) hX₀_sqrt 2
      by_cases hle : Real.log (M₀ : ℝ) ≤ (r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ))
      · rw [min_eq_left hle]
        have hsqrt_le : Real.sqrt (Real.log (M₀ : ℝ)) ≤
            Real.sqrt ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ))) := Real.sqrt_le_sqrt hle
        rw [min_eq_left hsqrt_le, Real.sq_sqrt hlogM_nonneg] at hsq
        exact hsq
      · push Not at hle
        rw [min_eq_right hle.le]
        have hsqrt_le : Real.sqrt ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ))) ≤
            Real.sqrt (Real.log (M₀ : ℝ)) := Real.sqrt_le_sqrt hle.le
        rw [min_eq_right hsqrt_le, Real.sq_sqrt (mul_nonneg hr₀_pos.le hlog2Δ_nonneg)] at hsq
        exact hsq
    by_cases hle : Real.log (M₀ : ℝ) ≤ (r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ))
    · calc E_eff ≤ Real.log (M₀ : ℝ) := min_le_left _ _
        _ = min (Real.log (M₀ : ℝ)) ((r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ))) := (min_eq_left hle).symm
        _ ≤ X₀ ^ 2 := hmin_sq
        _ ≤ X₀ ^ 2 + 2 * X₀ := by linarith only [hX₀_pos]
    · push Not at hle
      have hlog_rΔ : Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)) ≤ 2 * X₀ := by
        rw [Real.log_mul hr₀_pos.ne' hΔ_pos.ne']
        have h1 : Real.log (r₀ : ℝ) ≤ X₀ := by
          have hEq : Real.log (Real.exp 1 * (r₀ : ℝ)) = 1 + Real.log (r₀ : ℝ) := by
            rw [Real.log_mul (Real.exp_pos 1).ne' hr₀_pos.ne', Real.log_exp]
          linarith only [hEq, hX₀_log_r]
        have h2 : Real.log (Δ₀ : ℝ) ≤ X₀ := by
          have hEq : Real.log (Real.exp 1 * (Δ₀ : ℝ)) = 1 + Real.log (Δ₀ : ℝ) := by
            rw [Real.log_mul (Real.exp_pos 1).ne' hΔ_pos.ne', Real.log_exp]
          linarith only [hEq, hX₀_log_Δ]
        linarith only [h1, h2]
      calc E_eff
          ≤ (r₀ : ℝ) * Real.log (2 * (Δ₀ : ℝ)) + Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)) := min_le_right _ _
        _ ≤ X₀ ^ 2 + 2 * X₀ := by
            have h1 := min_eq_right hle.le ▸ hmin_sq
            linarith only [h1, hlog_rΔ]
  set T_extra : ℕ := Nat.ceil ((E_eff + P_tail) / ((1 / 8 : ℝ) * K_floor))
  set T : ℕ := s + T_extra
  have hT1 : 1 ≤ T := by omega
  have hsT : s ≤ T := by omega
  have hT_le : (T : ℝ) ≤ 6 * X₀ := by
    have hE_nonneg : 0 ≤ E_eff := by
      apply le_min
      · exact Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ M₀))
      · have h1 : 0 ≤ Real.log (2 * (Δ₀ : ℝ)) :=
          Real.log_nonneg (by linarith only [show (1 : ℝ) ≤ (Δ₀ : ℝ) by exact_mod_cast hΔ₀])
        have h2 : 0 ≤ Real.log ((r₀ : ℝ) * (Δ₀ : ℝ)) :=
          Real.log_nonneg (by
            have hr1 : (1 : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast (by omega : 1 ≤ r₀)
            have hΔ1 : (1 : ℝ) ≤ (Δ₀ : ℝ) := by exact_mod_cast hΔ₀
            nlinarith only [hr1, hΔ1])
        positivity
    have hTextra_lt : (T_extra : ℝ) < (E_eff + P_tail) / ((1 / 8 : ℝ) * K_floor) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg (by linarith only [hE_nonneg, hP]) (by linarith only [hKfloor_pos]))
    have hdiv1 : E_eff / ((1 / 8 : ℝ) * K_floor) ≤ (2 / 3 : ℝ) * X₀ + 4 / 3 := by
      rw [div_le_iff₀ (by linarith only [hKfloor_pos])]
      have hK12 : (3 / 2 : ℝ) * X₀ ≤ (1 / 8 : ℝ) * K_floor := by linarith only [hKfloor]
      nlinarith only [hE_eff_le, hK12, hX₀_pos]
    have hdiv2 : P_tail / ((1 / 8 : ℝ) * K_floor) ≤ 8 := by
      rw [div_le_iff₀ (by linarith only [hKfloor_pos])]
      linarith only [hP_ratio]
    have hs_cast : (s : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 := by
      have : s = (s - 1) + 1 := by omega
      conv_lhs => rw [this]
      push_cast; ring
    have hT_cast : (T : ℝ) = (s : ℝ) + (T_extra : ℝ) := by simp only [T]; push_cast; ring
    have hsplit : (E_eff + P_tail) / ((1 / 8 : ℝ) * K_floor) =
        E_eff / ((1 / 8 : ℝ) * K_floor) + P_tail / ((1 / 8 : ℝ) * K_floor) := add_div _ _ _
    linarith only [hT_cast, hs_cast, hs_sub1_bound, hTextra_lt, hsplit, hdiv1, hdiv2, hX₀_gt]
  have hT_lt_Kfloor : (T : ℝ) < K_floor := by linarith only [hT_le, hKfloor, hX₀_pos]
  -- Construct `PassSpec` and initial `TreeState`.
  let P : PassSpec α :=
    { V₀ := V
      Δ₀ := Δ₀
      M₀ := M₀
      s := s
      T := T
      k := kSeq r₀
      ρ₀ := ρ₀
      q := q
      β := Real.exp (-5 / 2 : ℝ)
      c := Real.exp (-7 / 2 : ℝ)
      σ := 2 / 3
      K_sr := K_sr
      d_sw := d_sw
      hρ0 := hρ_pos
      hρ1 := hρ_lt1
      hq0 := hq
      hq1 := hq_lt1
      hβ0 := Real.exp_pos _
      hβ1 := Real.exp_lt_exp.2 (by norm_num)
      hc0 := Real.exp_pos _
      hcβ := Real.exp_lt_exp.2 (by norm_num)
      hσ0 := by norm_num
      hσ1 := by norm_num
      hσβ := by
        rw [one_div, ← Real.exp_neg, Real.log_exp]
        norm_num
      hK := by linarith only [hK]
      hd0 := hd0
      hs1 := hs1
      hT1 := hT1
      hk_dec := hk_dec
      hk_pos := by omega
      hks_floor := hks_floor }
  let st₀ : TreeState α := ⟨V, ℱ, ℱ⟩
  have hst₀ : st₀.Valid P :=
    ⟨Finset.Subset.refl V, hℱ, Finset.Subset.refl ℱ, hbound, hdeg, le_max_right 2 ℱ.card⟩
  have hcover := cover_cost_backward_ind P
    (fun t ht st hst =>
      local_switching_step_bound P rfl rfl rfl hΔ_pos hX₀_pos hX₀_log_Δ hC hL hKfloor hT_le hsT
        hk_gt_Kfloor hk_ge_142 hsw ht hst) hst₀
  have hU_le := local_unresolved_bound P rfl rfl rfl rfl rfl hKfloor_gt hT_lt_Kfloor
    hk_gt_Kfloor hk_ge_142 hst₀
  exact local_close_cases hℱ.1 (by omega) hbound hΔ₀ hdeg hρ0 hρ1 hq hd0 hcover hU_le

end BackwardLocalSection

end OneDensityUniversality
