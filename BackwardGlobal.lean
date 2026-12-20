module

public import BackwardCore

/-!
# BackwardGlobal: Proposition 4.3(a) (Global Vertex-Count 1-Pass Backward Bound)

Formalizes Section 4.2, Proposition 4.3(a) in parameterized form supporting both
Theorem 1.1(a) ($C_{\mathrm{scale}} = 1, K_{\mathrm{sr}} = 100, d_{\mathrm{sw}} = 1/100$)
and Theorem 1.1(b) ($C_{\mathrm{scale}} = (3\varepsilon)^{-2}, K_{\mathrm{sr}} = \lceil 10 \varepsilon^{-1} \ln(e/\varepsilon) \rceil, d_{\mathrm{sw}} = \varepsilon / 20$).
-/

@[expose] public section

namespace OneDensityUniversality

open scoped BigOperators

section BackwardGlobalSection

variable {α : Type*} [DecidableEq α]

/-! ## Elementary Numeric & Combinatorial Helpers -/

private lemma exp_one_gt_271 : (271 / 100 : ℝ) < Real.exp 1 := by
  have h := Real.sum_le_exp_of_nonneg (x := (1 : ℝ)) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  norm_num at h
  linarith

private lemma exp_04778_lt : Real.exp (4778 / 10000 : ℝ) < 16127 / 10000 := by
  have h := Real.exp_bound (x := (4778 / 10000 : ℝ)) (n := 5) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have hsum := h.2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  linarith

private lemma log_two_gt : (69314 / 100000 : ℝ) < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  have h := Real.exp_bound (x := (69314 / 100000 : ℝ)) (n := 8) (by norm_num) (by norm_num)
  rw [abs_le] at h
  have hsum := h.2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  norm_num at hsum
  linarith

private lemma log_211386_gt : (12261 / 1000 : ℝ) < Real.log (211386 : ℝ) := by
  have hlog2 : (69314 / 100000 : ℝ) < Real.log 2 := log_two_gt
  have hlog_frac : (4778 / 10000 : ℝ) < Real.log (16127 / 10000 : ℝ) := by
    rw [Real.lt_log_iff_exp_lt (by norm_num)]
    exact exp_04778_lt
  have hprod : (2 : ℝ) ^ (17 : ℕ) * (16127 / 10000 : ℝ) < (211386 : ℝ) := by norm_num
  have hlog_prod :
      Real.log ((2 : ℝ) ^ (17 : ℕ) * (16127 / 10000 : ℝ)) < Real.log (211386 : ℝ) :=
    Real.log_lt_log (by positivity) hprod
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_prod
  norm_num at hlog_prod
  linarith

private lemma exp_19_div_6_add_495_lt :
    Real.exp ((19 / 6 : ℝ) + 495 / 1000) < 39 := by
  set y : ℝ := ((19 / 6 : ℝ) + 495 / 1000) / 6
  have hy_abs : |y| ≤ 1 := by
    rw [abs_le]; constructor <;> simp only [y] <;> norm_num
  have h := Real.exp_bound (x := y) (n := 6) hy_abs (by norm_num)
  rw [abs_le] at h
  have hsum := h.2
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at hsum
  have hy_lt : Real.exp y < 18412 / 10000 := by
    simp only [y] at hsum ⊢
    norm_num at hsum
    linarith
  have hpow : (Real.exp y) ^ (6 : ℕ) < (18412 / 10000 : ℝ) ^ (6 : ℕ) :=
    pow_lt_pow_left₀ hy_lt (Real.exp_pos y).le (by norm_num)
  have h6 : (Real.exp y) ^ (6 : ℕ) = Real.exp ((19 / 6 : ℝ) + 495 / 1000) := by
    rw [← Real.exp_nat_mul]
    congr 1
    simp only [y]
    ring
  rw [h6] at hpow
  have hnum : (18412 / 10000 : ℝ) ^ (6 : ℕ) < 39 := by norm_num
  linarith

private lemma exp_336_div_100_gt : (200 / 7 : ℝ) < Real.exp (336 / 100 : ℝ) := by
  have h := Real.sum_le_exp_of_nonneg (x := (84 / 100 : ℝ)) (by norm_num) 5
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  have h1 : (23123 / 10000 : ℝ) < Real.exp (84 / 100 : ℝ) := by
    norm_num at h; linarith
  have hpow : (23123 / 10000 : ℝ) ^ (4 : ℕ) < (Real.exp (84 / 100 : ℝ)) ^ (4 : ℕ) :=
    pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
  have h4 : (Real.exp (84 / 100 : ℝ)) ^ (4 : ℕ) = Real.exp (336 / 100 : ℝ) := by
    rw [← Real.exp_nat_mul]; norm_num
  rw [h4] at hpow
  have hnum : (200 / 7 : ℝ) < (23123 / 10000 : ℝ) ^ (4 : ℕ) := by norm_num
  linarith

private lemma exp_neg_19_div_6_lt : Real.exp (-(19 / 6 : ℝ)) < 1 / 20 := by
  have h := Real.sum_le_exp_of_nonneg (x := (19 / 6 : ℝ)) (by norm_num) 6
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial] at h
  have hgt : (20 : ℝ) < Real.exp (19 / 6 : ℝ) := by
    norm_num at h; linarith
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma choose_le_pow_self (n b : ℕ) : n.choose b ≤ n ^ b := by
  calc n.choose b
      ≤ b.factorial * n.choose b := Nat.le_mul_of_pos_left _ (Nat.factorial_pos b)
    _ = n.descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose n b).symm
    _ ≤ n ^ b := Nat.descFactorial_le_pow n b

private lemma binomLe_mono_left {m n : ℕ} (h : m ≤ n) (j : ℕ) : binomLe m j ≤ binomLe n j :=
  Finset.sum_le_sum fun b _ => Nat.choose_le_choose b h

private lemma sum_pow_lt_two_mul_pow {N : ℕ} (hN : 2 ≤ N) (j : ℕ) :
    ∑ b ∈ Finset.range (j + 1), (N : ℝ) ^ b < 2 * (N : ℝ) ^ j := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hgeom : (∑ b ∈ Finset.range (j + 1), (N : ℝ) ^ b) * ((N : ℝ) - 1) =
      (N : ℝ) ^ (j + 1) - 1 := by
    have := geom_sum_mul (N : ℝ) (j + 1)
    linarith
  have hNj : (0 : ℝ) < (N : ℝ) ^ j := by positivity
  have hpow : (N : ℝ) ^ (j + 1) = (N : ℝ) * (N : ℝ) ^ j := by rw [pow_succ']
  nlinarith

private lemma binomLe_le_pow_of_ge_four {N k : ℕ} (hN : 4 ≤ N) (hk : 2 ≤ k) :
    (binomLe N k : ℝ) ≤ (N : ℝ) ^ k := by
  have hN4 : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hsplit : (binomLe N k : ℝ) =
      1 + (N : ℝ) + ∑ b ∈ Finset.Ico 2 (k + 1), (N.choose b : ℝ) := by
    unfold binomLe
    push_cast
    have h01 : Finset.range (k + 1) = {0, 1} ∪ Finset.Ico 2 (k + 1) := by
      ext b
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico]
      omega
    rw [h01, Finset.sum_union]
    · simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), Nat.choose_zero_right,
        Nat.choose_one_right, Nat.cast_one]
    · rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb1
      simp only [Finset.mem_Ico] at hb2
      omega
  have htail : 2 * ∑ b ∈ Finset.Ico 2 (k + 1), (N.choose b : ℝ) ≤
      ∑ b ∈ Finset.Ico 2 (k + 1), (N : ℝ) ^ b := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun b hb => ?_
    have hb2 : 2 ≤ b := (Finset.mem_Ico.1 hb).1
    have hfac : 2 ≤ b.factorial := by
      have := Nat.factorial_le hb2
      simpa [Nat.factorial] using this
    have hnat : 2 * N.choose b ≤ N ^ b := by
      calc 2 * N.choose b
          ≤ b.factorial * N.choose b := Nat.mul_le_mul_right _ hfac
        _ = N.descFactorial b := (Nat.descFactorial_eq_factorial_mul_choose N b).symm
        _ ≤ N ^ b := Nat.descFactorial_le_pow N b
    exact_mod_cast hnat
  have hgeom_full : (∑ b ∈ Finset.range (k + 1), (N : ℝ) ^ b) * ((N : ℝ) - 1) =
      (N : ℝ) ^ (k + 1) - 1 := by
    have := geom_sum_mul (N : ℝ) (k + 1)
    linarith
  have hgeom_split : ∑ b ∈ Finset.range (k + 1), (N : ℝ) ^ b =
      1 + (N : ℝ) + ∑ b ∈ Finset.Ico 2 (k + 1), (N : ℝ) ^ b := by
    have h01 : Finset.range (k + 1) = {0, 1} ∪ Finset.Ico 2 (k + 1) := by
      ext b
      simp only [Finset.mem_range, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
        Finset.mem_Ico]
      omega
    rw [h01, Finset.sum_union]
    · simp only [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1), pow_zero, pow_one]
    · rw [Finset.disjoint_left]
      intro b hb1 hb2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hb1
      simp only [Finset.mem_Ico] at hb2
      omega
  have hN2_le_Nk : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ k :=
    pow_le_pow_right₀ (by linarith) hk
  have hpow : (N : ℝ) ^ (k + 1) = (N : ℝ) * (N : ℝ) ^ k := by rw [pow_succ']
  nlinarith

private lemma binomLe_weighted_le_one_global (n d : ℕ) (hd : d ≤ n) :
    (7 / 200 : ℝ) ^ d * (193 / 200 : ℝ) ^ (n - d) * (binomLe n d : ℝ) ≤ 1 := by
  unfold binomLe
  push_cast
  rw [Finset.mul_sum]
  calc ∑ b ∈ Finset.range (d + 1),
        (7 / 200 : ℝ) ^ d * (193 / 200 : ℝ) ^ (n - d) * (n.choose b : ℝ)
      ≤ ∑ b ∈ Finset.range (d + 1),
        (7 / 200 : ℝ) ^ b * (193 / 200 : ℝ) ^ (n - b) * (n.choose b : ℝ) := by
        refine Finset.sum_le_sum fun b hb => ?_
        have hbd : b ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hb)
        have h1 : (7 / 200 : ℝ) ^ d = (7 / 200 : ℝ) ^ b * (7 / 200 : ℝ) ^ (d - b) := by
          rw [← pow_add, Nat.add_sub_cancel' hbd]
        have h2 : (193 / 200 : ℝ) ^ (n - b) =
            (193 / 200 : ℝ) ^ (d - b) * (193 / 200 : ℝ) ^ (n - d) := by
          rw [← pow_add, show (d - b) + (n - d) = n - b by omega]
        have h3 : (7 / 200 : ℝ) ^ (d - b) ≤ (193 / 200 : ℝ) ^ (d - b) :=
          pow_le_pow_left₀ (by norm_num) (by norm_num) _
        have hnn : 0 ≤ (7 / 200 : ℝ) ^ b * (193 / 200 : ℝ) ^ (n - d) * (n.choose b : ℝ) := by
          positivity
        calc (7 / 200 : ℝ) ^ d * (193 / 200 : ℝ) ^ (n - d) * (n.choose b : ℝ)
            = (7 / 200 : ℝ) ^ (d - b) *
                ((7 / 200 : ℝ) ^ b * (193 / 200 : ℝ) ^ (n - d) * (n.choose b : ℝ)) := by
              rw [h1]; ring
          _ ≤ (193 / 200 : ℝ) ^ (d - b) *
                ((7 / 200 : ℝ) ^ b * (193 / 200 : ℝ) ^ (n - d) * (n.choose b : ℝ)) :=
              mul_le_mul_of_nonneg_right h3 hnn
          _ = (7 / 200 : ℝ) ^ b * (193 / 200 : ℝ) ^ (n - b) * (n.choose b : ℝ) := by
              rw [h2]; ring
    _ ≤ ∑ b ∈ Finset.range (n + 1),
        (7 / 200 : ℝ) ^ b * (193 / 200 : ℝ) ^ (n - b) * (n.choose b : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hd))
          (fun _ _ _ => by positivity)
    _ = ((7 / 200 : ℝ) + 193 / 200) ^ n := by rw [add_pow]
    _ = 1 := by norm_num

private lemma stall_step_decay_global {k_cur k_next : ℕ}
    (hle : k_next ≤ k_cur)
    (hfrac : ((k_cur - k_next : ℕ) : ℝ) < (7 / 200 : ℝ) * (k_cur : ℝ)) :
    (binomLe k_cur (k_cur - k_next) : ℝ) * (Real.exp (-(2 / 3 : ℝ))) ^ k_next ≤
      Real.exp (-(49 / 100 : ℝ) * (k_cur : ℝ)) := by
  set d := k_cur - k_next
  have hd_le : d ≤ k_cur := Nat.sub_le k_cur k_next
  have hknext_eq : k_cur - d = k_next := Nat.sub_sub_self hle
  have hbw := binomLe_weighted_le_one_global k_cur d hd_le
  rw [hknext_eq] at hbw
  have hpos_w : 0 < (7 / 200 : ℝ) ^ d * (193 / 200 : ℝ) ^ k_next := by positivity
  have hbin : (binomLe k_cur d : ℝ) ≤ (200 / 7 : ℝ) ^ d * (200 / 193 : ℝ) ^ k_next := by
    have hinv : ((7 / 200 : ℝ) ^ d * (193 / 200 : ℝ) ^ k_next)⁻¹ =
        (200 / 7 : ℝ) ^ d * (200 / 193 : ℝ) ^ k_next := by
      rw [mul_inv, ← inv_pow, ← inv_pow]; norm_num
    rw [← hinv, ← one_div, le_div_iff₀' hpos_w]
    linarith
  have hbase1 : (200 / 7 : ℝ) ≤ Real.exp (336 / 100 : ℝ) := exp_336_div_100_gt.le
  have hbase2 : (200 / 193 : ℝ) * Real.exp (-(2 / 3 : ℝ)) ≤ Real.exp (-(63 / 100 : ℝ)) := by
    have hadd : (200 / 193 : ℝ) ≤ Real.exp ((2 / 3 : ℝ) - 63 / 100) := by
      have := Real.add_one_le_exp ((2 / 3 : ℝ) - 63 / 100)
      linarith
    calc (200 / 193 : ℝ) * Real.exp (-(2 / 3 : ℝ))
        ≤ Real.exp ((2 / 3 : ℝ) - 63 / 100) * Real.exp (-(2 / 3 : ℝ)) :=
          mul_le_mul_of_nonneg_right hadd (Real.exp_pos _).le
      _ = Real.exp (-(63 / 100 : ℝ)) := by rw [← Real.exp_add]; ring_nf
  have hknext_ge : (193 / 200 : ℝ) * (k_cur : ℝ) ≤ (k_next : ℝ) := by
    have hcast : (k_cur : ℝ) - (k_next : ℝ) = (d : ℝ) := (Nat.cast_sub hle).symm
    linarith
  calc (binomLe k_cur d : ℝ) * (Real.exp (-(2 / 3 : ℝ))) ^ k_next
      ≤ ((200 / 7 : ℝ) ^ d * (200 / 193 : ℝ) ^ k_next) * (Real.exp (-(2 / 3 : ℝ))) ^ k_next :=
        mul_le_mul_of_nonneg_right hbin (by positivity)
    _ = (200 / 7 : ℝ) ^ d * ((200 / 193 : ℝ) * Real.exp (-(2 / 3 : ℝ))) ^ k_next := by
        rw [mul_pow]; ring
    _ ≤ (Real.exp (336 / 100 : ℝ)) ^ d * (Real.exp (-(63 / 100 : ℝ))) ^ k_next := by
        gcongr
    _ = Real.exp ((d : ℝ) * (336 / 100 : ℝ) + (k_next : ℝ) * (-(63 / 100 : ℝ))) := by
        rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add]
    _ ≤ Real.exp (-(49 / 100 : ℝ) * (k_cur : ℝ)) := by
        apply Real.exp_le_exp.2
        linarith

private lemma geom_sum_decreasing_exp {s : ℕ} (hs : 1 ≤ s)
    {k : ℕ → ℕ} (hk_dec : ∀ i < s, k (i + 1) < k i)
    {a b : ℝ} (ha : 0 < a) (hb : b ≤ (k (s - 1) : ℝ)) :
    ∑ i ∈ Finset.range s, Real.exp (-a * (k i : ℝ)) ≤
      Real.exp (-a * b) / (1 - Real.exp (-a)) := by
  have hk_step : ∀ i < s, k (s - 1) + (s - 1 - i) ≤ k i := by
    intro i hi
    have haux : ∀ m, i + m ≤ s - 1 → k (i + m) + m ≤ k i := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have h1 : k (i + m + 1) < k (i + m) := hk_dec (i + m) (by omega)
        have h2 : k (i + m) + m ≤ k i := ih (by omega)
        rw [show i + (m + 1) = i + m + 1 by omega]
        omega
    have := haux (s - 1 - i) (by omega)
    rw [show i + (s - 1 - i) = s - 1 by omega] at this
    exact this
  set r : ℝ := Real.exp (-a)
  have hr_lt : r < 1 := by
    simp only [r, Real.exp_lt_one_iff]; linarith
  have hr_pos : 0 < r := Real.exp_pos _
  calc ∑ i ∈ Finset.range s, Real.exp (-a * (k i : ℝ))
      ≤ ∑ i ∈ Finset.range s, Real.exp (-a * b) * r ^ (s - 1 - i) := by
        refine Finset.sum_le_sum fun i hi => ?_
        have hi' : i < s := Finset.mem_range.1 hi
        have hki : b + ((s - 1 - i : ℕ) : ℝ) ≤ (k i : ℝ) := by
          have hnat : (k (s - 1) : ℝ) + ((s - 1 - i : ℕ) : ℝ) ≤ (k i : ℝ) := by
            exact_mod_cast hk_step i hi'
          linarith
        have hr_pow : Real.exp (-a * b) * r ^ (s - 1 - i) =
            Real.exp (-a * (b + ((s - 1 - i : ℕ) : ℝ))) := by
          simp only [r, ← Real.exp_nat_mul, ← Real.exp_add]
          congr 1; ring
        rw [hr_pow]
        apply Real.exp_le_exp.2
        nlinarith
    _ = Real.exp (-a * b) * ∑ i ∈ Finset.range s, r ^ (s - 1 - i) := by
        rw [← Finset.mul_sum]
    _ = Real.exp (-a * b) * ∑ m ∈ Finset.range s, r ^ m := by
        congr 1
        refine Finset.sum_bij (fun i _ => s - 1 - i) ?_ ?_ ?_ ?_
        · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
        · intro i₁ hi₁ i₂ hi₂ heq
          rw [Finset.mem_range] at hi₁ hi₂; omega
        · intro m hm; rw [Finset.mem_range] at hm
          exact ⟨s - 1 - m, Finset.mem_range.2 (by omega), by omega⟩
        · intro _ _; rfl
    _ = Real.exp (-a * b) * ((1 - r ^ s) / (1 - r)) := by
        rw [geom_sum_eq (ne_of_lt hr_lt)]
        congr 1
        have hne : 1 - r ≠ 0 := by linarith
        have hne' : r - 1 ≠ 0 := by linarith
        field_simp
        ring
    _ ≤ Real.exp (-a * b) * (1 / (1 - r)) := by
        have hrs : 0 ≤ r ^ s := by positivity
        gcongr
        linarith
    _ = Real.exp (-a * b) / (1 - Real.exp (-a)) := by
        simp only [r]; ring

private lemma switching_sum_bound {s : ℕ} (hs : 1 ≤ s)
    {k : ℕ → ℕ} (hk_dec : ∀ i < s, k (i + 1) < k i)
    {K_floor : ℝ} (hKf_pos : 0 < K_floor)
    (hk_gt : ∀ i < s, K_floor < (k i : ℝ))
    (hk_ge635 : ∀ i < s, 635 ≤ k i) :
    ∑ i ∈ Finset.range s,
      (1 / (1 - Real.exp (-(19 / 6 : ℝ)))) *
        ((7 / 200 : ℝ) * (k i : ℝ)) *
        (2 * Real.exp (-(77 / 1000 : ℝ) * (k i : ℝ))) ≤
      (1e-14 : ℝ) / (2 * K_floor) := by
  rw [le_div_iff₀ (by positivity : 0 < 2 * K_floor)]
  rw [Finset.sum_mul]
  have h1mc : 1 / (1 - Real.exp (-(19 / 6 : ℝ))) ≤ 20 / 19 := by
    have hlt := exp_neg_19_div_6_lt
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hterm : ∀ i ∈ Finset.range s,
      (1 / (1 - Real.exp (-(19 / 6 : ℝ)))) *
        ((7 / 200 : ℝ) * (k i : ℝ)) *
        (2 * Real.exp (-(77 / 1000 : ℝ) * (k i : ℝ))) * (2 * K_floor) ≤
      (14 / 95 : ℝ) * Real.exp (-(56 / 1000 : ℝ) * (k i : ℝ)) := by
    intro i hi
    have hi' : i < s := Finset.mem_range.1 hi
    have hki635 : (635 : ℝ) ≤ (k i : ℝ) := by exact_mod_cast hk_ge635 i hi'
    have hkiKf : K_floor ≤ (k i : ℝ) := (hk_gt i hi').le
    -- k_i^2 ≤ exp(0.021 * k_i) for k_i ≥ 635
    have hsq_le_exp : (k i : ℝ) ^ 2 ≤ Real.exp ((21 / 1000 : ℝ) * (k i : ℝ)) := by
      set t : ℝ := (k i : ℝ) - 635
      have ht0 : 0 ≤ t := by linarith
      have h635sq : (635 : ℝ) ^ 2 ≤ Real.exp (13 : ℝ) := by
        have h1 : (271 / 100 : ℝ) ^ (13 : ℕ) < (Real.exp 1) ^ (13 : ℕ) :=
          pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
        have h2 : (Real.exp 1) ^ (13 : ℕ) = Real.exp (13 : ℝ) := by
          rw [← Real.exp_nat_mul]; norm_num
        have h3 : (635 : ℝ) ^ 2 ≤ (271 / 100 : ℝ) ^ (13 : ℕ) := by norm_num
        linarith
      have hratio : 1 + t / 635 ≤ Real.exp (t / 635) := by
        have := Real.add_one_le_exp (t / 635)
        linarith
      have hratio_sq : (1 + t / 635) ^ 2 ≤ Real.exp (2 * (t / 635)) := by
        have h1 : (1 + t / 635) ^ 2 ≤ (Real.exp (t / 635)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hratio 2
        have h2 : (Real.exp (t / 635)) ^ 2 = Real.exp (2 * (t / 635)) := by
          rw [← Real.exp_nat_mul]; norm_num
        linarith
      calc (k i : ℝ) ^ 2
          = (635 : ℝ) ^ 2 * (1 + t / 635) ^ 2 := by simp only [t]; ring
        _ ≤ Real.exp (13 : ℝ) * Real.exp (2 * (t / 635)) := by gcongr
        _ = Real.exp (13 + 2 * (t / 635)) := by rw [← Real.exp_add]
        _ ≤ Real.exp ((21 / 1000 : ℝ) * (k i : ℝ)) := by
            apply Real.exp_le_exp.2
            simp only [t]; linarith
    have hprod_exp : (k i : ℝ) ^ 2 * Real.exp (-(77 / 1000 : ℝ) * (k i : ℝ)) ≤
        Real.exp (-(56 / 1000 : ℝ) * (k i : ℝ)) := by
      calc (k i : ℝ) ^ 2 * Real.exp (-(77 / 1000 : ℝ) * (k i : ℝ))
          ≤ Real.exp ((21 / 1000 : ℝ) * (k i : ℝ)) * Real.exp (-(77 / 1000 : ℝ) * (k i : ℝ)) :=
            mul_le_mul_of_nonneg_right hsq_le_exp (Real.exp_pos _).le
        _ = Real.exp (-(56 / 1000 : ℝ) * (k i : ℝ)) := by
            rw [← Real.exp_add]; congr 1; ring
    have hkiKf2 : (k i : ℝ) * K_floor ≤ (k i : ℝ) ^ 2 := by nlinarith
    calc (1 / (1 - Real.exp (-(19 / 6 : ℝ)))) *
          ((7 / 200 : ℝ) * (k i : ℝ)) *
          (2 * Real.exp (-(77 / 1000 : ℝ) * (k i : ℝ))) * (2 * K_floor)
        = (1 / (1 - Real.exp (-(19 / 6 : ℝ)))) * (7 / 50 : ℝ) *
            ((k i : ℝ) * K_floor) * Real.exp (-(77 / 1000 : ℝ) * (k i : ℝ)) := by ring
      _ ≤ (20 / 19 : ℝ) * (7 / 50 : ℝ) *
            ((k i : ℝ) ^ 2) * Real.exp (-(77 / 1000 : ℝ) * (k i : ℝ)) := by
          gcongr
      _ = (14 / 95 : ℝ) * ((k i : ℝ) ^ 2 * Real.exp (-(77 / 1000 : ℝ) * (k i : ℝ))) := by ring
      _ ≤ (14 / 95 : ℝ) * Real.exp (-(56 / 1000 : ℝ) * (k i : ℝ)) :=
          mul_le_mul_of_nonneg_left hprod_exp (by norm_num)
  have hgeom := geom_sum_decreasing_exp hs hk_dec (a := (56 / 1000 : ℝ)) (b := (635 : ℝ))
    (by norm_num) (by exact_mod_cast hk_ge635 (s - 1) (by omega))
  have h1m_ge : (1 / 20 : ℝ) < 1 - Real.exp (-(56 / 1000 : ℝ)) := by
    have hadd : (20 / 19 : ℝ) < Real.exp (56 / 1000 : ℝ) := by
      have := Real.add_one_le_exp (56 / 1000 : ℝ)
      linarith
    have hlt : Real.exp (-(56 / 1000 : ℝ)) < 19 / 20 := by
      rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
      linarith
    linarith
  have hexp35 : (3e14 : ℝ) < Real.exp ((56 / 1000 : ℝ) * 635) := by
    have h35 : (35 : ℝ) ≤ (56 / 1000 : ℝ) * 635 := by norm_num
    have h1 : (Real.exp 1) ^ (35 : ℕ) = Real.exp (35 : ℝ) := by
      rw [← Real.exp_nat_mul]; norm_num
    have h2 : (271 / 100 : ℝ) ^ (35 : ℕ) < (Real.exp 1) ^ (35 : ℕ) :=
      pow_lt_pow_left₀ exp_one_gt_271 (by norm_num) (by norm_num)
    have h3 : (3e14 : ℝ) < (271 / 100 : ℝ) ^ (35 : ℕ) := by norm_num
    have h4 : Real.exp (35 : ℝ) ≤ Real.exp ((56 / 1000 : ℝ) * 635) := Real.exp_le_exp.2 h35
    linarith
  have hexp_neg : Real.exp (-(56 / 1000 : ℝ) * 635) < 1 / 3e14 := by
    rw [show -(56 / 1000 : ℝ) * 635 = -((56 / 1000 : ℝ) * 635) by ring, Real.exp_neg,
      one_div, inv_lt_inv₀ (Real.exp_pos _) (by norm_num)]
    exact hexp35
  calc ∑ i ∈ Finset.range s,
        (1 / (1 - Real.exp (-(19 / 6 : ℝ)))) *
          ((7 / 200 : ℝ) * (k i : ℝ)) *
          (2 * Real.exp (-(77 / 1000 : ℝ) * (k i : ℝ))) * (2 * K_floor)
      ≤ ∑ i ∈ Finset.range s, (14 / 95 : ℝ) * Real.exp (-(56 / 1000 : ℝ) * (k i : ℝ)) :=
        Finset.sum_le_sum hterm
    _ = (14 / 95 : ℝ) * ∑ i ∈ Finset.range s, Real.exp (-(56 / 1000 : ℝ) * (k i : ℝ)) := by
        rw [← Finset.mul_sum]
    _ ≤ (14 / 95 : ℝ) * (Real.exp (-(56 / 1000 : ℝ) * 635) / (1 - Real.exp (-(56 / 1000 : ℝ)))) :=
        mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ ≤ (14 / 95 : ℝ) * ((1 / 3e14 : ℝ) / (1 / 20 : ℝ)) := by
        gcongr
    _ ≤ 1e-14 := by norm_num

/-! ## Structural Helpers for `cCliff` and `bucketEdges` -/

private lemma bucketEdges_card_le (P : PassSpec α) (𝒢 : Finset (Finset α)) {i : ℕ}
    (hi : i < P.s) {E : Finset α} (hE : E ∈ bucketEdges P 𝒢 i) :
    E.card ≤ P.k i := by
  have hbkt : bktIdx P E.card = i := (Finset.mem_filter.1 hE).2
  unfold bktIdx at hbkt
  by_cases h : ∃ j < P.s, P.k (j + 1) < E.card ∧ E.card ≤ P.k j
  · simp only [h, ↓reduceDIte] at hbkt
    have hspec := Nat.find_spec h
    rw [hbkt] at hspec
    exact hspec.2.2
  · simp only [h, ↓reduceDIte] at hbkt
    omega

private lemma coverWeight_cCliff_eq_sum
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_cur k_next : ℕ}
    {ρ γ c q : ℝ} {A : Finset α}
    (hrank : ∀ E ∈ 𝒢_rem, E.card ≤ k_cur) (hklt : k_next < k_cur) :
    coverWeight q (cCliff V ℋ 𝒢_rem k_next ρ γ c A) =
      ∑ j ∈ Finset.range (k_cur - k_next),
        coverWeight q ((cCliff V ℋ 𝒢_rem k_next ρ γ c A).filter fun I => I.card = k_cur - j) := by
  unfold coverWeight
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun I : Finset α => k_cur - I.card)
    (t := Finset.range (k_cur - k_next))]
  · refine Finset.sum_congr rfl fun j hj => ?_
    have hjlt : j < k_cur - k_next := Finset.mem_range.1 hj
    refine Finset.sum_congr ?_ (fun _ _ => rfl)
    ext I
    simp only [Finset.mem_filter, and_congr_right_iff]
    intro hI
    have hI_gt : k_next < I.card := (Finset.mem_filter.1 hI).2.1
    have hI_le : I.card ≤ k_cur := by
      rcases (Finset.mem_filter.1 hI).2.2.1 with ⟨F, hF, hIF⟩
      have hFkA : F ∈ kAStar V ℋ 𝒢_rem A := (Finset.mem_filter.1 hF).1
      rcases (Finset.mem_filter.1 hFkA).2 with ⟨G, hG, hFG⟩
      have hGmem : G ∈ (𝒢_rem.image (· \ A)).filter fun G => Disjoint G (blockedSet V ℋ A) :=
        minFamily_subset _ hG
      rcases Finset.mem_image.1 (Finset.mem_filter.1 hGmem).1 with ⟨E, hE, rfl⟩
      calc I.card ≤ F.card := Finset.card_le_card hIF
        _ ≤ (E \ A).card := Finset.card_le_card hFG
        _ ≤ E.card := Finset.card_le_card Finset.sdiff_subset
        _ ≤ k_cur := hrank E hE
    omega
  · intro I hI
    rw [Finset.mem_range]
    have hI_gt : k_next < I.card := (Finset.mem_filter.1 hI).2.1
    omega

/-! ## Factored Step 4 (Per-Step Switching Bound) & Step 5–6 (Abel-Stall Tail Bound) -/

private lemma global_switching_cond
    (P : PassSpec α) {r₀ : ℕ} {K_floor C_scale : ℝ}
    (hVcard : 2 ≤ P.V₀.card)
    (hσ : P.σ = 2 / 3) (hc : P.c = Real.exp (-(19 / 6 : ℝ)))
    (hC : 1 ≤ C_scale) (hKf_pos : 0 < K_floor)
    (hL : 585 * C_scale * Real.log (P.V₀.card : ℝ) * Real.log (Real.exp 1 * (r₀ : ℝ)) ≤ P.ρ₀ / P.q)
    (hΛ_pos : 0 < Real.log (P.V₀.card : ℝ))
    (hlog_er₀_pos : 0 < Real.log (Real.exp 1 * (r₀ : ℝ)))
    (hT_lt_5 : (P.T : ℝ) < 5 * Real.log (P.V₀.card : ℝ) * Real.log (Real.exp 1 * (r₀ : ℝ)))
    (hT_lt_2Kf : (P.T : ℝ) < 2 * K_floor)
    (hsw : (1e-14 : ℝ) / C_scale ≤ P.d_sw)
    (hk_gt_Kf : ∀ i < P.s, K_floor < (P.k i : ℝ))
    (hk_ge635 : ∀ i < P.s, 635 ≤ P.k i)
    (hk_succ_gt : ∀ i < P.s, (1 - 2 / (5 * Real.log (P.V₀.card : ℝ))) * (P.k i : ℝ) - 1 < (P.k (i + 1) : ℝ))
    (hk_frac : ∀ i < P.s, ((P.k i - P.k (i + 1) : ℕ) : ℝ) < (7 / 200 : ℝ) * (P.k i : ℝ)) :
    ∀ t < P.T, ∀ st : TreeState α, st.Valid P →
      ∑ i ∈ Finset.range P.s,
        ∑ A ∈ indepSets st.V st.ℋ,
          thinLaw st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) A *
            coverWeight P.q
              (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1))
                (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) P.c A) ≤
        (P.d_sw / (P.T : ℝ)) * P.q *
          expectedBlocked st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t) := by
  intro t ht st hst
  set Λ : ℝ := Real.log (P.V₀.card : ℝ)
  set ρ_t := linDensity P.ρ₀ P.σ P.T t
  set γ_tp1 := linGamma P.σ P.T (t + 1)
  have hV_pos : (0 : ℝ) < (P.V₀.card : ℝ) := by exact_mod_cast (show 0 < P.V₀.card by omega)
  have hρ_t0 : 0 < ρ_t := linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 ht.le
  have hρ_t1 : ρ_t < 1 := linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 ht.le
  have hγ_0 : 0 < γ_tp1 := linGamma_pos P.hσ0 P.hσ1 P.hT1 (by omega) (by omega)
  have hγ_1 : γ_tp1 < 1 := linGamma_lt_one P.hσ0 P.hσ1 P.hT1 (by omega) (by omega)
  have hc0 : 0 < P.c := P.hc0
  have hq0_pos : 0 < P.q := P.hq0
  have hc_lt1 : P.c < 1 := by
    rw [hc, Real.exp_lt_one_iff]; norm_num
  have hB_nn : 0 ≤ expectedBlocked st.V st.ℋ ρ_t :=
    expectedBlocked_nonneg hst.2.1.1 hρ_t0 hρ_t1
  have h1mγρ_pos : 0 < 1 - γ_tp1 * ρ_t := by nlinarith
  have hR_gt : Real.exp (495 / 1000 : ℝ) * C_scale <
      P.c * γ_tp1 * (ρ_t / P.q) / (1 - γ_tp1 * ρ_t) := by
    have hrat := linGamma_ratio_gt P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 ht
    have hT_pos : (0 : ℝ) < (P.T : ℝ) := by exact_mod_cast (show 0 < P.T by have := P.hT1; omega)
    have h39 : 39 * C_scale < ((1 - P.σ) / (P.T : ℝ)) * (P.ρ₀ / P.q) := by
      have h1 : (585 * C_scale * Λ * Real.log (Real.exp 1 * (r₀ : ℝ))) /
          (15 * Λ * Real.log (Real.exp 1 * (r₀ : ℝ))) = 39 * C_scale := by
        field_simp
        ring
      have h2 : (15 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ)) > 3 * (P.T : ℝ) := by
        linarith only [hT_lt_5]
      have h3 : ((1 - P.σ) / (P.T : ℝ)) * (P.ρ₀ / P.q) = (P.ρ₀ / P.q) / (3 * (P.T : ℝ)) := by
        rw [hσ]; ring
      rw [h3, ← h1]
      have hnum_pos : 0 < 585 * C_scale * Λ * Real.log (Real.exp 1 * (r₀ : ℝ)) := by positivity
      calc (585 * C_scale * Λ * Real.log (Real.exp 1 * (r₀ : ℝ))) /
            (15 * Λ * Real.log (Real.exp 1 * (r₀ : ℝ)))
          < (585 * C_scale * Λ * Real.log (Real.exp 1 * (r₀ : ℝ))) / (3 * (P.T : ℝ)) :=
            div_lt_div_of_pos_left hnum_pos (by positivity) h2
        _ ≤ (P.ρ₀ / P.q) / (3 * (P.T : ℝ)) :=
            div_le_div_of_nonneg_right hL (by positivity)
    have h39c : Real.exp (495 / 1000 : ℝ) < 39 * P.c := by
      have hlt := exp_19_div_6_add_495_lt
      rw [Real.exp_add] at hlt
      rw [hc, Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)]
      linarith
    have hceq : P.c * γ_tp1 * (ρ_t / P.q) / (1 - γ_tp1 * ρ_t) =
        (P.c / P.q) * (γ_tp1 * ρ_t / (1 - γ_tp1 * ρ_t)) := by ring
    rw [hceq]
    have hstep1 : P.c * ((1 - P.σ) / (P.T : ℝ)) * (P.ρ₀ / P.q) <
        (P.c / P.q) * (γ_tp1 * ρ_t / (1 - γ_tp1 * ρ_t)) := by
      have hmul := mul_lt_mul_of_pos_left hrat (div_pos P.hc0 P.hq0)
      have heq : (P.c / P.q) * (((1 - P.σ) / (P.T : ℝ)) * P.ρ₀) =
          P.c * ((1 - P.σ) / (P.T : ℝ)) * (P.ρ₀ / P.q) := by ring
      linarith
    have hstep2 : 39 * P.c * C_scale < P.c * ((1 - P.σ) / (P.T : ℝ)) * (P.ρ₀ / P.q) := by
      have hmul := mul_lt_mul_of_pos_left h39 P.hc0
      linarith
    have hstep3 : Real.exp (495 / 1000 : ℝ) * C_scale < 39 * P.c * C_scale :=
      mul_lt_mul_of_pos_right h39c (by linarith)
    linarith
  have hbucket : ∀ i ∈ Finset.range P.s,
      ∑ A ∈ indepSets st.V st.ℋ,
        thinLaw st.V st.ℋ ρ_t γ_tp1 A *
          coverWeight P.q (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A) ≤
        (1 / (1 - P.c)) * ((7 / 200 : ℝ) * (P.k i : ℝ)) *
          (2 * C_scale⁻¹ * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ))) *
          P.q * expectedBlocked st.V st.ℋ ρ_t := by
    intro i hi
    have hi' : i < P.s := Finset.mem_range.1 hi
    have hki_dec : P.k (i + 1) < P.k i := P.hk_dec i hi'
    have hki_next1 : 1 ≤ P.k (i + 1) := by
      by_cases hlt : i + 1 < P.s
      · have := hk_ge635 (i + 1) hlt; omega
      · have heq : i + 1 = P.s := by omega
        rw [heq]; exact P.hk_pos
    have hrank : ∀ E ∈ bucketEdges P st.𝒢 i, E.card ≤ P.k i :=
      fun E hE => bucketEdges_card_le P st.𝒢 hi' hE
    have h𝒢i_sub : bucketEdges P st.𝒢 i ⊆ st.ℋ :=
      (Finset.filter_subset _ _).trans hst.2.2.1
    calc ∑ A ∈ indepSets st.V st.ℋ,
          thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            coverWeight P.q (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)
        = ∑ j ∈ Finset.range (P.k i - P.k (i + 1)),
            ∑ A ∈ indepSets st.V st.ℋ,
              thinLaw st.V st.ℋ ρ_t γ_tp1 A *
                coverWeight P.q ((cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1))
                  ρ_t γ_tp1 P.c A).filter fun I => I.card = P.k i - j) := by
          simp_rw [coverWeight_cCliff_eq_sum hrank hki_dec, Finset.mul_sum]
          exact Finset.sum_comm
      _ ≤ ∑ j ∈ Finset.range (P.k i - P.k (i + 1)),
            (1 / (1 - P.c)) * (2 * C_scale⁻¹ * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ))) *
              P.q * expectedBlocked st.V st.ℋ ρ_t := by
          refine Finset.sum_le_sum fun j hj => ?_
          have hj_lt : j < P.k i - P.k (i + 1) := Finset.mem_range.1 hj
          have hj_le : j ≤ P.k i - P.k (i + 1) - 1 := by omega
          have huc := unified_cliff_switching_bound hst.2.1 h𝒢i_sub hrank hki_next1 hki_dec hj_le
            hρ_t0 hρ_t1 hγ_0 hγ_1 P.hc0 hc_lt1 P.hq0
          have hbin_le : (binomLe st.V.card j : ℝ) ≤ 2 * Real.exp ((2 / 5 : ℝ) * (P.k i : ℝ)) := by
            have hVcard_st : st.V.card ≤ P.V₀.card := Finset.card_le_card hst.1
            have h1 : (binomLe st.V.card j : ℝ) ≤ ∑ b ∈ Finset.range (j + 1), (P.V₀.card : ℝ) ^ b := by
              calc (binomLe st.V.card j : ℝ)
                  ≤ (binomLe P.V₀.card j : ℝ) := by exact_mod_cast binomLe_mono_left hVcard_st j
                _ = ∑ b ∈ Finset.range (j + 1), ((P.V₀.card.choose b : ℕ) : ℝ) := by
                    unfold binomLe; push_cast; rfl
                _ ≤ ∑ b ∈ Finset.range (j + 1), (P.V₀.card : ℝ) ^ b :=
                    Finset.sum_le_sum fun b _ => by exact_mod_cast choose_le_pow_self P.V₀.card b
            have h2 : ∑ b ∈ Finset.range (j + 1), (P.V₀.card : ℝ) ^ b < 2 * (P.V₀.card : ℝ) ^ j :=
              sum_pow_lt_two_mul_pow hVcard j
            have hj_real : (j : ℝ) * Λ < (2 / 5 : ℝ) * (P.k i : ℝ) := by
              have hgt := hk_succ_gt i hi'
              have hj_leR : (j : ℝ) ≤ (P.k i : ℝ) - (P.k (i + 1) : ℝ) - 1 := by
                have hnat : j + P.k (i + 1) + 1 ≤ P.k i := by omega
                have hR : (j : ℝ) + (P.k (i + 1) : ℝ) + 1 ≤ (P.k i : ℝ) := by exact_mod_cast hnat
                linarith
              have hj_lt_frac : (j : ℝ) < (2 / (5 * Λ)) * (P.k i : ℝ) := by linarith
              have hmul := mul_lt_mul_of_pos_right hj_lt_frac hΛ_pos
              have heq : (2 / (5 * Λ)) * (P.k i : ℝ) * Λ = (2 / 5 : ℝ) * (P.k i : ℝ) := by
                field_simp
              linarith
            have h3 : (P.V₀.card : ℝ) ^ j < Real.exp ((2 / 5 : ℝ) * (P.k i : ℝ)) := by
              rw [← Real.exp_log hV_pos, ← Real.exp_nat_mul]
              exact Real.exp_lt_exp.2 hj_real
            linarith
          have hpow_le :
              ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (P.k i - j - 1) ≤
                C_scale⁻¹ * Real.exp (-(477 / 1000 : ℝ) * (P.k i : ℝ)) := by
            have hinv_lt : (1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q)) <
                (Real.exp (495 / 1000 : ℝ) * C_scale)⁻¹ := by
              rw [← inv_div]
              exact inv_strictAnti₀ (by positivity) hR_gt
            have hm_ge_next : P.k (i + 1) ≤ P.k i - j - 1 := by omega
            have hm_ge1 : 1 ≤ P.k i - j - 1 := le_trans hki_next1 hm_ge_next
            have hnext_ge : (193 / 200 : ℝ) * (P.k i : ℝ) < (P.k (i + 1) : ℝ) := by
              have hfr := hk_frac i hi'
              have hcast : ((P.k i - P.k (i + 1) : ℕ) : ℝ) =
                  (P.k i : ℝ) - (P.k (i + 1) : ℝ) := Nat.cast_sub hki_dec.le
              linarith
            have hm_geR : (193 / 200 : ℝ) * (P.k i : ℝ) ≤ ((P.k i - j - 1 : ℕ) : ℝ) := by
              have : (P.k (i + 1) : ℝ) ≤ ((P.k i - j - 1 : ℕ) : ℝ) := by
                exact_mod_cast hm_ge_next
              linarith
            calc ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (P.k i - j - 1)
                ≤ ((Real.exp (495 / 1000 : ℝ) * C_scale)⁻¹) ^ (P.k i - j - 1) :=
                  pow_le_pow_left₀ (by positivity) hinv_lt.le _
              _ = (C_scale⁻¹) ^ (P.k i - j - 1) *
                    Real.exp (-((P.k i - j - 1 : ℕ) : ℝ) * (495 / 1000 : ℝ)) := by
                  rw [mul_inv, mul_pow, ← Real.exp_neg, ← Real.exp_nat_mul]
                  ring_nf
              _ ≤ C_scale⁻¹ * Real.exp (-(477 / 1000 : ℝ) * (P.k i : ℝ)) := by
                  have hCinv_le : (C_scale⁻¹) ^ (P.k i - j - 1) ≤ C_scale⁻¹ := by
                    have hCinv_le1 : C_scale⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hC
                    have hpow := pow_le_pow_of_le_one (by positivity : 0 ≤ C_scale⁻¹) hCinv_le1 hm_ge1
                    simpa using hpow
                  have hexp_le : Real.exp (-((P.k i - j - 1 : ℕ) : ℝ) * (495 / 1000 : ℝ)) ≤
                      Real.exp (-(477 / 1000 : ℝ) * (P.k i : ℝ)) := by
                    apply Real.exp_le_exp.2
                    nlinarith
                  gcongr
          have h1mc : 0 ≤ 1 / (1 - P.c) := by positivity
          have hq0 : 0 ≤ P.q := P.hq0.le
          calc ∑ A ∈ indepSets st.V st.ℋ,
                thinLaw st.V st.ℋ ρ_t γ_tp1 A *
                  coverWeight P.q ((cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1))
                    ρ_t γ_tp1 P.c A).filter fun I => I.card = P.k i - j)
              ≤ (1 / (1 - P.c)) *
                  min (binomLe st.V.card j : ℝ)
                    ((maxDeg (bucketEdges P st.𝒢 i) : ℝ) * (binomLe (P.k i - 1) j : ℝ)) *
                  ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (P.k i - j - 1) * P.q *
                  expectedBlocked st.V st.ℋ ρ_t := huc
            _ ≤ (1 / (1 - P.c)) * (binomLe st.V.card j : ℝ) *
                  ((1 - γ_tp1 * ρ_t) / (P.c * γ_tp1 * (ρ_t / P.q))) ^ (P.k i - j - 1) * P.q *
                  expectedBlocked st.V st.ℋ ρ_t := by
                have hmin : min (binomLe st.V.card j : ℝ)
                    ((maxDeg (bucketEdges P st.𝒢 i) : ℝ) * (binomLe (P.k i - 1) j : ℝ)) ≤
                    (binomLe st.V.card j : ℝ) := min_le_left _ _
                gcongr
            _ ≤ (1 / (1 - P.c)) * (2 * Real.exp ((2 / 5 : ℝ) * (P.k i : ℝ))) *
                  (C_scale⁻¹ * Real.exp (-(477 / 1000 : ℝ) * (P.k i : ℝ))) * P.q *
                  expectedBlocked st.V st.ℋ ρ_t := by
                gcongr
            _ = (1 / (1 - P.c)) * (2 * C_scale⁻¹ * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ))) *
                  P.q * expectedBlocked st.V st.ℋ ρ_t := by
                have hexp : Real.exp ((2 / 5 : ℝ) * (P.k i : ℝ)) *
                    Real.exp (-(477 / 1000 : ℝ) * (P.k i : ℝ)) =
                    Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ)) := by
                  rw [← Real.exp_add]; congr 1; ring
                calc (1 / (1 - P.c)) * (2 * Real.exp ((2 / 5 : ℝ) * (P.k i : ℝ))) *
                      (C_scale⁻¹ * Real.exp (-(477 / 1000 : ℝ) * (P.k i : ℝ))) * P.q *
                      expectedBlocked st.V st.ℋ ρ_t
                    = (1 / (1 - P.c)) * (2 * C_scale⁻¹ *
                        (Real.exp ((2 / 5 : ℝ) * (P.k i : ℝ)) *
                          Real.exp (-(477 / 1000 : ℝ) * (P.k i : ℝ)))) * P.q *
                        expectedBlocked st.V st.ℋ ρ_t := by ring
                  _ = _ := by rw [hexp]
      _ = ((P.k i - P.k (i + 1) : ℕ) : ℝ) *
            ((1 / (1 - P.c)) * (2 * C_scale⁻¹ * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ))) *
              P.q * expectedBlocked st.V st.ℋ ρ_t) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ((7 / 200 : ℝ) * (P.k i : ℝ)) *
            ((1 / (1 - P.c)) * (2 * C_scale⁻¹ * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ))) *
              P.q * expectedBlocked st.V st.ℋ ρ_t) := by
          have hfr := (hk_frac i hi').le
          have h1mc : 0 ≤ 1 / (1 - P.c) := by positivity
          have hq0 : 0 ≤ P.q := P.hq0.le
          gcongr
      _ = (1 / (1 - P.c)) * ((7 / 200 : ℝ) * (P.k i : ℝ)) *
            (2 * C_scale⁻¹ * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ))) *
            P.q * expectedBlocked st.V st.ℋ ρ_t := by ring
  have hsum_sw := switching_sum_bound P.hs1 P.hk_dec hKf_pos hk_gt_Kf hk_ge635
  have hcoeff_le :
      (∑ i ∈ Finset.range P.s,
        (1 / (1 - P.c)) * ((7 / 200 : ℝ) * (P.k i : ℝ)) *
          (2 * C_scale⁻¹ * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ)))) ≤
        P.d_sw / (P.T : ℝ) := by
    have hpull :
        (∑ i ∈ Finset.range P.s,
          (1 / (1 - P.c)) * ((7 / 200 : ℝ) * (P.k i : ℝ)) *
            (2 * C_scale⁻¹ * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ)))) =
          C_scale⁻¹ * ∑ i ∈ Finset.range P.s,
            (1 / (1 - Real.exp (-(19 / 6 : ℝ)))) * ((7 / 200 : ℝ) * (P.k i : ℝ)) *
              (2 * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [hc]; ring
    rw [hpull]
    calc C_scale⁻¹ * ∑ i ∈ Finset.range P.s,
            (1 / (1 - Real.exp (-(19 / 6 : ℝ)))) * ((7 / 200 : ℝ) * (P.k i : ℝ)) *
              (2 * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ)))
        ≤ C_scale⁻¹ * ((1e-14 : ℝ) / (2 * K_floor)) :=
          mul_le_mul_of_nonneg_left hsum_sw (by positivity)
      _ = ((1e-14 : ℝ) / C_scale) / (2 * K_floor) := by ring
      _ ≤ P.d_sw / (2 * K_floor) := div_le_div_of_nonneg_right hsw (by positivity)
      _ ≤ P.d_sw / (P.T : ℝ) := by
          have hT_pos : (0 : ℝ) < (P.T : ℝ) := by
            exact_mod_cast (show 0 < P.T by have := P.hT1; omega)
          exact div_le_div_of_nonneg_left P.hd0.le hT_pos hT_lt_2Kf.le
  calc ∑ i ∈ Finset.range P.s,
        ∑ A ∈ indepSets st.V st.ℋ,
          thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            coverWeight P.q (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)
      ≤ ∑ i ∈ Finset.range P.s,
          (1 / (1 - P.c)) * ((7 / 200 : ℝ) * (P.k i : ℝ)) *
            (2 * C_scale⁻¹ * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ))) *
            P.q * expectedBlocked st.V st.ℋ ρ_t := Finset.sum_le_sum hbucket
    _ = (∑ i ∈ Finset.range P.s,
          (1 / (1 - P.c)) * ((7 / 200 : ℝ) * (P.k i : ℝ)) *
            (2 * C_scale⁻¹ * Real.exp (-(77 / 1000 : ℝ) * (P.k i : ℝ)))) *
          (P.q * expectedBlocked st.V st.ℋ ρ_t) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ (P.d_sw / (P.T : ℝ)) * (P.q * expectedBlocked st.V st.ℋ ρ_t) :=
        mul_le_mul_of_nonneg_right hcoeff_le (mul_nonneg P.hq0.le hB_nn)
    _ = (P.d_sw / (P.T : ℝ)) * P.q * expectedBlocked st.V st.ℋ ρ_t := by ring

private lemma global_unresolved_bound
    (P : PassSpec α) {st₀ : TreeState α} (hst₀ : st₀.Valid P)
    {K_floor : ℝ}
    (hVcard4 : 4 ≤ P.V₀.card)
    (hcβ : P.c / P.β = Real.exp (-(2 / 3 : ℝ)))
    (hΛ_pos : 0 < Real.log (P.V₀.card : ℝ))
    (hKf_gt : (6341 / 10 : ℝ) < K_floor)
    (hT_abel : ((P.s - 1 : ℕ) : ℝ) +
      (5 / 2 : ℝ) * Real.log (P.V₀.card : ℝ) *
        Real.log (Real.exp 1 * (P.k 0 : ℝ) / (P.k (P.s - 1) : ℝ)) < (P.T : ℝ))
    (hT_lt_2Kf : (P.T : ℝ) < 2 * K_floor)
    (hk_gt_Kf : ∀ i < P.s, K_floor < (P.k i : ℝ))
    (hk_ge635 : ∀ i < P.s, 635 ≤ P.k i)
    (hk_frac : ∀ i < P.s, ((P.k i - P.k (i + 1) : ℕ) : ℝ) < (7 / 200 : ℝ) * (P.k i : ℝ)) :
    let Λ := Real.log (P.V₀.card : ℝ)
    stepUnresolved P 0 st₀ ≤
      4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
        (1 - Real.exp (-(1 / 20 : ℝ) * Λ)) := by
  intro Λ
  have hKf_pos : 0 < K_floor := by linarith
  have hV_pos : (0 : ℝ) < (P.V₀.card : ℝ) := by exact_mod_cast (show 0 < P.V₀.card by omega)
  set ε_step : ℝ := Real.exp (-(7 / 100 : ℝ) * K_floor)
  have hstall_cond : ∀ r < P.s,
      Real.exp ((21 / 50 : ℝ) * (P.k r : ℝ)) *
        ((binomLe (P.k r) (P.k r - P.k (r + 1)) : ℝ) * (P.c / P.β) ^ P.k (r + 1)) ≤ ε_step := by
    intro r hr
    rw [hcβ]
    have hdec_r : P.k (r + 1) ≤ P.k r := (P.hk_dec r hr).le
    have hstep := stall_step_decay_global hdec_r (hk_frac r hr)
    have hkr_gt : K_floor < (P.k r : ℝ) := hk_gt_Kf r hr
    calc Real.exp ((21 / 50 : ℝ) * (P.k r : ℝ)) *
          ((binomLe (P.k r) (P.k r - P.k (r + 1)) : ℝ) *
            (Real.exp (-(2 / 3 : ℝ))) ^ P.k (r + 1))
        ≤ Real.exp ((21 / 50 : ℝ) * (P.k r : ℝ)) *
            Real.exp (-(49 / 100 : ℝ) * (P.k r : ℝ)) :=
          mul_le_mul_of_nonneg_left hstep (Real.exp_pos _).le
      _ = Real.exp (-(7 / 100 : ℝ) * (P.k r : ℝ)) := by
          rw [← Real.exp_add]; congr 1; ring
      _ ≤ Real.exp (-(7 / 100 : ℝ) * K_floor) := by
          apply Real.exp_le_exp.2
          linarith
  have hunres := unresolved_le_of_abel_stall P (21 / 50 : ℝ) Λ (5 / 2 : ℝ) ε_step
    (by norm_num) hΛ_pos (by norm_num) (Real.exp_pos _).le hT_abel hstall_cond hst₀
  have hexp_eps_le2 : ∀ t₀ ∈ Finset.range P.T, Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ)) ≤ 2 := by
    intro t₀ _
    have hTt₀ : ((P.T - t₀ : ℕ) : ℝ) ≤ (P.T : ℝ) := by exact_mod_cast Nat.sub_le P.T t₀
    have harg_le : ε_step * ((P.T - t₀ : ℕ) : ℝ) ≤ Real.log 2 := by
      have hcube := Real.pow_div_factorial_le_exp ((7 / 100 : ℝ) * K_floor) (by positivity) 3
      have hfact : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [hfact] at hcube
      have hKf2 : (6341 / 10 : ℝ) ^ 2 ≤ K_floor ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hKf_gt.le 2
      have h4Kf : 4 * K_floor ≤ Real.exp ((7 / 100 : ℝ) * K_floor) := by
        have hnum : (4 : ℝ) ≤ (7 / 100 : ℝ) ^ 3 / 6 * (6341 / 10 : ℝ) ^ 2 := by norm_num
        have h1 : (4 : ℝ) ≤ (7 / 100 : ℝ) ^ 3 / 6 * K_floor ^ 2 := by
          have : (7 / 100 : ℝ) ^ 3 / 6 * (6341 / 10 : ℝ) ^ 2 ≤
              (7 / 100 : ℝ) ^ 3 / 6 * K_floor ^ 2 := by gcongr
          linarith
        have h2 : 4 * K_floor ≤ ((7 / 100 : ℝ) * K_floor) ^ 3 / 6 := by
          have heq : ((7 / 100 : ℝ) * K_floor) ^ 3 / 6 =
              ((7 / 100 : ℝ) ^ 3 / 6 * K_floor ^ 2) * K_floor := by ring
          rw [heq]
          nlinarith
        linarith
      have hhalf : 2 * K_floor * ε_step ≤ 1 / 2 := by
        simp only [ε_step]
        rw [show -(7 / 100 : ℝ) * K_floor = -((7 / 100 : ℝ) * K_floor) by ring, Real.exp_neg,
          ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
        linarith
      have hlog2 : (1 / 2 : ℝ) < Real.log 2 := by linarith [log_two_gt]
      calc ε_step * ((P.T - t₀ : ℕ) : ℝ)
          ≤ ε_step * (P.T : ℝ) := mul_le_mul_of_nonneg_left hTt₀ (Real.exp_pos _).le
        _ ≤ ε_step * (2 * K_floor) := mul_le_mul_of_nonneg_left hT_lt_2Kf.le (Real.exp_pos _).le
        _ = 2 * K_floor * ε_step := by ring
        _ ≤ 1 / 2 := hhalf
        _ ≤ Real.log 2 := hlog2.le
    calc Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ))
        ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 harg_le
      _ = 2 := Real.exp_log (by norm_num)
  have hinner : ∀ t₀ ∈ Finset.range P.T,
      ∑ j' ∈ Finset.range P.s,
        (binomLe P.V₀.card (P.k j') : ℝ) *
          Real.exp (-((21 / 50 : ℝ) * (5 / 2 : ℝ) * (P.k j' : ℝ) * Λ)) *
          Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ)) ≤
        2 * ∑ j' ∈ Finset.range P.s, Real.exp (-((1 / 20 : ℝ) * Λ) * (P.k j' : ℝ)) := by
    intro t₀ ht₀
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun j' hj' => ?_
    have hj'_lt : j' < P.s := Finset.mem_range.1 hj'
    have hkj'_ge2 : 2 ≤ P.k j' := by
      have := hk_ge635 j' hj'_lt; omega
    have hbin : (binomLe P.V₀.card (P.k j') : ℝ) ≤ Real.exp ((P.k j' : ℝ) * Λ) := by
      calc (binomLe P.V₀.card (P.k j') : ℝ)
          ≤ (P.V₀.card : ℝ) ^ (P.k j') := binomLe_le_pow_of_ge_four hVcard4 hkj'_ge2
        _ = Real.exp ((P.k j' : ℝ) * Λ) := by
            rw [← Real.exp_log hV_pos, ← Real.exp_nat_mul]
    have hexp_comb : Real.exp ((P.k j' : ℝ) * Λ) *
        Real.exp (-((21 / 50 : ℝ) * (5 / 2 : ℝ) * (P.k j' : ℝ) * Λ)) =
        Real.exp (-((1 / 20 : ℝ) * Λ) * (P.k j' : ℝ)) := by
      rw [← Real.exp_add]; congr 1; ring
    calc (binomLe P.V₀.card (P.k j') : ℝ) *
          Real.exp (-((21 / 50 : ℝ) * (5 / 2 : ℝ) * (P.k j' : ℝ) * Λ)) *
          Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ))
        ≤ Real.exp ((P.k j' : ℝ) * Λ) *
            Real.exp (-((21 / 50 : ℝ) * (5 / 2 : ℝ) * (P.k j' : ℝ) * Λ)) * 2 := by
          gcongr
          exact hexp_eps_le2 t₀ ht₀
      _ = 2 * Real.exp (-((1 / 20 : ℝ) * Λ) * (P.k j' : ℝ)) := by
          rw [hexp_comb]; ring
  have hgeom := geom_sum_decreasing_exp P.hs1 P.hk_dec (a := (1 / 20 : ℝ) * Λ) (b := K_floor)
    (by positivity) (hk_gt_Kf (P.s - 1) (by have := P.hs1; omega)).le
  have hsum_nn : 0 ≤ ∑ j' ∈ Finset.range P.s, Real.exp (-((1 / 20 : ℝ) * Λ) * (P.k j' : ℝ)) :=
    Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  calc stepUnresolved P 0 st₀
      ≤ ∑ t₀ ∈ Finset.range P.T,
          ∑ j' ∈ Finset.range P.s,
            (binomLe P.V₀.card (P.k j') : ℝ) *
              Real.exp (-((21 / 50 : ℝ) * (5 / 2 : ℝ) * (P.k j' : ℝ) * Λ)) *
              Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ)) := hunres
    _ ≤ ∑ _t₀ ∈ Finset.range P.T,
          (2 * ∑ j' ∈ Finset.range P.s, Real.exp (-((1 / 20 : ℝ) * Λ) * (P.k j' : ℝ))) :=
        Finset.sum_le_sum hinner
    _ = (P.T : ℝ) * (2 * ∑ j' ∈ Finset.range P.s, Real.exp (-((1 / 20 : ℝ) * Λ) * (P.k j' : ℝ))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ ≤ (2 * K_floor) *
          (2 * ∑ j' ∈ Finset.range P.s, Real.exp (-((1 / 20 : ℝ) * Λ) * (P.k j' : ℝ))) := by
        gcongr
    _ = (4 * K_floor) *
          ∑ j' ∈ Finset.range P.s, Real.exp (-((1 / 20 : ℝ) * Λ) * (P.k j' : ℝ)) := by ring
    _ ≤ (4 * K_floor) *
          (Real.exp (-((1 / 20 : ℝ) * Λ) * K_floor) / (1 - Real.exp (-((1 / 20 : ℝ) * Λ)))) :=
        mul_le_mul_of_nonneg_left hgeom (by positivity)
    _ = 4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
          (1 - Real.exp (-(1 / 20 : ℝ) * Λ)) := by
        have heq1 : -((1 / 20 : ℝ) * Λ) * K_floor = -(1 / 20 : ℝ) * K_floor * Λ := by ring
        have heq2 : -((1 / 20 : ℝ) * Λ) = -(1 / 20 : ℝ) * Λ := by ring
        rw [heq1, heq2]; ring

/-! ## Bucket Sequence & Step Count Construction -/

private noncomputable def globalBucketSeq (r₀ : ℕ) (α_step : ℝ) : ℕ → ℕ
  | 0 => r₀
  | i + 1 => Nat.floor (α_step * (globalBucketSeq r₀ α_step i : ℝ))

private lemma exists_global_bucket_params
    {r₀ : ℕ} {Λ K_floor : ℝ}
    (hr₀_pos : (0 : ℝ) < (r₀ : ℝ))
    (hΛ_gt : (12261 / 1000 : ℝ) < Λ)
    (hlog_er₀ : (13261 / 1000 : ℝ) < Real.log (Real.exp 1 * (r₀ : ℝ)))
    (hKfloor : (39 / 10 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ)) ≤ K_floor)
    (hKf_gt : (6341 / 10 : ℝ) < K_floor)
    (hr_large : K_floor < (r₀ : ℝ)) :
    let α_step := 1 - 2 / (5 * Λ)
    let k_seq := globalBucketSeq r₀ α_step
    ∃ s T : ℕ,
      1 ≤ s ∧ 1 ≤ T ∧
      (k_seq s : ℝ) ≤ K_floor ∧
      613 ≤ k_seq s ∧
      (∀ i < s, K_floor < (k_seq i : ℝ)) ∧
      (∀ i < s, k_seq (i + 1) < k_seq i) ∧
      (∀ i < s, 635 ≤ k_seq i) ∧
      (∀ i < s, α_step * (k_seq i : ℝ) - 1 < (k_seq (i + 1) : ℝ)) ∧
      (∀ i < s, ((k_seq i - k_seq (i + 1) : ℕ) : ℝ) < (7 / 200 : ℝ) * (k_seq i : ℝ)) ∧
      (((s - 1 : ℕ) : ℝ) +
        (5 / 2 : ℝ) * Λ * Real.log (Real.exp 1 * (k_seq 0 : ℝ) / (k_seq (s - 1) : ℝ)) < (T : ℝ)) ∧
      (T : ℝ) < 5 * Λ * Real.log (Real.exp 1 * (r₀ : ℝ)) ∧
      (T : ℝ) < 2 * K_floor := by
  intro α_step k_seq
  have hΛ_pos : 0 < Λ := by linarith
  have hα_pos : 0 < α_step := by
    simp only [α_step]
    have : 2 / (5 * Λ) < 1 := by rw [div_lt_one (by positivity)]; linarith
    linarith
  have hk0 : k_seq 0 = r₀ := rfl
  have hk_succ_le : ∀ i, (k_seq (i + 1) : ℝ) ≤ α_step * (k_seq i : ℝ) := fun i =>
    Nat.floor_le (by positivity)
  have hk_succ_gt : ∀ i, α_step * (k_seq i : ℝ) - 1 < (k_seq (i + 1) : ℝ) := fun i => by
    have := Nat.lt_floor_add_one (α_step * (k_seq i : ℝ))
    change α_step * (k_seq i : ℝ) - 1 < (Nat.floor (α_step * (k_seq i : ℝ)) : ℝ)
    linarith
  have hk_dec_of_gt : ∀ i, K_floor < (k_seq i : ℝ) → k_seq (i + 1) < k_seq i := by
    intro i hi
    have hdrop : (1 : ℝ) < (2 / (5 * Λ)) * (k_seq i : ℝ) := by
      have h1 : (2 / (5 * Λ)) * ((39 / 10 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ))) <
          (2 / (5 * Λ)) * (k_seq i : ℝ) :=
        mul_lt_mul_of_pos_left (by linarith) (by positivity)
      have h2 : (2 / (5 * Λ)) * ((39 / 10 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ))) =
          (39 / 25 : ℝ) * Real.log (Real.exp 1 * (r₀ : ℝ)) := by
        field_simp; ring
      rw [h2] at h1
      linarith
    have hltR : (k_seq (i + 1) : ℝ) < (k_seq i : ℝ) := by
      have hle := hk_succ_le i
      simp only [α_step] at hle
      linarith
    exact_mod_cast hltR
  have hex_stop : ∃ i, (k_seq i : ℝ) ≤ K_floor := by
    by_contra hno
    push Not at hno
    have hdesc : ∀ n, k_seq n + n ≤ r₀ := by
      intro n
      induction n with
      | zero => simp [hk0]
      | succ n ih =>
        have hlt := hk_dec_of_gt n (hno n)
        omega
    have := hdesc (r₀ + 1)
    omega
  classical
  set s : ℕ := Nat.find hex_stop
  have hks_le : (k_seq s : ℝ) ≤ K_floor := Nat.find_spec hex_stop
  have hk_gt_Kf : ∀ i < s, K_floor < (k_seq i : ℝ) := fun i hi =>
    lt_of_not_ge (Nat.find_min hex_stop hi)
  have hs1 : 1 ≤ s := by
    by_contra h0
    have hs0 : s = 0 := by omega
    rw [hs0, hk0] at hks_le
    linarith
  have hk_dec : ∀ i < s, k_seq (i + 1) < k_seq i := fun i hi =>
    hk_dec_of_gt i (hk_gt_Kf i hi)
  have hk_ge635 : ∀ i < s, 635 ≤ k_seq i := by
    intro i hi
    have hgt : (6341 / 10 : ℝ) < (k_seq i : ℝ) := lt_trans hKf_gt (hk_gt_Kf i hi)
    by_contra hlt
    have hle : (k_seq i : ℝ) ≤ 634 := by exact_mod_cast (show k_seq i ≤ 634 by omega)
    linarith
  have hks_ge613 : 613 ≤ k_seq s := by
    have hprev : (6341 / 10 : ℝ) < (k_seq (s - 1) : ℝ) :=
      lt_trans hKf_gt (hk_gt_Kf (s - 1) (by omega))
    have hstep := hk_succ_gt (s - 1)
    rw [show s - 1 + 1 = s by omega] at hstep
    have hα_lb : (1 - 2 / (5 * (12261 / 1000 : ℝ))) < α_step := by
      simp only [α_step]
      have : 2 / (5 * Λ) < 2 / (5 * (12261 / 1000 : ℝ)) := by gcongr
      linarith
    have hprod : (1 - 2 / (5 * (12261 / 1000 : ℝ))) * (6341 / 10 : ℝ) <
        α_step * (k_seq (s - 1) : ℝ) := by gcongr
    have hnum : (612 : ℝ) < (1 - 2 / (5 * (12261 / 1000 : ℝ))) * (6341 / 10 : ℝ) - 1 := by
      norm_num
    have hgt612 : (612 : ℝ) < (k_seq s : ℝ) := by linarith
    by_contra hlt
    have hle : (k_seq s : ℝ) ≤ 612 := by exact_mod_cast (show k_seq s ≤ 612 by omega)
    linarith
  have hk_frac : ∀ i < s, ((k_seq i - k_seq (i + 1) : ℕ) : ℝ) < (7 / 200 : ℝ) * (k_seq i : ℝ) := by
    intro i hi
    have hdec := hk_dec i hi
    have hcast : ((k_seq i - k_seq (i + 1) : ℕ) : ℝ) = (k_seq i : ℝ) - (k_seq (i + 1) : ℝ) :=
      Nat.cast_sub hdec.le
    have hgt := hk_succ_gt i
    simp only [α_step] at hgt
    have hki635 : (635 : ℝ) ≤ (k_seq i : ℝ) := by exact_mod_cast hk_ge635 i hi
    have h1 : 2 / (5 * Λ) < 2 / (5 * (12261 / 1000 : ℝ)) := by gcongr
    have h2 : (2 / (5 * Λ)) * (k_seq i : ℝ) < (2 / (5 * (12261 / 1000 : ℝ))) * (k_seq i : ℝ) :=
      mul_lt_mul_of_pos_right h1 (by linarith)
    have h3 : (2 / (5 * (12261 / 1000 : ℝ))) * (k_seq i : ℝ) + 1 ≤
        (7 / 200 : ℝ) * (k_seq i : ℝ) := by linarith
    linarith
  have hk_exp_decay : ∀ m, (k_seq m : ℝ) ≤ Real.exp (-(m : ℝ) * (2 / (5 * Λ))) * (r₀ : ℝ) := by
    intro m
    induction m with
    | zero => simp [hk0]
    | succ m ih =>
      have hα_exp : α_step ≤ Real.exp (-(2 / (5 * Λ))) := by
        simp only [α_step]
        have := Real.add_one_le_exp (-(2 / (5 * Λ)))
        linarith
      calc (k_seq (m + 1) : ℝ)
          ≤ α_step * (k_seq m : ℝ) := hk_succ_le m
        _ ≤ Real.exp (-(2 / (5 * Λ))) * (Real.exp (-(m : ℝ) * (2 / (5 * Λ))) * (r₀ : ℝ)) := by
            gcongr
        _ = Real.exp (-((m + 1 : ℕ) : ℝ) * (2 / (5 * Λ))) * (r₀ : ℝ) := by
            rw [← mul_assoc, ← Real.exp_add]
            congr 2; push_cast; ring
  have hs_sub_le : ((s - 1 : ℕ) : ℝ) ≤
      (5 / 2 : ℝ) * Λ * Real.log ((r₀ : ℝ) / (k_seq (s - 1) : ℝ)) := by
    have hdec_sm1 := hk_exp_decay (s - 1)
    have hk_sm1_pos : (0 : ℝ) < (k_seq (s - 1) : ℝ) := by
      have := hk_ge635 (s - 1) (by omega)
      exact_mod_cast (show 0 < k_seq (s - 1) by omega)
    have hexp_le : Real.exp (((s - 1 : ℕ) : ℝ) * (2 / (5 * Λ))) ≤
        (r₀ : ℝ) / (k_seq (s - 1) : ℝ) := by
      rw [le_div_iff₀ hk_sm1_pos]
      have hmul := mul_le_mul_of_nonneg_left hdec_sm1
        (Real.exp_pos (((s - 1 : ℕ) : ℝ) * (2 / (5 * Λ)))).le
      have hcancel : Real.exp (((s - 1 : ℕ) : ℝ) * (2 / (5 * Λ))) *
          (Real.exp (-((s - 1 : ℕ) : ℝ) * (2 / (5 * Λ))) * (r₀ : ℝ)) = (r₀ : ℝ) := by
        rw [← mul_assoc, ← Real.exp_add]; simp
      linarith
    have hlog_le := (Real.le_log_iff_exp_le (by positivity : 0 < (r₀ : ℝ) / (k_seq (s - 1) : ℝ))).2 hexp_le
    have h52 : ((s - 1 : ℕ) : ℝ) = (5 / 2 : ℝ) * Λ * (((s - 1 : ℕ) : ℝ) * (2 / (5 * Λ))) := by
      field_simp
    rw [h52]
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  set T : ℕ := s + Nat.floor ((5 / 2 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ) / (k_seq (s - 1) : ℝ)))
  have hT1 : 1 ≤ T := by omega
  have hT_abel : ((s - 1 : ℕ) : ℝ) +
      (5 / 2 : ℝ) * Λ * Real.log (Real.exp 1 * (k_seq 0 : ℝ) / (k_seq (s - 1) : ℝ)) < (T : ℝ) := by
    rw [hk0]
    have hfl := Nat.lt_floor_add_one
      ((5 / 2 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ) / (k_seq (s - 1) : ℝ)))
    have hTcast : (T : ℝ) = ((s - 1 : ℕ) : ℝ) + 1 +
        (Nat.floor ((5 / 2 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ) / (k_seq (s - 1) : ℝ))) : ℝ) := by
      have : T = (s - 1) + 1 + Nat.floor ((5 / 2 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ) / (k_seq (s - 1) : ℝ))) := by
        omega
      exact_mod_cast this
    linarith only [hfl, hTcast]
  have hT_lt_5 : (T : ℝ) < 5 * Λ * Real.log (Real.exp 1 * (r₀ : ℝ)) := by
    have hk_sm1_ge635 : (635 : ℝ) ≤ (k_seq (s - 1) : ℝ) := by
      exact_mod_cast hk_ge635 (s - 1) (by omega)
    have hk_sm1_pos : (0 : ℝ) < (k_seq (s - 1) : ℝ) := by linarith only [hk_sm1_ge635]
    have hlog_sm1_pos : 0 < Real.log (k_seq (s - 1) : ℝ) :=
      Real.log_pos (by linarith only [hk_sm1_ge635])
    have harg_nonneg : 0 ≤ (5 / 2 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ) / (k_seq (s - 1) : ℝ)) := by
      have hge1 : (1 : ℝ) ≤ Real.exp 1 * (r₀ : ℝ) / (k_seq (s - 1) : ℝ) := by
        rw [one_le_div hk_sm1_pos]
        have hk_le_r0 : k_seq (s - 1) ≤ r₀ := by
          have : ∀ m ≤ s - 1, k_seq m ≤ r₀ := by
            intro m hm
            induction m with
            | zero => simp [hk0]
            | succ m ih =>
              have := hk_dec m (by omega)
              have := ih (by omega)
              omega
          exact this (s - 1) le_rfl
        have hk_le_r0R : (k_seq (s - 1) : ℝ) ≤ (r₀ : ℝ) := by exact_mod_cast hk_le_r0
        have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith only [exp_one_gt_271]
        nlinarith only [hk_le_r0R, he1, hr₀_pos]
      exact mul_nonneg (by positivity) (Real.log_nonneg hge1)
    have hT_le : (T : ℝ) ≤ (s : ℝ) +
        (5 / 2 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ) / (k_seq (s - 1) : ℝ)) := by
      have hTcast : (T : ℝ) = (s : ℝ) +
          (Nat.floor ((5 / 2 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ) / (k_seq (s - 1) : ℝ))) : ℝ) := by
        exact_mod_cast rfl
      rw [hTcast]
      linarith only [Nat.floor_le harg_nonneg]
    have hs_eq : (s : ℝ) = 1 + ((s - 1 : ℕ) : ℝ) := by
      have : s = 1 + (s - 1) := by omega
      exact_mod_cast this
    have hlog1 : Real.log ((r₀ : ℝ) / (k_seq (s - 1) : ℝ)) =
        Real.log (Real.exp 1 * (r₀ : ℝ)) - 1 - Real.log (k_seq (s - 1) : ℝ) := by
      rw [Real.log_div hr₀_pos.ne' hk_sm1_pos.ne',
        Real.log_mul (Real.exp_pos 1).ne' hr₀_pos.ne', Real.log_exp]
      ring
    have hlog2 : Real.log (Real.exp 1 * (r₀ : ℝ) / (k_seq (s - 1) : ℝ)) =
        Real.log (Real.exp 1 * (r₀ : ℝ)) - Real.log (k_seq (s - 1) : ℝ) := by
      rw [Real.log_div (by positivity) hk_sm1_pos.ne']
    nlinarith only [hT_le, hs_eq, hs_sub_le, hlog1, hlog2, hΛ_gt, hlog_sm1_pos]
  have hT_lt_2Kf : (T : ℝ) < 2 * K_floor := by
    have : (5 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ)) <
        2 * ((39 / 10 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ))) := by
      nlinarith only [hΛ_gt, hlog_er₀]
    linarith only [this, hT_lt_5, hKfloor]
  exact ⟨s, T, hs1, hT1, hks_le, hks_ge613, hk_gt_Kf, hk_dec, hk_ge635,
    fun i _ => hk_succ_gt i, hk_frac, hT_abel, hT_lt_5, hT_lt_2Kf⟩

/-! ## Main Theorem: Proposition 4.3(a) -/

/-- Proposition 4.3(a) (Global vertex-count regime, parameterized for Theorems 1.1(a)–(b)):
for an antichain $\mathcal{F}$ on $V$ with $211{,}386 \le r_0 \le |V|$, $\rho_0 \in (0, 2/3)$,
$K_{\mathrm{floor}} := \frac{2}{3 K_{\mathrm{sr}}} \frac{\rho_0}{q} \in [3.9 \Lambda \ln(e r_0), r_0)$,
and $\rho_0 / q \ge 585 C_{\mathrm{scale}} \Lambda \ln(e r_0)$ with $d_{\mathrm{sw}} \ge 10^{-14} / C_{\mathrm{scale}}$,
$$\tau_q(\mathcal{F}) \le M(K_{\mathrm{sr}}) q (1 + d_{\mathrm{sw}})(B_{\rho_0}(\mathcal{F}) + \widetilde{D}(\mathcal{F}, \rho_0))
  + \frac{4 K_{\mathrm{floor}} e^{-\frac{1}{20} K_{\mathrm{floor}} \Lambda}}{1 - e^{-\frac{1}{20} \Lambda}} q.$$ -/
theorem backward_global_bound
    {V : Finset α} {ℱ : Finset (Finset α)} {r₀ : ℕ} {ρ₀ q K_sr d_sw C_scale : ℝ}
    (hℱ : IsAntichainOn V ℱ)
    (hr₀ : 211386 ≤ r₀) (hrN : r₀ ≤ V.card) (hbound : ∀ E ∈ ℱ, E.card ≤ r₀)
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 2 / 3) (hq : 0 < q)
    (hK : 30 ≤ K_sr) (hd0 : 0 < d_sw) (hd1 : d_sw ≤ 1 / 100)
    (hC : 1 ≤ C_scale)
    (hL : 585 * C_scale * Real.log (V.card : ℝ) * Real.log (Real.exp 1 * (r₀ : ℝ)) ≤ ρ₀ / q)
    (hKfloor : (39 / 10 : ℝ) * Real.log (V.card : ℝ) * Real.log (Real.exp 1 * (r₀ : ℝ)) ≤
      ((2 / 3 : ℝ) / K_sr) * (ρ₀ / q))
    (hr_large : ((2 / 3 : ℝ) / K_sr) * (ρ₀ / q) < (r₀ : ℝ))
    (hsw : (1e-14 : ℝ) / C_scale ≤ d_sw) :
    let K_floor := ((2 / 3 : ℝ) / K_sr) * (ρ₀ / q)
    let Λ := Real.log (V.card : ℝ)
    minCoverWeight V ℱ q ≤
      smallEdgeMult K_sr * q *
        ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
      (4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
        (1 - Real.exp (-(1 / 20 : ℝ) * Λ))) * q := by
  intro K_floor Λ
  -- Step 1: Numeric lower bounds on Λ, log(e * r₀), K_floor, and q < 1
  have hr₀_pos : (0 : ℝ) < (r₀ : ℝ) := by exact_mod_cast (show 0 < r₀ by omega)
  have hlog_r₀ : (12261 / 1000 : ℝ) < Real.log (r₀ : ℝ) := by
    have hle : Real.log (211386 : ℝ) ≤ Real.log (r₀ : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hr₀)
    linarith [log_211386_gt]
  have hΛ_gt : (12261 / 1000 : ℝ) < Λ := by
    have hle : Real.log (r₀ : ℝ) ≤ Real.log (V.card : ℝ) :=
      Real.log_le_log hr₀_pos (by exact_mod_cast hrN)
    linarith
  have hΛ_pos : 0 < Λ := by linarith
  have hlog_er₀ : (13261 / 1000 : ℝ) < Real.log (Real.exp 1 * (r₀ : ℝ)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' hr₀_pos.ne', Real.log_exp]
    linarith
  have hlog_er₀_pos : 0 < Real.log (Real.exp 1 * (r₀ : ℝ)) := by linarith
  have hKf_gt : (6341 / 10 : ℝ) < K_floor := by
    have h1 : (39 / 10 : ℝ) * (12261 / 1000) * (13261 / 1000) <
        (39 / 10 : ℝ) * Λ * Real.log (Real.exp 1 * (r₀ : ℝ)) := by gcongr
    have h2 : (6341 / 10 : ℝ) < (39 / 10 : ℝ) * (12261 / 1000) * (13261 / 1000) := by norm_num
    linarith
  have hKf_pos : 0 < K_floor := by linarith
  have hq1 : q < 1 := by
    have h1 : (1 : ℝ) < 585 * C_scale * Λ * Real.log (Real.exp 1 * (r₀ : ℝ)) := by
      have : (585 : ℝ) * 1 * (12261 / 1000) * (13261 / 1000) ≤
          585 * C_scale * Λ * Real.log (Real.exp 1 * (r₀ : ℝ)) := by gcongr
      linarith
    have h2 : (1 : ℝ) < ρ₀ / q := by linarith
    rw [one_lt_div hq] at h2
    linarith
  -- Step 2–3: Construct bucket sequence, stopping index s, and step count T
  rcases exists_global_bucket_params hr₀_pos hΛ_gt hlog_er₀ hKfloor hKf_gt hr_large with
    ⟨s, T, hs1, hT1, hks_le, hks_ge613, hk_gt_Kf, hk_dec, hk_ge635,
      hk_succ_gt, hk_frac, hT_abel, hT_lt_5, hT_lt_2Kf⟩
  let P : PassSpec α :=
    { V₀ := V
      Δ₀ := maxDeg ℱ
      M₀ := ℱ.card
      s := s
      T := T
      k := globalBucketSeq r₀ (1 - 2 / (5 * Λ))
      ρ₀ := ρ₀
      q := q
      β := Real.exp (-(5 / 2 : ℝ))
      c := Real.exp (-(19 / 6 : ℝ))
      σ := 2 / 3
      K_sr := K_sr
      d_sw := d_sw
      hρ0 := hρ0
      hρ1 := by linarith only [hρ1]
      hq0 := hq
      hq1 := hq1
      hβ0 := Real.exp_pos _
      hβ1 := Real.exp_lt_exp.2 (by norm_num)
      hc0 := Real.exp_pos _
      hcβ := Real.exp_lt_exp.2 (by norm_num)
      hσ0 := by norm_num
      hσ1 := by norm_num
      hσβ := by
        simp only [one_div, ← Real.exp_neg, Real.log_exp]
        norm_num
      hK := by linarith only [hK]
      hd0 := hd0
      hs1 := hs1
      hT1 := hT1
      hk_dec := hk_dec
      hk_pos := by omega
      hks_floor := by
        have hK_nn : 0 ≤ K_sr := by linarith only [hK]
        have h1 : K_sr * (globalBucketSeq r₀ (1 - 2 / (5 * Λ)) s : ℝ) * q ≤ K_sr * K_floor * q := by
          gcongr
        have h2 : K_sr * K_floor * q = (2 / 3 : ℝ) * ρ₀ := by
          simp only [K_floor]
          have hK_ne : K_sr ≠ 0 := by linarith only [hK]
          have hq_ne : q ≠ 0 := hq.ne'
          field_simp
        linarith only [h1, h2] }
  have hst₀_valid : TreeState.Valid P ⟨V, ℱ, ℱ⟩ :=
    ⟨Finset.Subset.refl V, hℱ, Finset.Subset.refl ℱ, hbound, le_rfl, le_rfl⟩
  have hsw_cond := global_switching_cond P (r₀ := r₀) (K_floor := K_floor) (C_scale := C_scale)
    (show 2 ≤ V.card by omega) rfl rfl hC hKf_pos hL hΛ_pos hlog_er₀_pos hT_lt_5 hT_lt_2Kf hsw
    hk_gt_Kf hk_ge635 hk_succ_gt hk_frac
  have hcover := cover_cost_backward_ind P hsw_cond hst₀_valid
  have hcβ_eq : P.c / P.β = Real.exp (-(2 / 3 : ℝ)) := by
    simp only [P, ← Real.exp_sub]
    congr 1; norm_num
  have hunres_bound := global_unresolved_bound P hst₀_valid (K_floor := K_floor)
    (show 4 ≤ V.card by omega) hcβ_eq hΛ_pos hKf_gt hT_abel hT_lt_2Kf hk_gt_Kf hk_ge635 hk_frac
  calc minCoverWeight V ℱ q
      ≤ smallEdgeMult K_sr * q *
          ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
        q * stepUnresolved P 0 ⟨V, ℱ, ℱ⟩ := hcover
    _ ≤ smallEdgeMult K_sr * q *
          ((1 + d_sw) * (expectedBlocked V ℱ ρ₀ + hcSlack V ℱ ρ₀)) +
        (4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
          (1 - Real.exp (-(1 / 20 : ℝ) * Λ))) * q := by
        have := mul_le_mul_of_nonneg_left hunres_bound hq.le
        linarith only [this]

end BackwardGlobalSection

end OneDensityUniversality
