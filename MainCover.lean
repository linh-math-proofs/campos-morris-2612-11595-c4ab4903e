module

public import Components
public import SmallEdge
public import ParkPham
public import HarrisThinning
public import BackwardGlobal
public import BackwardLocal

/-!
# MainCover: Theorem 1.1(a)–(b) ($\delta$-Free Component-Localized, Local-Degree, and Linear-$r_0$ Hypergraph Cover-Probability Inequality & Exact Prefactor $c_* = 1$)

Formalizes Sections 4.3–4.4 (Theorem 1.1(a)–(b)):
- `exists_harris_uMVT_density`: plain 1D Lagrange MVT selection of $\rho_0 \in (\alpha_{\mathrm{cut}} p_0, p_0)$
  for the Harris branch.
- `exists_sqrt_uMVT_density`: plain 1D Lagrange MVT selection of $\rho_0 \in (\alpha_{\mathrm{cut}}^2 p, p_0)$
  on $F(t) = t^{-1} h_{\mathcal{F}_0}(t^2)$ yielding $B_{\rho_0} + \widetilde{D}_{\rho_0} \le \frac{1}{1 - \alpha_{\mathrm{cut}}} \frac{M_p}{-\ln(1 - p)}$.
- `cover_probability_ineq_a` & `cover_probability_ineq_a_exp` (Theorem 1.1(a)): full 4-regime
  component-localized + Harris $\frac{2}{3}$-prefactor bound with $C_0 = 6{,}500$.
- `cover_probability_ineq_global_exp`: global specialization at $6{,}500 (\ln N)\ln(e r)$ used by
  Section 5.1 (`Universality.lean`).
- `cover_probability_ineq_b` (Theorem 1.1(b)): exact asymptotic prefactor $c_* = 1$ with
  polynomial $C(\varepsilon)$ for all $\varepsilon \in (0, 1/3]$.
-/

@[expose] public section

namespace OneDensityUniversality

open scoped BigOperators

section MainCoverTheorem

variable {α : Type*} [DecidableEq α]

/-! ## Elementary Analytic, Log, and Exponential Helpers -/

private lemma of_mcw_le_inv_mul
    {V : Finset α} {𝒞 : Finset (Finset α)} {q p c : ℝ}
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (hc : 0 < c)
    (hmcw : minCoverWeight V 𝒞 q ≤ c⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p)))) :
    (c * (- Real.log (1 - p)) / q) * minCoverWeight V 𝒞 q ≤ negLogIndep V 𝒞 p := by
  have hlog : 0 < - Real.log (1 - p) := by
    linarith only [Real.log_neg (sub_pos.2 hp1) (by linarith only [hp0] : 1 - p < 1)]
  have h1 := mul_le_mul_of_nonneg_left hmcw (show 0 ≤ c * (- Real.log (1 - p)) / q by positivity)
  have h2 : (c * (- Real.log (1 - p)) / q) *
      (c⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p)))) = negLogIndep V 𝒞 p := by
    have hlog_ne : Real.log (1 - p) ≠ 0 := neg_ne_zero.1 hlog.ne'
    field_simp [hq.ne', hc.ne', hlog_ne]
  linarith only [h1, h2]

private lemma eps_factor_le {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    (1 - ε / 4)⁻¹ * (1 + ε / 6) * (1 - ε / 3)⁻¹ ≤ (1 - ε)⁻¹ := by
  have h1 : 0 < 1 - ε / 4 := by linarith only [hε1]
  have h2 : 0 < 1 - ε / 3 := by linarith only [hε1]
  have h3 : 0 < 1 - ε := by linarith only [hε1]
  have hrew : (1 - ε / 4)⁻¹ * (1 + ε / 6) * (1 - ε / 3)⁻¹ =
      (1 + ε / 6) / ((1 - ε / 4) * (1 - ε / 3)) := by
    field_simp [h1.ne', h2.ne']
  rw [hrew, div_le_iff₀ (mul_pos h1 h2), mul_comm ((1 - ε)⁻¹), ← div_eq_mul_inv, le_div_iff₀ h3]
  nlinarith only [hε0, hε1]

private lemma log_three_lt_11_10 : Real.log 3 < (11 / 10 : ℝ) := by
  have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have hpow : (3 : ℝ) ^ 10 < Real.exp 11 := by
    have h11 : Real.exp 11 = (Real.exp 1) ^ 11 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h11]
    have h1 : (2.7182818283 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
      pow_lt_pow_left₀ he (by norm_num) (by norm_num)
    linarith [show (3 : ℝ) ^ 10 < (2.7182818283 : ℝ) ^ 11 by norm_num]
  have hlog := Real.log_lt_log (by positivity) hpow
  rw [Real.log_pow, Real.log_exp] at hlog
  push_cast at hlog
  linarith

private lemma exp_inv10_lt : Real.exp (1 / 10 : ℝ) < (1.106 : ℝ) := by
  have hpow : Real.exp 1 < (1.106 : ℝ) ^ 10 := by
    linarith [Real.exp_one_lt_d9, show (2.7182818286 : ℝ) < (1.106 : ℝ) ^ 10 by norm_num]
  have h10 : (Real.exp (1 / 10 : ℝ)) ^ 10 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  by_contra h
  push Not at h
  have hge : (1.106 : ℝ) ^ 10 ≤ (Real.exp (1 / 10 : ℝ)) ^ 10 :=
    pow_le_pow_left₀ (by norm_num) h 10
  linarith

private lemma exp_neg_105_lt : Real.exp (-105 : ℝ) < (1e-6 : ℝ) := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h105 : (1000000 : ℝ) < Real.exp 105 := by
    have hpow : (2 : ℝ) ^ 105 ≤ (Real.exp 1) ^ 105 := pow_le_pow_left₀ (by norm_num) h2 105
    have heq : (Real.exp 1) ^ 105 = Real.exp 105 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [heq] at hpow
    linarith [show (1000000 : ℝ) < (2 : ℝ) ^ 105 by norm_num]
  rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos _) (by norm_num)]
  linarith

private lemma exp_sub_one_div_le {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1) :
    (Real.exp x - 1) / x ≤ (1 - x)⁻¹ := by
  have h1mx : 0 < 1 - x := sub_pos.2 hx1
  have hle : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hexp : Real.exp x ≤ (1 - x)⁻¹ := by
    rw [Real.exp_neg] at hle
    exact (le_inv_comm₀ h1mx (Real.exp_pos x)).1 hle
  rw [div_le_iff₀ hx0]
  have hsub : Real.exp x - 1 ≤ x * (1 - x)⁻¹ := by
    have h1 : (1 - x)⁻¹ - 1 = x * (1 - x)⁻¹ := by
      field_simp [h1mx.ne']; ring
    linarith
  linarith

private lemma log_exp_div_ge_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    (2 : ℝ) ≤ Real.log (Real.exp 1 / ε) := by
  have he : Real.exp 1 < (3 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have h1 : Real.exp 2 ≤ Real.exp 1 / ε := by
    rw [le_div_iff₀ hε0]
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hlog := Real.log_le_log (Real.exp_pos 2) h1
  rwa [Real.log_exp] at hlog

private lemma log_exp_div_le_two_sqrt {ε : ℝ} (hε0 : 0 < ε) :
    Real.log (Real.exp 1 / ε) ≤ 2 * Real.sqrt ε⁻¹ := by
  have hinv : 0 < ε⁻¹ := inv_pos.2 hε0
  have hsq : 0 < Real.sqrt ε⁻¹ := Real.sqrt_pos.2 hinv
  have hlog_sq : Real.log (Real.sqrt ε⁻¹) ≤ Real.sqrt ε⁻¹ - 1 :=
    Real.log_le_sub_one_of_pos hsq
  have hlog_inv : Real.log ε⁻¹ = 2 * Real.log (Real.sqrt ε⁻¹) := by
    rw [Real.log_sqrt hinv.le]; ring
  have hdiv : Real.log (Real.exp 1 / ε) = 1 + Real.log ε⁻¹ := by
    rw [div_eq_mul_inv, Real.log_mul (Real.exp_pos 1).ne' hinv.ne', Real.log_exp]
  linarith

private lemma log_47034_gt : (10.7585 : ℝ) < Real.log 47034 := by
  have hexp_frac : Real.exp (0.7585 : ℝ) ≤ (2.1351 : ℝ) := by
    have hb := Real.exp_bound (x := (0.7585 : ℝ)) (n := 6) (by norm_num) (by norm_num)
    rw [abs_le] at hb
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    norm_num at hb
    linarith
  have hexp10 : Real.exp (10 : ℝ) < (2.7182818286 : ℝ) ^ 10 := by
    have h10 : Real.exp (10 : ℝ) = (Real.exp 1) ^ 10 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h10]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hexp_tot : Real.exp (10.7585 : ℝ) < (47034 : ℝ) := by
    have hsplit : Real.exp (10.7585 : ℝ) = Real.exp 10 * Real.exp 0.7585 := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    have hmul : Real.exp 10 * Real.exp 0.7585 < (2.7182818286 : ℝ) ^ 10 * (2.1351 : ℝ) := by
      calc Real.exp 10 * Real.exp 0.7585
          ≤ Real.exp 10 * (2.1351 : ℝ) := mul_le_mul_of_nonneg_left hexp_frac (Real.exp_pos _).le
        _ < (2.7182818286 : ℝ) ^ 10 * (2.1351 : ℝ) :=
            mul_lt_mul_of_pos_right hexp10 (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 10 * (2.1351 : ℝ) < 47034 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp_tot
  rwa [Real.log_exp] at hlog

private lemma log_211385_gt : (12.26143 : ℝ) < Real.log 211385 := by
  have hexp_frac : Real.exp (0.26143 : ℝ) ≤ (1.29879 : ℝ) := by
    have hb := Real.exp_bound (x := (0.26143 : ℝ)) (n := 5) (by norm_num) (by norm_num)
    rw [abs_le] at hb
    simp [Finset.sum_range_succ, Nat.factorial] at hb
    norm_num at hb
    linarith
  have hexp12 : Real.exp (12 : ℝ) < (2.7182818286 : ℝ) ^ 12 := by
    have h12 : Real.exp (12 : ℝ) = (Real.exp 1) ^ 12 := by
      rw [← Real.exp_nat_mul]; norm_num
    rw [h12]
    exact pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
  have hexp_tot : Real.exp (12.26143 : ℝ) < (211385 : ℝ) := by
    have hsplit : Real.exp (12.26143 : ℝ) = Real.exp 12 * Real.exp 0.26143 := by
      rw [← Real.exp_add]; norm_num
    rw [hsplit]
    have hmul : Real.exp 12 * Real.exp 0.26143 < (2.7182818286 : ℝ) ^ 12 * (1.29879 : ℝ) := by
      calc Real.exp 12 * Real.exp 0.26143
          ≤ Real.exp 12 * (1.29879 : ℝ) := mul_le_mul_of_nonneg_left hexp_frac (Real.exp_pos _).le
        _ < (2.7182818286 : ℝ) ^ 12 * (1.29879 : ℝ) :=
            mul_lt_mul_of_pos_right hexp12 (by norm_num)
    linarith [show (2.7182818286 : ℝ) ^ 12 * (1.29879 : ℝ) < 211385 by norm_num]
  have hlog := Real.log_lt_log (Real.exp_pos _) hexp_tot
  rwa [Real.log_exp] at hlog

private lemma local_rank_lb {r : ℕ} (hr : 1 ≤ r)
    (hlt : 4000 * Real.log (Real.exp 1 * (r : ℝ)) < (r : ℝ)) : 47035 ≤ r := by
  by_contra hle
  push Not at hle
  have hr_le : (r : ℝ) ≤ 47034 := by exact_mod_cast (show r ≤ 47034 by omega)
  have hr_ge : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hanti : AntitoneOn (fun x : ℝ => (1 + Real.log x) / x) (Set.Ici (1 : ℝ)) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 1) ?_ ?_ ?_
    · refine ContinuousOn.div (continuousOn_const.add ?_) continuousOn_id
        (fun x hx => (lt_of_lt_of_le zero_lt_one hx).ne')
      exact Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le zero_lt_one hx).ne'
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : x ≠ 0 := (lt_trans zero_lt_one hx).ne'
      have hd1 : HasDerivAt (fun t : ℝ => 1 + Real.log t) x⁻¹ x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_log hx0)
      exact (hd1.fun_div (hasDerivAt_id' x) hx0).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Ici] at hx
      have hx0 : 0 < x := lt_trans zero_lt_one hx
      have hd1 : HasDerivAt (fun t : ℝ => 1 + Real.log t) x⁻¹ x := by
        simpa using (hasDerivAt_const x (1 : ℝ)).fun_add (Real.hasDerivAt_log hx0.ne')
      have hd := hd1.fun_div (hasDerivAt_id' x) hx0.ne'
      rw [hd.deriv]
      have hnum : x⁻¹ * x - (1 + Real.log x) * 1 = - Real.log x := by
        rw [inv_mul_cancel₀ hx0.ne']; ring
      rw [hnum]
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.2 (Real.log_nonneg hx.le)) (sq_nonneg x)
  have hcmp := hanti (Set.mem_Ici.2 hr_ge) (Set.mem_Ici.2 (by norm_num : (1 : ℝ) ≤ 47034)) hr_le
  have hlog_eq : Real.log (Real.exp 1 * (r : ℝ)) = 1 + Real.log (r : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  rw [hlog_eq] at hlt
  have h1 : (4000 : ℝ) * ((1 + Real.log 47034) / 47034) ≤ 4000 * ((1 + Real.log (r : ℝ)) / (r : ℝ)) :=
    mul_le_mul_of_nonneg_left hcmp (by norm_num)
  have h2 : (1 : ℝ) ≤ 4000 * ((1 + Real.log 47034) / 47034) := by
    linarith [log_47034_gt]
  have h3 : (r : ℝ) ≤ 4000 * (1 + Real.log (r : ℝ)) := by
    have hpos : (0 : ℝ) < (r : ℝ) := by positivity
    have hge : 1 ≤ 4000 * ((1 + Real.log (r : ℝ)) / (r : ℝ)) := le_trans h2 h1
    rw [mul_div_assoc', one_le_div hpos] at hge
    exact hge
  linarith

private lemma global_rank_lb {r : ℕ} (hr : 1 ≤ r)
    (hlt : 1300 * Real.log ((max 2 r : ℕ) : ℝ) * Real.log (Real.exp 1 * (r : ℝ)) < (r : ℝ)) :
    211386 ≤ r := by
  by_contra hle
  push Not at hle
  have hlog_eq : Real.log (Real.exp 1 * (r : ℝ)) = 1 + Real.log (r : ℝ) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
  rw [hlog_eq] at hlt
  by_cases hr8 : r < 8
  · have hlog2 : (0.693 : ℝ) ≤ Real.log ((max 2 r : ℕ) : ℝ) := by
      have h2 : (2 : ℝ) ≤ ((max 2 r : ℕ) : ℝ) := by exact_mod_cast le_max_left 2 r
      linarith [Real.log_two_gt_d9, Real.log_le_log (by norm_num) h2]
    have hlogr : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
    have hr_le : (r : ℝ) ≤ 7 := by exact_mod_cast (show r ≤ 7 by omega)
    nlinarith
  · push Not at hr8
    have hmax : ((max 2 r : ℕ) : ℝ) = (r : ℝ) := by
      have : max 2 r = r := max_eq_right (by omega)
      rw [this]
    rw [hmax] at hlt
    have hr_ge : (8 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr8
    have hr_le : (r : ℝ) ≤ 211385 := by exact_mod_cast (show r ≤ 211385 by omega)
    have hlog8 : (2 : ℝ) ≤ Real.log 8 := by
      have h : Real.exp 2 ≤ 8 := by
        have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
          rw [← Real.exp_add]; norm_num
        rw [h2]
        nlinarith [Real.exp_one_lt_d9, Real.exp_pos 1]
      have hl := Real.log_le_log (Real.exp_pos 2) h
      rwa [Real.log_exp] at hl
    have hanti : AntitoneOn (fun x : ℝ => Real.log x * (1 + Real.log x) / x) (Set.Ici (8 : ℝ)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Ici 8) ?_ ?_ ?_
      · refine ContinuousOn.div ?_ continuousOn_id (fun x hx => (lt_of_lt_of_le (by norm_num) hx).ne')
        have hcl : ContinuousOn Real.log (Set.Ici (8 : ℝ)) :=
          Real.continuousOn_log.mono fun x hx => (lt_of_lt_of_le (by norm_num) hx).ne'
        exact hcl.mul (continuousOn_const.add hcl)
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : x ≠ 0 := (lt_trans (by norm_num) hx).ne'
        have hdl : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0
        have hd_add : HasDerivAt (fun t : ℝ => 1 + Real.log t) x⁻¹ x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_add hdl
        have hd1 : HasDerivAt (fun t : ℝ => Real.log t * (1 + Real.log t))
            (x⁻¹ * (1 + Real.log x) + Real.log x * x⁻¹) x :=
          hdl.fun_mul hd_add
        exact (hd1.fun_div (hasDerivAt_id' x) hx0).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ici] at hx
        have hx0 : 0 < x := lt_trans (by norm_num) hx
        have hdl : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx0.ne'
        have hd_add : HasDerivAt (fun t : ℝ => 1 + Real.log t) x⁻¹ x := by
          simpa using (hasDerivAt_const x (1 : ℝ)).fun_add hdl
        have hd1 : HasDerivAt (fun t : ℝ => Real.log t * (1 + Real.log t))
            (x⁻¹ * (1 + Real.log x) + Real.log x * x⁻¹) x :=
          hdl.fun_mul hd_add
        have hd := hd1.fun_div (hasDerivAt_id' x) hx0.ne'
        rw [hd.deriv]
        have hnum : (x⁻¹ * (1 + Real.log x) + Real.log x * x⁻¹) * x -
            Real.log x * (1 + Real.log x) * 1 = 1 + Real.log x - (Real.log x) ^ 2 := by
          have : x⁻¹ * x = 1 := inv_mul_cancel₀ hx0.ne'
          linear_combination (1 + 2 * Real.log x) * this
        rw [hnum]
        have hlogx : (2 : ℝ) ≤ Real.log x :=
          le_trans hlog8 (Real.log_le_log (by norm_num) hx.le)
        exact div_nonpos_of_nonpos_of_nonneg (by nlinarith) (sq_nonneg x)
    have hcmp := hanti (Set.mem_Ici.2 hr_ge) (Set.mem_Ici.2 (by norm_num : (8 : ℝ) ≤ 211385)) hr_le
    have h1 : (1300 : ℝ) * (Real.log 211385 * (1 + Real.log 211385) / 211385) ≤
        1300 * (Real.log (r : ℝ) * (1 + Real.log (r : ℝ)) / (r : ℝ)) :=
      mul_le_mul_of_nonneg_left hcmp (by norm_num)
    have h2 : (1 : ℝ) ≤ 1300 * (Real.log 211385 * (1 + Real.log 211385) / 211385) := by
      have hl := log_211385_gt
      nlinarith
    have h3 : (r : ℝ) ≤ 1300 * Real.log (r : ℝ) * (1 + Real.log (r : ℝ)) := by
      have hpos : (0 : ℝ) < (r : ℝ) := by positivity
      have hge : 1 ≤ 1300 * (Real.log (r : ℝ) * (1 + Real.log (r : ℝ)) / (r : ℝ)) := le_trans h2 h1
      rw [mul_div_assoc', one_le_div hpos] at hge
      linarith
    linarith

/-! ## Plain 1D Lagrange MVT Density Selection Lemmas -/

/-- Plain 1D Lagrange MVT selection for the Harris branch:
given $p_0 \in (0, 1)$ with $p_0 \le p < 1$ and $\alpha_{\mathrm{cut}} \in (0, 1)$, produces
$\rho_0 \in (\alpha_{\mathrm{cut}} p_0, p_0)$ with
$B_{\rho_0}(\mathcal{F}') \le \frac{1}{1 - \alpha_{\mathrm{cut}}} \frac{M_p(\mathcal{F}')}{-\ln(1 - p)}$. -/
theorem exists_harris_uMVT_density
    {V : Finset α} {ℱ' : Finset (Finset α)} (hℱ' : IsHypergraphOn V ℱ')
    {p p₀ α_cut : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hp₀0 : 0 < p₀) (hp₀_le : p₀ ≤ p)
    (hα0 : 0 < α_cut) (hα1 : α_cut < 1) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < p₀ ∧ α_cut * p₀ < ρ₀ ∧
      expectedBlocked V ℱ' ρ₀ ≤
        (1 / (1 - α_cut)) * (negLogIndep V ℱ' p / (- Real.log (1 - p))) := by
  have hp₀1 : p₀ < 1 := lt_of_le_of_lt hp₀_le hp1
  set u₀ : ℝ := - Real.log (1 - p₀)
  have hu₀_pos : 0 < u₀ := by
    dsimp [u₀]
    linarith [Real.log_neg (sub_pos.2 hp₀1) (by linarith : 1 - p₀ < 1)]
  set u₁ : ℝ := α_cut * u₀
  have hu₁_pos : 0 < u₁ := mul_pos hα0 hu₀_pos
  have hu₁_lt_u₀ : u₁ < u₀ := by
    dsimp [u₁]; nlinarith
  let f : ℝ → ℝ := fun u => negLogIndep V ℱ' (1 - Real.exp (-u))
  let f' : ℝ → ℝ := fun u => expectedBlocked V ℱ' (1 - Real.exp (-u))
  have hderiv_Icc : ∀ u ∈ Set.Icc u₁ u₀, HasDerivAt f (f' u) u := fun u hu =>
    hasDerivAt_negLogIndep_u hℱ' (lt_of_lt_of_le hu₁_pos hu.1)
  have hcont : ContinuousOn f (Set.Icc u₁ u₀) :=
    fun u hu => (hderiv_Icc u hu).continuousAt.continuousWithinAt
  have hderiv : ∀ u ∈ Set.Ioo u₁ u₀, HasDerivAt f (f' u) u :=
    fun u hu => hderiv_Icc u ⟨hu.1.le, hu.2.le⟩
  rcases exists_hasDerivAt_eq_slope f f' hu₁_lt_u₀ hcont hderiv with ⟨u_s, ⟨hu₁_lt, hu_lt_u₀⟩, hslope⟩
  set ρ₀ : ℝ := 1 - Real.exp (-u_s)
  have hu_s_pos : 0 < u_s := lt_trans hu₁_pos hu₁_lt
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp [ρ₀]
    have : Real.exp (-u_s) < 1 := Real.exp_lt_one_iff.2 (by linarith)
    linarith
  have hexp_u₀ : Real.exp (-u₀) = 1 - p₀ := by
    dsimp [u₀]
    rw [neg_neg, Real.exp_log (sub_pos.2 hp₀1)]
  have hρ₀_lt_p₀ : ρ₀ < p₀ := by
    dsimp [ρ₀]
    have hlt : Real.exp (-u₀) < Real.exp (-u_s) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hexp_u₁_le : Real.exp (-u₁) ≤ 1 - α_cut * p₀ := by
    have hconc := strictConcaveOn_log_Ioi.concaveOn.2
      (Set.mem_Ioi.2 (sub_pos.2 hp₀1)) (Set.mem_Ioi.2 (show (0 : ℝ) < 1 by norm_num))
      hα0.le (sub_nonneg.2 hα1.le) (by ring)
    simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconc
    have harg : α_cut * (1 - p₀) + (1 - α_cut) * 1 = 1 - α_cut * p₀ := by ring
    rw [harg] at hconc
    have hu₁_eq : -u₁ = α_cut * Real.log (1 - p₀) := by dsimp [u₁, u₀]; ring
    rw [hu₁_eq]
    calc Real.exp (α_cut * Real.log (1 - p₀))
        ≤ Real.exp (Real.log (1 - α_cut * p₀)) := Real.exp_le_exp.2 hconc
      _ = 1 - α_cut * p₀ := Real.exp_log (by nlinarith)
  have hαp₀_lt_ρ₀ : α_cut * p₀ < ρ₀ := by
    dsimp [ρ₀]
    have hlt : Real.exp (-u_s) < Real.exp (-u₁) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hfu₁_nonneg : 0 ≤ f u₁ := by
    dsimp [f]
    have h1 : 0 < 1 - Real.exp (-u₁) := by
      have : Real.exp (-u₁) < 1 := Real.exp_lt_one_iff.2 (by linarith)
      linarith
    exact negLogIndep_nonneg hℱ' h1 (by linarith [Real.exp_pos (-u₁)])
  have hfu₀_eq : f u₀ = negLogIndep V ℱ' p₀ := by
    dsimp [f]; rw [hexp_u₀]; ring_nf
  have hB_le_p₀ : expectedBlocked V ℱ' ρ₀ ≤
      (1 / (1 - α_cut)) * (negLogIndep V ℱ' p₀ / (- Real.log (1 - p₀))) := by
    have hB_eq : expectedBlocked V ℱ' ρ₀ = (f u₀ - f u₁) / (u₀ - u₁) := hslope
    rw [hB_eq, hfu₀_eq]
    have hden : u₀ - u₁ = (1 - α_cut) * u₀ := by dsimp [u₁]; ring
    rw [hden]
    have hdiv : (negLogIndep V ℱ' p₀ - f u₁) / ((1 - α_cut) * u₀) ≤
        negLogIndep V ℱ' p₀ / ((1 - α_cut) * u₀) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos (sub_pos.2 hα1) hu₀_pos).le
    have hsimp : negLogIndep V ℱ' p₀ / ((1 - α_cut) * u₀) =
        (1 / (1 - α_cut)) * (negLogIndep V ℱ' p₀ / (- Real.log (1 - p₀))) := by
      have h1m : 1 - α_cut ≠ 0 := (sub_pos.2 hα1).ne'
      have hu_ne : Real.log (1 - p₀) ≠ 0 := neg_ne_zero.1 hu₀_pos.ne'
      dsimp [u₀]
      field_simp [h1m, hu_ne]
    linarith
  have hmono : negLogIndep V ℱ' p₀ / (- Real.log (1 - p₀)) ≤
      negLogIndep V ℱ' p / (- Real.log (1 - p)) :=
    monotoneOn_negLogIndep_div_neg_log hℱ' ⟨hp₀0, hp₀1⟩ ⟨hp0, hp1⟩ hp₀_le
  have hpos_fac : 0 ≤ 1 / (1 - α_cut) := div_nonneg zero_le_one (sub_pos.2 hα1).le
  exact ⟨ρ₀, hρ₀_pos, hρ₀_lt_p₀, hαp₀_lt_ρ₀,
    hB_le_p₀.trans (mul_le_mul_of_nonneg_left hmono hpos_fac)⟩

/-- Plain 1D Lagrange MVT selection on $F(t) = t^{-1} h_{\mathcal{F}'}(t^2)$ over
$[\alpha_{\mathrm{cut}} t_0, t_0]$ ($t_0 = \sqrt{-\ln(1 - \min(p, 2/3))}$, $\alpha_{\mathrm{cut}} \in (0, 1/3]$):
produces $\rho_0 \in (\alpha_{\mathrm{cut}}^2 p, \min(p, 2/3)) \subset (0, 2/3)$ with
$B_{\rho_0}(\mathcal{F}') + \widetilde{D}(\mathcal{F}', \rho_0) \le \frac{1}{1 - \alpha_{\mathrm{cut}}} \frac{M_p(\mathcal{F}')}{-\ln(1 - p)}$. -/
theorem exists_sqrt_uMVT_density
    {V : Finset α} {ℱ' : Finset (Finset α)} (hℱ' : IsHypergraphOn V ℱ')
    {p α_cut : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hα0 : 0 < α_cut) (hα1 : α_cut ≤ 1 / 3) :
    ∃ ρ₀ : ℝ, 0 < ρ₀ ∧ ρ₀ < 2 / 3 ∧ ρ₀ < p ∧ α_cut ^ 2 * p < ρ₀ ∧
      expectedBlocked V ℱ' ρ₀ + hcSlack V ℱ' ρ₀ ≤
        (1 / (1 - α_cut)) * (negLogIndep V ℱ' p / (- Real.log (1 - p))) := by
  set p₀ : ℝ := min p (2 / 3 : ℝ)
  have hp₀0 : 0 < p₀ := lt_min hp0 (by norm_num)
  have hp₀_le_p : p₀ ≤ p := min_le_left _ _
  have hp₀_le_23 : p₀ ≤ 2 / 3 := min_le_right _ _
  have hp₀1 : p₀ < 1 := lt_of_le_of_lt hp₀_le_23 (by norm_num)
  set u₀ : ℝ := - Real.log (1 - p₀)
  have hu₀_pos : 0 < u₀ := by
    dsimp [u₀]
    linarith [Real.log_neg (sub_pos.2 hp₀1) (by linarith : 1 - p₀ < 1)]
  set t₀ : ℝ := Real.sqrt u₀
  have ht₀_pos : 0 < t₀ := Real.sqrt_pos.2 hu₀_pos
  have ht₀_sq : t₀ ^ 2 = u₀ := Real.sq_sqrt hu₀_pos.le
  set t₁ : ℝ := α_cut * t₀
  have ht₁_pos : 0 < t₁ := mul_pos hα0 ht₀_pos
  have ht₁_lt_t₀ : t₁ < t₀ := by dsimp [t₁]; nlinarith
  let h : ℝ → ℝ := fun u => negLogIndep V ℱ' (1 - Real.exp (-u))
  let F : ℝ → ℝ := fun t => t⁻¹ * h (t ^ 2)
  let F' : ℝ → ℝ := fun t =>
    expectedBlocked V ℱ' (1 - Real.exp (-(t ^ 2))) + hcSlack V ℱ' (1 - Real.exp (-(t ^ 2)))
  have hderiv_pos : ∀ t : ℝ, 0 < t → HasDerivAt F (F' t) t := by
    intro t ht
    have hsq_pos : 0 < t ^ 2 := sq_pos_of_pos ht
    have hd_inv : HasDerivAt (fun x : ℝ => x⁻¹) (-(t ^ 2)⁻¹) t := hasDerivAt_inv ht.ne'
    have hd_sq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    have hd_h : HasDerivAt h (expectedBlocked V ℱ' (1 - Real.exp (-(t ^ 2)))) (t ^ 2) :=
      hasDerivAt_negLogIndep_u hℱ' hsq_pos
    have hd_comp : HasDerivAt (fun x : ℝ => h (x ^ 2))
        (expectedBlocked V ℱ' (1 - Real.exp (-(t ^ 2))) * (2 * t)) t :=
      HasDerivAt.comp (h₂ := h) t hd_h hd_sq
    have hd_mul := hd_inv.mul hd_comp
    have hval : -(t ^ 2)⁻¹ * h (t ^ 2) +
        t⁻¹ * (expectedBlocked V ℱ' (1 - Real.exp (-(t ^ 2))) * (2 * t)) = F' t := by
      dsimp [F', h]
      unfold hcSlack
      have hlog_eq : - Real.log (1 - (1 - Real.exp (-(t ^ 2)))) = t ^ 2 := by
        have h1 : 1 - (1 - Real.exp (-(t ^ 2))) = Real.exp (-(t ^ 2)) := by ring
        rw [h1, Real.log_exp]; ring
      rw [hlog_eq]
      field_simp [ht.ne']
      ring
    rwa [hval] at hd_mul
  have hcont : ContinuousOn F (Set.Icc t₁ t₀) :=
    fun t ht => (hderiv_pos t (lt_of_lt_of_le ht₁_pos ht.1)).continuousAt.continuousWithinAt
  have hderiv : ∀ t ∈ Set.Ioo t₁ t₀, HasDerivAt F (F' t) t :=
    fun t ht => hderiv_pos t (lt_trans ht₁_pos ht.1)
  rcases exists_hasDerivAt_eq_slope F F' ht₁_lt_t₀ hcont hderiv with ⟨t_s, ⟨ht₁_lt, ht_lt_t₀⟩, hslope⟩
  set ρ₀ : ℝ := 1 - Real.exp (-(t_s ^ 2))
  have ht_s_pos : 0 < t_s := lt_trans ht₁_pos ht₁_lt
  have hρ₀_pos : 0 < ρ₀ := by
    dsimp [ρ₀]
    have : Real.exp (-(t_s ^ 2)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
    linarith
  have hexp_u₀ : Real.exp (-u₀) = 1 - p₀ := by
    dsimp [u₀]
    rw [neg_neg, Real.exp_log (sub_pos.2 hp₀1)]
  have ht_s_sq_lt : t_s ^ 2 < u₀ := by
    rw [← ht₀_sq]; nlinarith
  have hρ₀_lt_p₀ : ρ₀ < p₀ := by
    dsimp [ρ₀]
    have hlt : Real.exp (-u₀) < Real.exp (-(t_s ^ 2)) := Real.exp_lt_exp.2 (by linarith)
    linarith
  have hρ₀_lt_23 : ρ₀ < 2 / 3 := lt_of_lt_of_le hρ₀_lt_p₀ hp₀_le_23
  have hρ₀_lt_p : ρ₀ < p := lt_of_lt_of_le hρ₀_lt_p₀ hp₀_le_p
  -- Lower bound: α_cut ^ 2 * p < ρ₀
  set θ₀ : ℝ := α_cut ^ 2
  have hθ₀_pos : 0 < θ₀ := sq_pos_of_pos hα0
  have hθ₀_le : θ₀ ≤ 1 / 9 := by dsimp [θ₀]; nlinarith
  have ht₁_sq : t₁ ^ 2 = θ₀ * u₀ := by
    dsimp [t₁, θ₀]; rw [mul_pow, ht₀_sq]
  have hexp_t₁_le : Real.exp (-(t₁ ^ 2)) ≤ 1 - θ₀ * p := by
    rw [ht₁_sq]
    have harg_eq : -(θ₀ * u₀) = θ₀ * Real.log (1 - p₀) := by dsimp [u₀]; ring
    rw [harg_eq]
    by_cases hp23 : p ≤ 2 / 3
    · have hp₀_eq : p₀ = p := min_eq_left hp23
      rw [hp₀_eq]
      have hconc := strictConcaveOn_log_Ioi.concaveOn.2
        (Set.mem_Ioi.2 (sub_pos.2 hp1)) (Set.mem_Ioi.2 (show (0 : ℝ) < 1 by norm_num))
        hθ₀_pos.le (by linarith : 0 ≤ 1 - θ₀) (by ring)
      simp only [smul_eq_mul, Real.log_one, mul_zero, add_zero] at hconc
      have harg : θ₀ * (1 - p) + (1 - θ₀) * 1 = 1 - θ₀ * p := by ring
      rw [harg] at hconc
      calc Real.exp (θ₀ * Real.log (1 - p))
          ≤ Real.exp (Real.log (1 - θ₀ * p)) := Real.exp_le_exp.2 hconc
        _ = 1 - θ₀ * p := Real.exp_log (by nlinarith)
    · push Not at hp23
      have hp₀_eq : p₀ = 2 / 3 := min_eq_right hp23.le
      rw [hp₀_eq]
      have h13 : (1 : ℝ) - 2 / 3 = 1 / 3 := by norm_num
      rw [h13]
      have h8 : Real.exp ((1 / 8 : ℝ) * Real.log (1 / 3 : ℝ)) < 7 / 8 := by
        have hpow : (1 / 3 : ℝ) < (7 / 8 : ℝ) ^ 8 := by norm_num
        have hlog := Real.log_lt_log (by norm_num) hpow
        rw [Real.log_pow] at hlog
        push_cast at hlog
        calc Real.exp ((1 / 8 : ℝ) * Real.log (1 / 3 : ℝ))
            < Real.exp (Real.log (7 / 8 : ℝ)) := Real.exp_lt_exp.2 (by linarith)
          _ = 7 / 8 := Real.exp_log (by norm_num)
      have hconv := convexOn_exp.2 (Set.mem_univ (0 : ℝ))
        (Set.mem_univ ((1 / 8 : ℝ) * Real.log (1 / 3 : ℝ)))
        (show 0 ≤ 1 - 8 * θ₀ by linarith) (show 0 ≤ 8 * θ₀ by linarith) (by ring)
      have hcomb : (1 - 8 * θ₀) • (0 : ℝ) + (8 * θ₀) • ((1 / 8 : ℝ) * Real.log (1 / 3 : ℝ)) =
          θ₀ * Real.log (1 / 3 : ℝ) := by
        simp only [smul_eq_mul]; ring
      rw [hcomb] at hconv
      simp only [smul_eq_mul, Real.exp_zero, mul_one] at hconv
      nlinarith
  have hθp_lt_ρ₀ : α_cut ^ 2 * p < ρ₀ := by
    have ht_sq_lt : t₁ ^ 2 < t_s ^ 2 := by nlinarith
    have hlt : Real.exp (-(t_s ^ 2)) < Real.exp (-(t₁ ^ 2)) := Real.exp_lt_exp.2 (by linarith)
    dsimp [ρ₀, θ₀] at hexp_t₁_le ⊢
    linarith
  -- Slope upper bound
  have hFt₁_nonneg : 0 ≤ F t₁ := by
    dsimp [F, h]
    refine mul_nonneg (inv_nonneg.2 ht₁_pos.le) ?_
    have h1 : 0 < 1 - Real.exp (-(t₁ ^ 2)) := by
      have : Real.exp (-(t₁ ^ 2)) < 1 := Real.exp_lt_one_iff.2 (by nlinarith)
      linarith
    exact negLogIndep_nonneg hℱ' h1 (by linarith [Real.exp_pos (-(t₁ ^ 2))])
  have hFt₀_eq : F t₀ = t₀⁻¹ * negLogIndep V ℱ' p₀ := by
    dsimp [F, h]; rw [ht₀_sq, hexp_u₀]; ring_nf
  have hF'_le_p₀ : expectedBlocked V ℱ' ρ₀ + hcSlack V ℱ' ρ₀ ≤
      (1 / (1 - α_cut)) * (negLogIndep V ℱ' p₀ / (- Real.log (1 - p₀))) := by
    have hEq : expectedBlocked V ℱ' ρ₀ + hcSlack V ℱ' ρ₀ = (F t₀ - F t₁) / (t₀ - t₁) := hslope
    rw [hEq, hFt₀_eq]
    have hden : t₀ - t₁ = (1 - α_cut) * t₀ := by dsimp [t₁]; ring
    rw [hden]
    have h1mα : 0 < 1 - α_cut := by linarith
    have hdiv : (t₀⁻¹ * negLogIndep V ℱ' p₀ - F t₁) / ((1 - α_cut) * t₀) ≤
        (t₀⁻¹ * negLogIndep V ℱ' p₀) / ((1 - α_cut) * t₀) :=
      div_le_div_of_nonneg_right (by linarith) (mul_pos h1mα ht₀_pos).le
    have hsimp : (t₀⁻¹ * negLogIndep V ℱ' p₀) / ((1 - α_cut) * t₀) =
        (1 / (1 - α_cut)) * (negLogIndep V ℱ' p₀ / (- Real.log (1 - p₀))) := by
      have : t₀ * t₀ = - Real.log (1 - p₀) := by rw [← sq, ht₀_sq]
      rw [← this]
      field_simp [ht₀_pos.ne', h1mα.ne']
    linarith
  have hmono : negLogIndep V ℱ' p₀ / (- Real.log (1 - p₀)) ≤
      negLogIndep V ℱ' p / (- Real.log (1 - p)) :=
    monotoneOn_negLogIndep_div_neg_log hℱ' ⟨hp₀0, hp₀1⟩ ⟨hp0, hp1⟩ hp₀_le_p
  have hpos_fac : 0 ≤ 1 / (1 - α_cut) := div_nonneg zero_le_one (by linarith)
  exact ⟨ρ₀, hρ₀_pos, hρ₀_lt_23, hρ₀_lt_p, hθp_lt_ρ₀,
    hF'_le_p₀.trans (mul_le_mul_of_nonneg_left hmono hpos_fac)⟩

/-! ## Shared Single-Component Reduction Helper -/

private lemma reduce_to_components
    {V₀ : Finset α} {ℱ : Finset (Finset α)} (hℱ : IsHypergraphOn V₀ ℱ)
    {q p c : ℝ} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1) (_hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hcomp : ∀ 𝒞 ∈ components (minFamily ℱ), 2 ≤ (activeVerts 𝒞).card →
      (c * (- Real.log (1 - p)) / q) * minCoverWeight (activeVerts 𝒞) 𝒞 q ≤
        negLogIndep (activeVerts 𝒞) 𝒞 p) :
    (c * (- Real.log (1 - p)) / q) * minCoverWeight V₀ ℱ q ≤ negLogIndep V₀ ℱ p := by
  set ℱ₀ := minFamily ℱ
  have hℱ₀ : IsHypergraphOn V₀ ℱ₀ := (minFamily_isAntichainOn hℱ).1
  have hmcw : minCoverWeight V₀ ℱ q =
      ∑ 𝒞 ∈ components ℱ₀, minCoverWeight (activeVerts 𝒞) 𝒞 q := by
    rw [← minCoverWeight_minFamily hℱ hq.le,
      ← minCoverWeight_ground_eq (activeVerts_subset hℱ₀) (isHypergraphOn_activeVerts hℱ₀) hq.le,
      minCoverWeight_components hℱ₀ hq]
  have hneg : negLogIndep V₀ ℱ p =
      ∑ 𝒞 ∈ components ℱ₀, negLogIndep (activeVerts 𝒞) 𝒞 p := by
    rw [← negLogIndep_minFamily V₀ ℱ p,
      ← negLogIndep_activeVerts hℱ₀ hp0 hp1,
      negLogIndep_components hℱ₀ hp0 hp1]
  rw [hmcw, hneg, Finset.mul_sum]
  refine Finset.sum_le_sum fun 𝒞 h𝒞 => ?_
  have h𝒞_anti : IsAntichainOn (activeVerts 𝒞) 𝒞 :=
    component_isAntichainOn (minFamily_isAntichainOn hℱ) h𝒞
  by_cases h2 : 2 ≤ (activeVerts 𝒞).card
  · exact hcomp 𝒞 h𝒞 h2
  · have hbound1 : ∀ E ∈ 𝒞, E.card ≤ 1 := fun E hE =>
      le_trans (Finset.card_le_card (h𝒞_anti.1 E hE).2) (by omega)
    have h1 := smallEdge_rank_one h𝒞_anti.1 hbound1 hq hp0 hp1
    have hlog_pos : 0 < - Real.log (1 - p) := by
      linarith [Real.log_neg (sub_pos.2 hp1) (by linarith : 1 - p < 1)]
    have hmcw_nn : 0 ≤ minCoverWeight (activeVerts 𝒞) 𝒞 q :=
      minCoverWeight_nonneg hq.le
    have hmul : (c * (- Real.log (1 - p)) / q) * minCoverWeight (activeVerts 𝒞) 𝒞 q ≤
        (- Real.log (1 - p) / q) * minCoverWeight (activeVerts 𝒞) 𝒞 q := by
      have : c * (- Real.log (1 - p)) / q ≤ - Real.log (1 - p) / q := by
        rw [div_le_div_iff_of_pos_right hq]
        nlinarith
      exact mul_le_mul_of_nonneg_right this hmcw_nn
    exact hmul.trans h1

/-! ## Theorem 1.1(a): Full 4-Regime Component-Localized + Harris Inequality ($C_0 = 6{,}500$) -/

private lemma comp_harris_a
    {V : Finset α} {𝒞 : Finset (Finset α)} (h𝒞 : IsAntichainOn V 𝒞)
    {q p : ℝ} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hgap : 900 * Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) *
        ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) * q ≤
      min p (1 / (2 * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)))) :
    ((2 / 3 : ℝ) * (- Real.log (1 - p)) / q) * minCoverWeight V 𝒞 q ≤ negLogIndep V 𝒞 p := by
  set r_c : ℕ := effRank 𝒞
  set Δ_c : ℕ := max 1 (maxDeg 𝒞)
  have hr1 : 1 ≤ r_c := effRank_ge_one 𝒞
  have hΔ1 : 1 ≤ Δ_c := le_max_left 1 _
  set p₀ : ℝ := min p (1 / (2 * (Δ_c : ℝ)))
  have hΔ_pos : (0 : ℝ) < (Δ_c : ℝ) := by positivity
  have hp₀0 : 0 < p₀ := lt_min hp0 (by positivity)
  rcases exists_harris_uMVT_density h𝒞.1 hp0 hp1 hp₀0 (min_le_left _ _)
      (show (0 : ℝ) < 1 / 5 by norm_num) (show (1 / 5 : ℝ) < 1 by norm_num) with
    ⟨ρ₀, hρ0, hρ_lt_p₀, hp₀_lt_ρ₀, hB_le⟩
  have hρ_lt_half : ρ₀ < 1 / (2 * (Δ_c : ℝ)) := lt_of_lt_of_le hρ_lt_p₀ (min_le_right _ _)
  have hL : max 180 (max (6 * (30 : ℝ)) (4 / (1 / 20 : ℝ))) *
      Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) ≤ ρ₀ / q := by
    have hmax : max 180 (max (6 * (30 : ℝ)) (4 / (1 / 20 : ℝ))) = 180 := by norm_num
    rw [hmax, le_div_iff₀ hq]
    linarith
  have hht := harris_thinning_bound h𝒞 hr1 (fun E hE => card_le_effRank hE)
    hΔ1 (le_max_right 1 _) hρ0 hρ_lt_half hq (by norm_num : (0 : ℝ) < 1 / 20)
    (by norm_num : (1 / 20 : ℝ) ≤ 1 / 10) (by norm_num : (30 : ℝ) ≤ 30) hL
  have hlog_pos : 0 < - Real.log (1 - p) := by
    linarith [Real.log_neg (sub_pos.2 hp1) (by linarith : 1 - p < 1)]
  have hB_nn : 0 ≤ expectedBlocked V 𝒞 ρ₀ :=
    expectedBlocked_nonneg h𝒞.1 hρ0 (lt_trans hρ_lt_p₀ (lt_of_le_of_lt (min_le_left _ _) hp1))
  have hM_nn : 0 ≤ negLogIndep V 𝒞 p / (- Real.log (1 - p)) :=
    div_nonneg (negLogIndep_nonneg h𝒞.1 hp0 hp1) hlog_pos.le
  have hsm : smallEdgeMult 30 < (1.0928 : ℝ) := smallEdgeMult_30_lt
  have hmcw : minCoverWeight V 𝒞 q ≤
      (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
    have h1 : smallEdgeMult 30 * (1 + (1 / 20 : ℝ)) * q * expectedBlocked V 𝒞 ρ₀ ≤
        (1.0928 : ℝ) * (1 + (1 / 20 : ℝ)) * q *
          ((1 / (1 - (1 / 5 : ℝ))) * (negLogIndep V 𝒞 p / (- Real.log (1 - p)))) := by
      have ha : smallEdgeMult 30 * (1 + (1 / 20 : ℝ)) * q ≤
          (1.0928 : ℝ) * (1 + (1 / 20 : ℝ)) * q := by nlinarith
      exact mul_le_mul ha hB_le hB_nn (by positivity)
    have h2 : (1.0928 : ℝ) * (1 + (1 / 20 : ℝ)) * q *
          ((1 / (1 - (1 / 5 : ℝ))) * (negLogIndep V 𝒞 p / (- Real.log (1 - p)))) ≤
        (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
      have : (1.0928 : ℝ) * (1 + 1 / 20) * (1 / (1 - 1 / 5)) ≤ 3 / 2 := by norm_num
      nlinarith [mul_nonneg hq.le hM_nn]
    exact hht.trans (h1.trans h2)
  refine of_mcw_le_inv_mul hq hp0 hp1 (by norm_num : (0 : ℝ) < 2 / 3) ?_
  simpa only [show ((2 / 3 : ℝ))⁻¹ = 3 / 2 by norm_num] using hmcw

private lemma comp_parkPham_a
    {V : Finset α} {𝒞 : Finset (Finset α)} (h𝒞 : IsHypergraphOn V 𝒞)
    {r_c : ℕ} (hr1 : 1 ≤ r_c) (hbound : ∀ E ∈ 𝒞, E.card ≤ r_c)
    {q p ρ₀ : ℝ} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 2 / 3) (hρp : ρ₀ < p)
    (hL_log : 1050 * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ ρ₀ / q)
    (hL_num : 21000 ≤ ρ₀ / q)
    (hM : negLogIndep V 𝒞 ρ₀ ≤ 1 / 10) :
    ((2 / 3 : ℝ) * (- Real.log (1 - p)) / q) * minCoverWeight V 𝒞 q ≤ negLogIndep V 𝒞 p := by
  have hpp := parkPham_sprinkle_bound_part2 h𝒞 hr1 hbound hq hρ0 hρ1.le
    (show (0 : ℝ) < 1 / 7 by norm_num) (show (1 / 7 : ℝ) < 1 by norm_num)
    (by linarith : (150 / (1 / 7 : ℝ)) * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ ρ₀ / q)
    (show (0 : ℝ) < 1 / 10 by norm_num) hM
  have hlog_ρ : 0 < - Real.log (1 - ρ₀) := by
    linarith [Real.log_neg (by linarith : 0 < 1 - ρ₀) (by linarith : 1 - ρ₀ < 1)]
  have hlog_p : 0 < - Real.log (1 - p) := by
    linarith [Real.log_neg (sub_pos.2 hp1) (by linarith : 1 - p < 1)]
  have hmono : negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀)) ≤
      negLogIndep V 𝒞 p / (- Real.log (1 - p)) :=
    monotoneOn_negLogIndep_div_neg_log h𝒞 ⟨hρ0, by linarith⟩ ⟨hp0, hp1⟩ hρp.le
  have hcoeff : (((1 + (1 / 7 : ℝ) * Real.log 3) / (1 - (1 / 7 : ℝ))) *
      ((Real.exp (1 / 10 : ℝ) - 1) / (1 / 10 : ℝ)) +
      110 * Real.exp (1 / 10 : ℝ) / ((1 / 7 : ℝ) * (ρ₀ / q))) ≤ 3 / 2 := by
    have hlog3 : Real.log 3 < 11 / 10 := log_three_lt_11_10
    have hexp : Real.exp (1 / 10 : ℝ) < 1.106 := exp_inv10_lt
    have hterm1 : ((1 + (1 / 7 : ℝ) * Real.log 3) / (1 - (1 / 7 : ℝ))) *
        ((Real.exp (1 / 10 : ℝ) - 1) / (1 / 10 : ℝ)) ≤ (1.35 : ℝ) * 1.06 := by
      have ha : (1 + (1 / 7 : ℝ) * Real.log 3) / (1 - (1 / 7 : ℝ)) ≤ 1.35 := by
        rw [div_le_iff₀ (by norm_num)]; linarith only [hlog3]
      have hb : (Real.exp (1 / 10 : ℝ) - 1) / (1 / 10 : ℝ) ≤ 1.06 := by
        rw [div_le_iff₀ (by norm_num)]; linarith only [hexp]
      have ha0 : 0 ≤ (1 + (1 / 7 : ℝ) * Real.log 3) / (1 - (1 / 7 : ℝ)) := by
        have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        positivity
      have hb0 : 0 ≤ (Real.exp (1 / 10 : ℝ) - 1) / (1 / 10 : ℝ) := by
        have : 1 ≤ Real.exp (1 / 10 : ℝ) := Real.one_le_exp (by norm_num)
        exact div_nonneg (by linarith only [this]) (by norm_num)
      nlinarith only [ha, hb, ha0, hb0]
    have hterm2 : 110 * Real.exp (1 / 10 : ℝ) / ((1 / 7 : ℝ) * (ρ₀ / q)) ≤ 0.05 := by
      rw [div_le_iff₀ (by positivity)]
      nlinarith
    linarith
  have hM_nn : 0 ≤ negLogIndep V 𝒞 ρ₀ := negLogIndep_nonneg h𝒞 hρ0 (by linarith)
  have hmcw : minCoverWeight V 𝒞 q ≤
      (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
    calc minCoverWeight V 𝒞 q
        ≤ (((1 + (1 / 7 : ℝ) * Real.log 3) / (1 - (1 / 7 : ℝ))) *
            ((Real.exp (1 / 10 : ℝ) - 1) / (1 / 10 : ℝ)) +
            110 * Real.exp (1 / 10 : ℝ) / ((1 / 7 : ℝ) * (ρ₀ / q))) *
            (q / (- Real.log (1 - ρ₀))) * negLogIndep V 𝒞 ρ₀ := hpp
      _ ≤ (3 / 2 : ℝ) * (q / (- Real.log (1 - ρ₀))) * negLogIndep V 𝒞 ρ₀ := by
            have h1 : 0 ≤ (q / (- Real.log (1 - ρ₀))) * negLogIndep V 𝒞 ρ₀ := by positivity
            have : (3 / 2 : ℝ) * (q / (- Real.log (1 - ρ₀))) * negLogIndep V 𝒞 ρ₀ =
                (3 / 2 : ℝ) * ((q / (- Real.log (1 - ρ₀))) * negLogIndep V 𝒞 ρ₀) := by ring
            rw [this, mul_assoc]
            exact mul_le_mul_of_nonneg_right hcoeff h1
      _ = (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀))) := by ring
      _ ≤ (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
  refine of_mcw_le_inv_mul hq hp0 hp1 (by norm_num : (0 : ℝ) < 2 / 3) ?_
  simpa only [show ((2 / 3 : ℝ))⁻¹ = 3 / 2 by norm_num] using hmcw

private lemma comp_global_a
    {V : Finset α} {𝒞 : Finset (Finset α)} (h𝒞 : IsAntichainOn V 𝒞)
    (hV2 : 2 ≤ V.card) (hrN : effRank 𝒞 ≤ V.card)
    {q p : ℝ} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hnotlin : p < 5 * (effRank 𝒞 : ℝ) * q)
    (hgap : 6500 * Real.log (V.card : ℝ) * Real.log (Real.exp 1 * (effRank 𝒞 : ℝ)) * q ≤ p) :
    ((2 / 3 : ℝ) * (- Real.log (1 - p)) / q) * minCoverWeight V 𝒞 q ≤ negLogIndep V 𝒞 p := by
  set r_c : ℕ := effRank 𝒞
  have hr1 : 1 ≤ r_c := effRank_ge_one 𝒞
  have hbound : ∀ E ∈ 𝒞, E.card ≤ r_c := fun E hE => card_le_effRank hE
  have hlog_mono : Real.log ((max 2 r_c : ℕ) : ℝ) ≤ Real.log (V.card : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast max_le hV2 hrN)
  have hlog_er_pos : 0 < Real.log (Real.exp 1 * (r_c : ℝ)) := by
    have : (1 : ℝ) < Real.exp 1 * (r_c : ℝ) := by
      have : (1 : ℝ) ≤ (r_c : ℝ) := by exact_mod_cast hr1
      nlinarith [Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_pos this
  have hr_ge : 211386 ≤ r_c := by
    apply global_rank_lb hr1
    have h1 : 6500 * Real.log ((max 2 r_c : ℕ) : ℝ) * Real.log (Real.exp 1 * (r_c : ℝ)) * q <
        5 * (r_c : ℝ) * q := by
      have hmul : 6500 * Real.log ((max 2 r_c : ℕ) : ℝ) * Real.log (Real.exp 1 * (r_c : ℝ)) * q ≤
          6500 * Real.log (V.card : ℝ) * Real.log (Real.exp 1 * (r_c : ℝ)) * q := by
        have : 0 ≤ 6500 * Real.log (Real.exp 1 * (r_c : ℝ)) * q := by positivity
        nlinarith
      exact lt_of_le_of_lt (hmul.trans hgap) hnotlin
    have h2 : 6500 * Real.log ((max 2 r_c : ℕ) : ℝ) * Real.log (Real.exp 1 * (r_c : ℝ)) <
        5 * (r_c : ℝ) := by
      nlinarith
    linarith
  rcases exists_sqrt_uMVT_density h𝒞.1 hp0 hp1 (show (0 : ℝ) < 3 / 10 by norm_num)
      (show (3 / 10 : ℝ) ≤ 1 / 3 by norm_num) with
    ⟨ρ₀, hρ0, hρ1, hρp, hρ_lb, hBD_le⟩
  set L : ℝ := ρ₀ / q
  set Λ : ℝ := Real.log (V.card : ℝ)
  have hL : 585 * Λ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ L := by
    dsimp [L, Λ]
    rw [le_div_iff₀ hq]
    nlinarith
  have hΛ_gt : (12 : ℝ) < Λ := by
    have hle : (211385 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (show 211385 ≤ V.card by omega)
    have h1 := Real.log_le_log (by norm_num) hle
    linarith [log_211385_gt]
  have hlog_er_gt : (13 : ℝ) < Real.log (Real.exp 1 * (r_c : ℝ)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have hle : (211385 : ℝ) ≤ (r_c : ℝ) := by exact_mod_cast (show 211385 ≤ r_c by omega)
    have h1 := Real.log_le_log (by norm_num) hle
    linarith [log_211385_gt]
  set K_floor : ℝ := ((2 / 3 : ℝ) / 100) * L
  have hKfloor : (39 / 10 : ℝ) * Λ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ K_floor := by
    dsimp [K_floor]; linarith
  have hlog_p : 0 < - Real.log (1 - p) := by
    linarith [Real.log_neg (sub_pos.2 hp1) (by linarith : 1 - p < 1)]
  by_cases hr_small : (r_c : ℝ) ≤ K_floor
  · have hgap_sr : (100 : ℝ) * (r_c : ℝ) * q ≤ ρ₀ := by
      have : (100 : ℝ) * K_floor * q = (2 / 3 : ℝ) * ρ₀ := by
        dsimp [K_floor, L]; field_simp [hq.ne']
      nlinarith
    have hsm := smallEdge_mult_bound h𝒞.1 hr1 hbound hq (by norm_num : (2 : ℝ) ≤ 100)
      hρ0 (by linarith) hgap_sr
    have hmono := monotoneOn_negLogIndep_div_neg_log h𝒞.1 ⟨hρ0, by linarith⟩ ⟨hp0, hp1⟩ hρp.le
    have hmcw : minCoverWeight V 𝒞 q ≤
        (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
      have h1 : smallEdgeMult 100 ≤ 3 / 2 := by linarith [smallEdgeMult_100_lt]
      have hM_nn : 0 ≤ negLogIndep V 𝒞 p / (- Real.log (1 - p)) :=
        div_nonneg (negLogIndep_nonneg h𝒞.1 hp0 hp1) hlog_p.le
      calc minCoverWeight V 𝒞 q
          ≤ smallEdgeMult 100 * q * (negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀))) := hsm
        _ ≤ smallEdgeMult 100 * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
              have hsm_pos : 0 < smallEdgeMult 100 := lt_trans zero_lt_one (smallEdgeMult_gt_one (by norm_num))
              exact mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
              have : 0 ≤ q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by positivity
              nlinarith
    refine of_mcw_le_inv_mul hq hp0 hp1 (by norm_num : (0 : ℝ) < 2 / 3) ?_
    simpa only [show ((2 / 3 : ℝ))⁻¹ = 3 / 2 by norm_num] using hmcw
  · push Not at hr_small
    by_cases hM : negLogIndep V 𝒞 ρ₀ ≤ 1 / 10
    · exact comp_parkPham_a h𝒞.1 hr1 hbound hq hp0 hp1 hρ0 hρ1 hρp
        (by nlinarith) (by nlinarith) hM
    · push Not at hM
      have hbg := backward_global_bound h𝒞 hr_ge hrN hbound hρ0 hρ1 hq
        (by norm_num : (30 : ℝ) ≤ 100) (by norm_num : (0 : ℝ) < 1 / 100)
        (by norm_num : (1 / 100 : ℝ) ≤ 1 / 100) (by norm_num : (1 : ℝ) ≤ 1)
        (by simpa using hL) hKfloor hr_small (by norm_num : (1e-14 : ℝ) / 1 ≤ 1 / 100)
      dsimp only at hbg
      have hM_lb : (1 / 11 : ℝ) < negLogIndep V 𝒞 p / (- Real.log (1 - p)) := by
        have hlog_ρ_lt : - Real.log (1 - ρ₀) < 11 / 10 := by
          have h1 : (1 / 3 : ℝ) < 1 - ρ₀ := by linarith
          have h2 := Real.log_lt_log (by norm_num) h1
          rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h2
          linarith [log_three_lt_11_10]
        have hlog_ρ_pos : 0 < - Real.log (1 - ρ₀) := by
          linarith [Real.log_neg (by linarith : 0 < 1 - ρ₀) (by linarith : 1 - ρ₀ < 1)]
        have h1 : (1 / 11 : ℝ) < negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀)) := by
          rw [lt_div_iff₀ hlog_ρ_pos]; linarith
        exact lt_of_lt_of_le h1
          (monotoneOn_negLogIndep_div_neg_log h𝒞.1 ⟨hρ0, by linarith⟩ ⟨hp0, hp1⟩ hρp.le)
      -- Bound the tail term by 2e-4
      have htail : 4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
          (1 - Real.exp (-(1 / 20 : ℝ) * Λ)) ≤ 2e-4 := by
        have hK_gt : (600 : ℝ) < K_floor := by nlinarith
        have hden : (1 / 3 : ℝ) ≤ 1 - Real.exp (-(1 / 20 : ℝ) * Λ) := by
          have h1 : (3 / 5 : ℝ) ≤ (1 / 20 : ℝ) * Λ := by linarith
          have h2 : Real.exp (-(1 / 20 : ℝ) * Λ) ≤ Real.exp (-(3 / 5 : ℝ)) :=
            Real.exp_le_exp.2 (by linarith)
          have h3 : (8 / 5 : ℝ) ≤ Real.exp (3 / 5 : ℝ) := by
            linarith [Real.add_one_le_exp (3 / 5 : ℝ)]
          have h4 : Real.exp (-(3 / 5 : ℝ)) ≤ 5 / 8 := by
            rw [Real.exp_neg]
            exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by linarith)
          linarith
        have hnum : 4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) ≤ 4e-5 := by
          set u : ℝ := (1 / 20 : ℝ) * K_floor * Λ
          have hu : 360 < u := by dsimp [u]; nlinarith only [hK_gt, hΛ_gt]
          have hpow4 : (u / 4) ^ 4 ≤ Real.exp u := by
            have h1 : u / 4 ≤ Real.exp (u / 4) := by linarith only [Real.add_one_le_exp (u / 4)]
            have h2 := pow_le_pow_left₀ (by linarith only [hu]) h1 4
            have heq : (Real.exp (u / 4)) ^ 4 = Real.exp u := by
              rw [← Real.exp_nat_mul]; congr 1; ring
            rwa [heq] at h2
          have hexp_neg : Real.exp (-u) ≤ 256 / u ^ 4 := by
            rw [Real.exp_neg, le_div_iff₀ (by positivity)]
            have : u ^ 4 = 256 * (u / 4) ^ 4 := by ring
            have h1 : (Real.exp u)⁻¹ * (256 * (u / 4) ^ 4) ≤ (Real.exp u)⁻¹ * (256 * Real.exp u) := by
              gcongr
            rw [← this] at h1
            have h2 : (Real.exp u)⁻¹ * (256 * Real.exp u) = 256 := by
              field_simp [(Real.exp_pos u).ne']
            linarith only [h1, h2]
          have hK_eq : K_floor = 20 * u / Λ := by dsimp [u]; field_simp [hΛ_gt.ne']
          have hK_le : 4 * K_floor ≤ 7 * u := by
            rw [hK_eq, mul_div_assoc', div_le_iff₀ (by linarith only [hΛ_gt])]
            nlinarith only [hΛ_gt, hu]
          have hneg : -(1 / 20 : ℝ) * K_floor * Λ = -u := by dsimp [u]; ring
          rw [hneg]
          have hu3 : (360 : ℝ) ^ 3 ≤ u ^ 3 := pow_le_pow_left₀ (by norm_num) hu.le 3
          calc 4 * K_floor * Real.exp (-u)
              ≤ (7 * u) * (256 / u ^ 4) :=
                mul_le_mul hK_le hexp_neg (Real.exp_pos _).le (by positivity)
            _ = 1792 / u ^ 3 := by field_simp [hu.ne']; norm_num
            _ ≤ 4e-5 := by
                rw [div_le_iff₀ (by positivity)]
                linarith only [hu3, show (1792 : ℝ) ≤ 4e-5 * 360 ^ 3 by norm_num]
        calc 4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
              (1 - Real.exp (-(1 / 20 : ℝ) * Λ))
            ≤ 4e-5 / (1 / 3 : ℝ) := div_le_div₀ (by norm_num) hnum (by norm_num) hden
          _ ≤ 2e-4 := by norm_num
      have hBD_nn : 0 ≤ expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀ :=
        add_nonneg (expectedBlocked_nonneg h𝒞.1 hρ0 (by linarith only [hρ1]))
          (hcSlack_nonneg h𝒞.1 hρ0 (by linarith only [hρ1]))
      have hsm : smallEdgeMult 100 < (1.0326 : ℝ) := smallEdgeMult_100_lt
      have hmcw : minCoverWeight V 𝒞 q ≤
          (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
        set Mnorm : ℝ := negLogIndep V 𝒞 p / (- Real.log (1 - p))
        have hM_nn : 0 ≤ Mnorm := by linarith only [hM_lb]
        have h1 : smallEdgeMult 100 * q *
              ((1 + (1 / 100 : ℝ)) * (expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀)) ≤
            (1.0326 : ℝ) * q * ((101 / 100 : ℝ) * ((1 / (1 - (3 / 10 : ℝ))) * Mnorm)) := by
          have ha : smallEdgeMult 100 * q ≤ (1.0326 : ℝ) * q :=
            mul_le_mul_of_nonneg_right hsm.le hq.le
          have hb : (1 + (1 / 100 : ℝ)) * (expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀) ≤
              (101 / 100 : ℝ) * ((1 / (1 - (3 / 10 : ℝ))) * Mnorm) := by
            nlinarith only [hBD_le]
          exact mul_le_mul ha hb (by positivity) (by positivity)
        have h2 : (4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
              (1 - Real.exp (-(1 / 20 : ℝ) * Λ))) * q ≤
            (22e-4 : ℝ) * (q * Mnorm) := by
          have h2a : (4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
                (1 - Real.exp (-(1 / 20 : ℝ) * Λ))) * q ≤ 2e-4 * q :=
            mul_le_mul_of_nonneg_right htail hq.le
          nlinarith only [h2a, hM_lb, hq]
        have h3 : (1.0326 : ℝ) * (101 / 100 : ℝ) * (1 / (1 - (3 / 10 : ℝ))) + 22e-4 ≤ 3 / 2 := by
          norm_num
        have hqM : 0 ≤ q * Mnorm := mul_nonneg hq.le hM_nn
        have h4 := mul_le_mul_of_nonneg_right h3 hqM
        have hrew : (1.0326 : ℝ) * q * ((101 / 100 : ℝ) * ((1 / (1 - (3 / 10 : ℝ))) * Mnorm)) +
              (22e-4 : ℝ) * (q * Mnorm) =
            ((1.0326 : ℝ) * (101 / 100 : ℝ) * (1 / (1 - (3 / 10 : ℝ))) + 22e-4) * (q * Mnorm) := by
          ring
        have hbg' : minCoverWeight V 𝒞 q ≤
            smallEdgeMult 100 * q * ((1 + (1 / 100 : ℝ)) * (expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀)) +
            (4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
              (1 - Real.exp (-(1 / 20 : ℝ) * Λ))) * q := hbg
        linarith only [hbg', h1, h2, hrew, h4]
      refine of_mcw_le_inv_mul hq hp0 hp1 (by norm_num : (0 : ℝ) < 2 / 3) ?_
      simpa only [show ((2 / 3 : ℝ))⁻¹ = 3 / 2 by norm_num] using hmcw

private lemma comp_local_a
    {V : Finset α} {𝒞 : Finset (Finset α)} (h𝒞 : IsAntichainOn V 𝒞)
    {q p : ℝ} (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hnotlin : p < 5 * (effRank 𝒞 : ℝ) * q)
    (hgap : 20000 *
      max (Real.log (Real.exp 1 * (effRank 𝒞 : ℝ)))
        (max (Real.log (Real.exp 1 * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)))
          (min (Real.sqrt (Real.log ((max 2 𝒞.card : ℕ) : ℝ)))
            (Real.sqrt ((effRank 𝒞 : ℝ) * Real.log (2 * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)))))) * q ≤ p) :
    ((2 / 3 : ℝ) * (- Real.log (1 - p)) / q) * minCoverWeight V 𝒞 q ≤ negLogIndep V 𝒞 p := by
  set r_c : ℕ := effRank 𝒞
  set Δ_c : ℕ := max 1 (maxDeg 𝒞)
  set X_c : ℝ := max (Real.log (Real.exp 1 * (r_c : ℝ)))
    (max (Real.log (Real.exp 1 * (Δ_c : ℝ)))
      (min (Real.sqrt (Real.log ((max 2 𝒞.card : ℕ) : ℝ)))
        (Real.sqrt ((r_c : ℝ) * Real.log (2 * (Δ_c : ℝ))))))
  have hr1 : 1 ≤ r_c := effRank_ge_one 𝒞
  have hΔ1 : 1 ≤ Δ_c := le_max_left 1 _
  have hbound : ∀ E ∈ 𝒞, E.card ≤ r_c := fun E hE => card_le_effRank hE
  have hlog_er_le_X : Real.log (Real.exp 1 * (r_c : ℝ)) ≤ X_c := le_max_left _ _
  have hlog_eΔ_le_X : Real.log (Real.exp 1 * (Δ_c : ℝ)) ≤ X_c :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hr_ge : 47035 ≤ r_c := by
    apply local_rank_lb hr1
    have h1 : 20000 * Real.log (Real.exp 1 * (r_c : ℝ)) * q < 5 * (r_c : ℝ) * q := by
      have : 20000 * Real.log (Real.exp 1 * (r_c : ℝ)) * q ≤ 20000 * X_c * q := by nlinarith
      exact lt_of_le_of_lt (this.trans hgap) hnotlin
    nlinarith
  rcases exists_sqrt_uMVT_density h𝒞.1 hp0 hp1 (show (0 : ℝ) < 3 / 10 by norm_num)
      (show (3 / 10 : ℝ) ≤ 1 / 3 by norm_num) with
    ⟨ρ₀, hρ0, hρ1, hρp, hρ_lb, hBD_le⟩
  set L : ℝ := ρ₀ / q
  have hL : 1800 * X_c ≤ L := by
    dsimp [L]; rw [le_div_iff₀ hq]; nlinarith
  have hlog_er_gt : (11.7585 : ℝ) < Real.log (Real.exp 1 * (r_c : ℝ)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have hle : (47034 : ℝ) ≤ (r_c : ℝ) := by exact_mod_cast (show 47034 ≤ r_c by omega)
    linarith [log_47034_gt, Real.log_le_log (by norm_num) hle]
  set K_floor : ℝ := ((2 / 3 : ℝ) / 100) * L
  have hKfloor : 12 * X_c ≤ K_floor := by dsimp [K_floor]; linarith
  have hlog_p : 0 < - Real.log (1 - p) := by
    linarith [Real.log_neg (sub_pos.2 hp1) (by linarith : 1 - p < 1)]
  by_cases hr_small : (r_c : ℝ) ≤ K_floor
  · have hgap_sr : (100 : ℝ) * (r_c : ℝ) * q ≤ ρ₀ := by
      have : (100 : ℝ) * K_floor * q = (2 / 3 : ℝ) * ρ₀ := by
        dsimp [K_floor, L]; field_simp [hq.ne']
      nlinarith
    have hsm := smallEdge_mult_bound h𝒞.1 hr1 hbound hq (by norm_num : (2 : ℝ) ≤ 100)
      hρ0 (by linarith) hgap_sr
    have hmono := monotoneOn_negLogIndep_div_neg_log h𝒞.1 ⟨hρ0, by linarith⟩ ⟨hp0, hp1⟩ hρp.le
    have hmcw : minCoverWeight V 𝒞 q ≤
        (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
      have h1 : smallEdgeMult 100 ≤ 3 / 2 := by linarith [smallEdgeMult_100_lt]
      have hM_nn : 0 ≤ negLogIndep V 𝒞 p / (- Real.log (1 - p)) :=
        div_nonneg (negLogIndep_nonneg h𝒞.1 hp0 hp1) hlog_p.le
      calc minCoverWeight V 𝒞 q
          ≤ smallEdgeMult 100 * q * (negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀))) := hsm
        _ ≤ smallEdgeMult 100 * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
              have hsm_pos : 0 < smallEdgeMult 100 := lt_trans zero_lt_one (smallEdgeMult_gt_one (by norm_num))
              exact mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
              have : 0 ≤ q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by positivity
              nlinarith
    refine of_mcw_le_inv_mul hq hp0 hp1 (by norm_num : (0 : ℝ) < 2 / 3) ?_
    simpa only [show ((2 / 3 : ℝ))⁻¹ = 3 / 2 by norm_num] using hmcw
  · push Not at hr_small
    by_cases hM : negLogIndep V 𝒞 ρ₀ ≤ 1 / 10
    · exact comp_parkPham_a h𝒞.1 hr1 hbound hq hp0 hp1 hρ0 hρ1 hρp
        (by linarith) (by nlinarith) hM
    · push Not at hM
      by_cases hρ_harris : ρ₀ < 1 / (2 * (Δ_c : ℝ))
      · have hlog_prod : Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) ≤ 2 * X_c := by
          have hr_pos : (0 : ℝ) < (r_c : ℝ) := by positivity
          have hΔ_pos : (0 : ℝ) < (Δ_c : ℝ) := by positivity
          have h1 : Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) =
              Real.log (Real.exp 1 * (r_c : ℝ)) + Real.log (Δ_c : ℝ) := by
            rw [Real.log_mul (by positivity) hΔ_pos.ne']
          have h2 : Real.log (Δ_c : ℝ) ≤ Real.log (Real.exp 1 * (Δ_c : ℝ)) := by
            rw [Real.log_mul (Real.exp_pos 1).ne' hΔ_pos.ne', Real.log_exp]; linarith
          linarith
        have hLh : max 180 (max (6 * (100 : ℝ)) (4 / (1 / 100 : ℝ))) *
            Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) ≤ L := by
          have hmax : max 180 (max (6 * (100 : ℝ)) (4 / (1 / 100 : ℝ))) = 600 := by norm_num
          rw [hmax]; linarith
        have hht := harris_thinning_bound h𝒞 hr1 hbound hΔ1 (le_max_right 1 _)
          hρ0 hρ_harris hq (by norm_num : (0 : ℝ) < 1 / 100) (by norm_num : (1 / 100 : ℝ) ≤ 1 / 10)
          (by norm_num : (30 : ℝ) ≤ 100) hLh
        have hB_le : expectedBlocked V 𝒞 ρ₀ ≤
            (1 / (1 - (3 / 10 : ℝ))) * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
          linarith [hcSlack_nonneg h𝒞.1 hρ0 (by linarith)]
        have hB_nn : 0 ≤ expectedBlocked V 𝒞 ρ₀ := expectedBlocked_nonneg h𝒞.1 hρ0 (by linarith)
        have hM_nn : 0 ≤ negLogIndep V 𝒞 p / (- Real.log (1 - p)) :=
          div_nonneg (negLogIndep_nonneg h𝒞.1 hp0 hp1) hlog_p.le
        have hsm : smallEdgeMult 100 < (1.0326 : ℝ) := smallEdgeMult_100_lt
        have hmcw : minCoverWeight V 𝒞 q ≤
            (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
          have h1 : smallEdgeMult 100 * (1 + (1 / 100 : ℝ)) * q * expectedBlocked V 𝒞 ρ₀ ≤
              (1.0326 : ℝ) * (101 / 100 : ℝ) * q *
                ((1 / (1 - (3 / 10 : ℝ))) * (negLogIndep V 𝒞 p / (- Real.log (1 - p)))) := by
            have ha : smallEdgeMult 100 * (1 + (1 / 100 : ℝ)) * q ≤
                (1.0326 : ℝ) * (101 / 100 : ℝ) * q := by nlinarith
            exact mul_le_mul ha hB_le hB_nn (by positivity)
          have h2 : (1.0326 : ℝ) * (101 / 100 : ℝ) * (1 / (1 - (3 / 10 : ℝ))) ≤ 3 / 2 := by norm_num
          nlinarith [mul_nonneg hq.le hM_nn]
        refine of_mcw_le_inv_mul hq hp0 hp1 (by norm_num : (0 : ℝ) < 2 / 3) ?_
        simpa only [show ((2 / 3 : ℝ))⁻¹ = 3 / 2 by norm_num] using hmcw
      · push Not at hρ_harris
        have hbl := backward_local_bound h𝒞 hr_ge hbound hΔ1 (le_max_right 1 _)
          hρ_harris hρ1 hq (by norm_num : (30 : ℝ) ≤ 100) (by norm_num : (0 : ℝ) < 1 / 100)
          (by norm_num : (1 / 100 : ℝ) ≤ 1 / 100) (by norm_num : (1 : ℝ) ≤ 1)
          (by norm_num : (105 : ℝ) ≤ 105) (by rw [mul_one]; exact hL) hKfloor hr_small
          (by change 105 ≤ K_floor; linarith only [hKfloor, hlog_er_le_X, hlog_er_gt])
          (by norm_num : (1e-12 : ℝ) / 1 ≤ 1 / 100)
        have hM_lb : (1 / 11 : ℝ) < negLogIndep V 𝒞 p / (- Real.log (1 - p)) := by
          have hlog_ρ_lt : - Real.log (1 - ρ₀) < 11 / 10 := by
            have h1 : (1 / 3 : ℝ) < 1 - ρ₀ := by linarith only [hρ1]
            have h2 := Real.log_lt_log (by norm_num) h1
            rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h2
            linarith only [h2, log_three_lt_11_10]
          have hlog_ρ_pos : 0 < - Real.log (1 - ρ₀) := by
            linarith only [Real.log_neg (by linarith only [hρ1] : 0 < 1 - ρ₀)
              (by linarith only [hρ0] : 1 - ρ₀ < 1)]
          have h1 : (1 / 11 : ℝ) < negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀)) := by
            rw [lt_div_iff₀ hlog_ρ_pos]; linarith only [hM, hlog_ρ_lt]
          exact lt_of_lt_of_le h1
            (monotoneOn_negLogIndep_div_neg_log h𝒞.1 ⟨hρ0, by linarith only [hρ1]⟩ ⟨hp0, hp1⟩ hρp.le)
        have hBD_nn : 0 ≤ expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀ :=
          add_nonneg (expectedBlocked_nonneg h𝒞.1 hρ0 (by linarith only [hρ1]))
            (hcSlack_nonneg h𝒞.1 hρ0 (by linarith only [hρ1]))
        have hsm : smallEdgeMult 100 < (1.0326 : ℝ) := smallEdgeMult_100_lt
        have hexp105 : Real.exp (-105 : ℝ) < 1e-6 := exp_neg_105_lt
        have hlog3 : Real.log 3 < 11 / 10 := log_three_lt_11_10
        have hmcw : minCoverWeight V 𝒞 q ≤
            (3 / 2 : ℝ) * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
          set Mnorm : ℝ := negLogIndep V 𝒞 p / (- Real.log (1 - p))
          have hM_nn : 0 ≤ Mnorm := by linarith only [hM_lb]
          have hcoeff : smallEdgeMult 100 + 2 * Real.exp (-105 : ℝ) * Real.log 3 ≤ 1.033 := by
            have h1 : 2 * Real.exp (-105 : ℝ) * Real.log 3 ≤ 2 * (1e-6 : ℝ) * (11 / 10 : ℝ) := by
              have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
              have hexp_pos : 0 < Real.exp (-105 : ℝ) := Real.exp_pos _
              nlinarith only [hexp105, hlog3, hlog3_nn, hexp_pos]
            linarith only [hsm, h1]
          have h1 : (smallEdgeMult 100 + 2 * Real.exp (-105 : ℝ) * Real.log 3) * q *
                ((1 + (1 / 100 : ℝ)) * (expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀)) ≤
              (1.033 : ℝ) * q * ((101 / 100 : ℝ) * ((1 / (1 - (3 / 10 : ℝ))) * Mnorm)) := by
            have ha : (smallEdgeMult 100 + 2 * Real.exp (-105 : ℝ) * Real.log 3) * q ≤
                (1.033 : ℝ) * q := mul_le_mul_of_nonneg_right hcoeff hq.le
            have hb : (1 + (1 / 100 : ℝ)) * (expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀) ≤
                (101 / 100 : ℝ) * ((1 / (1 - (3 / 10 : ℝ))) * Mnorm) := by
              nlinarith only [hBD_le]
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h2 : (2 * Real.exp (-105 : ℝ)) * q ≤ (22e-6 : ℝ) * q * Mnorm := by
            have h2a : (2 * Real.exp (-105 : ℝ)) * q ≤ (2e-6 : ℝ) * q :=
              mul_le_mul_of_nonneg_right (by linarith only [hexp105]) hq.le
            nlinarith only [h2a, hM_lb, hq]
          have h3 : (1.033 : ℝ) * (101 / 100 : ℝ) * (1 / (1 - (3 / 10 : ℝ))) + 22e-6 ≤ 3 / 2 := by
            norm_num
          have hqM : 0 ≤ q * Mnorm := mul_nonneg hq.le hM_nn
          nlinarith only [hbl, h1, h2, h3, hqM]
        refine of_mcw_le_inv_mul hq hp0 hp1 (by norm_num : (0 : ℝ) < 2 / 3) ?_
        simpa only [show ((2 / 3 : ℝ))⁻¹ = 3 / 2 by norm_num] using hmcw

/-- Theorem 1.1(a) (Log Form):
for every hypergraph $\mathcal{F}$ on $V_0$, $q > 0$, and $p \in (0, 1)$ satisfying either
$p \ge K_*(\mathcal{F}_0) q$ or $\min(p, \frac{1}{2\Delta_0}) \ge 900 \ln(e r_0 \Delta_0) q$,
$$M_p(\mathcal{F}) \ge \frac{2(-\ln(1 - p))}{3 q} \tau_q(\mathcal{F}).$$ -/
theorem cover_probability_ineq_a
    (V₀ : Finset α) (ℱ : Finset (Finset α)) (hℱ : IsHypergraphOn V₀ ℱ)
    (q p : ℝ) (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hgap :
      unifiedThresholdMult (minFamily ℱ) * q ≤ p ∨
      900 * Real.log (Real.exp 1 * (effRank (minFamily ℱ) : ℝ) *
        ((max 1 (maxDeg (minFamily ℱ)) : ℕ) : ℝ)) * q ≤
        min p (1 / (2 * ((max 1 (maxDeg (minFamily ℱ)) : ℕ) : ℝ)))) :
    (2 * (- Real.log (1 - p)) / (3 * q)) * minCoverWeight V₀ ℱ q ≤ negLogIndep V₀ ℱ p := by
  have heq : 2 * (- Real.log (1 - p)) / (3 * q) = (2 / 3 : ℝ) * (- Real.log (1 - p)) / q := by ring
  rw [heq]
  refine reduce_to_components hℱ hq hp0 hp1 (by norm_num) (by norm_num) fun 𝒞 h𝒞 hV2 => ?_
  set ℱ₀ := minFamily ℱ
  have h𝒞_anti : IsAntichainOn (activeVerts 𝒞) 𝒞 :=
    component_isAntichainOn (minFamily_isAntichainOn hℱ) h𝒞
  have hr_le : (effRank 𝒞 : ℝ) ≤ (effRank ℱ₀ : ℝ) := by exact_mod_cast component_effRank_le h𝒞
  have hΔ_le : ((max 1 (maxDeg 𝒞) : ℕ) : ℝ) ≤ ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) := by
    exact_mod_cast max_le_max_left 1 (component_maxDeg_le h𝒞)
  have hN_le : ((activeVerts 𝒞).card : ℝ) ≤ (maxCompVerts ℱ₀ : ℝ) := by
    exact_mod_cast component_card_activeVerts_le h𝒞
  have hr_pos : (0 : ℝ) < (effRank 𝒞 : ℝ) := by
    have := effRank_ge_one 𝒞; positivity
  have hΔ_pos : (0 : ℝ) < ((max 1 (maxDeg 𝒞) : ℕ) : ℝ) := by
    have : 1 ≤ max 1 (maxDeg 𝒞) := le_max_left 1 _; positivity
  have hlog_er_le : Real.log (Real.exp 1 * (effRank 𝒞 : ℝ)) ≤
      Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ)) :=
    Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
  have hlog_erΔ_le :
      Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) ≤
      Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    have : Real.exp 1 * (effRank 𝒞 : ℝ) ≤ Real.exp 1 * (effRank ℱ₀ : ℝ) := by
      nlinarith [Real.exp_pos 1]
    exact mul_le_mul this hΔ_le hΔ_pos.le (by positivity)
  by_cases hlin : 5 * (effRank 𝒞 : ℝ) * q ≤ p
  · have h5 := smallEdge_linear_5r h𝒞_anti.1 (effRank_ge_one 𝒞)
      (fun E hE => card_le_effRank hE) hq hp0 hp1 hlin
    rw [← heq]; exact h5
  · push Not at hlin
    rcases hgap with hK | hH
    · unfold unifiedThresholdMult at hK
      simp only [min_mul_of_nonneg _ _ hq.le, min_le_iff] at hK
      rcases hK with h1 | h2 | h3 | h4
      · linarith [show 5 * (effRank 𝒞 : ℝ) * q ≤ 5 * (effRank ℱ₀ : ℝ) * q by nlinarith]
      · refine comp_global_a h𝒞_anti hV2 (effRank_le_card_activeVerts (by omega)) hq hp0 hp1 hlin ?_
        have hlogN : Real.log ((activeVerts 𝒞).card : ℝ) ≤ Real.log (maxCompVerts ℱ₀ : ℝ) :=
          Real.log_le_log (by positivity) hN_le
        have hlogN_nn : 0 ≤ Real.log ((activeVerts 𝒞).card : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ (activeVerts 𝒞).card by omega))
        have hloger_nn : 0 ≤ Real.log (Real.exp 1 * (effRank 𝒞 : ℝ)) := by
          have : 1 ≤ Real.exp 1 * (effRank 𝒞 : ℝ) := by
            have : (1 : ℝ) ≤ (effRank 𝒞 : ℝ) := by exact_mod_cast effRank_ge_one 𝒞
            nlinarith [Real.add_one_le_exp (1 : ℝ)]
          exact Real.log_nonneg this
        have hmul : Real.log ((activeVerts 𝒞).card : ℝ) * Real.log (Real.exp 1 * (effRank 𝒞 : ℝ)) ≤
            Real.log (maxCompVerts ℱ₀ : ℝ) * Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ)) :=
          mul_le_mul hlogN hlog_er_le hloger_nn (le_trans hlogN_nn hlogN)
        nlinarith
      · refine comp_harris_a h𝒞_anti hq hp0 hp1 ?_
        have hΔ0_ge : (1 : ℝ) ≤ ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) := by
          exact_mod_cast le_max_left 1 (maxDeg ℱ₀)
        have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) *
            ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) := by
          have hr0 : (1 : ℝ) ≤ (effRank ℱ₀ : ℝ) := by exact_mod_cast effRank_ge_one ℱ₀
          have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have h1 : 1 ≤ Real.exp 1 * (effRank ℱ₀ : ℝ) := by nlinarith only [he1, hr0]
          have h2 : 1 ≤ Real.exp 1 * (effRank ℱ₀ : ℝ) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) := by
            nlinarith only [h1, hΔ0_ge]
          exact Real.log_nonneg h2
        refine le_min ?_ ?_
        · have hle1 : 900 * Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) *
                ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) * q ≤
              1800 * Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) *
                ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q := by
            nlinarith only [hlog_erΔ_le, hlog_nn, hq]
          have hle2 : 1800 * Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) *
                ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q ≤
              1800 * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) *
                Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) *
                  ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q := by
            have h0 : 0 ≤ 1800 * Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) *
                ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q := by
              nlinarith only [hlog_nn, hq]
            nlinarith only [hΔ0_ge, h0]
          linarith only [hle1, hle2, h3]
        · rw [le_div_iff₀ (by positivity)]
          have : 900 * Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) *
                ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) * q *
                (2 * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) ≤
              1800 * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) *
                Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) *
                  ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q := by
            have hprod : Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) *
                  ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ) ≤
                Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) *
                  ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) :=
              mul_le_mul hlog_erΔ_le hΔ_le hΔ_pos.le hlog_nn
            nlinarith
          linarith
      · refine comp_local_a h𝒞_anti hq hp0 hp1 hlin ?_
        have hX := localDegScale_component_le h𝒞
        dsimp only at hX
        nlinarith
    · refine comp_harris_a h𝒞_anti hq hp0 hp1 ?_
      have hmin_le : min p (1 / (2 * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ))) ≤
          min p (1 / (2 * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ))) := by
        refine min_le_min_left p ?_
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith)
      have h1 : 900 * Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) *
            ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) * q ≤
          900 * Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) *
            ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q := by nlinarith
      exact h1.trans (hH.trans hmin_le)

/-- Theorem 1.1(a) (Exponential Form):
$\Pr(V_p \in \mathcal{I}(\mathcal{F})) \le \exp\bigl(-\frac{2 p}{3 q} \tau_q(\mathcal{F})\bigr)$. -/
theorem cover_probability_ineq_a_exp
    (V₀ : Finset α) (ℱ : Finset (Finset α)) (hℱ : IsHypergraphOn V₀ ℱ)
    (q p : ℝ) (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hgap :
      unifiedThresholdMult (minFamily ℱ) * q ≤ p ∨
      900 * Real.log (Real.exp 1 * (effRank (minFamily ℱ) : ℝ) *
        ((max 1 (maxDeg (minFamily ℱ)) : ℕ) : ℝ)) * q ≤
        min p (1 / (2 * ((max 1 (maxDeg (minFamily ℱ)) : ℕ) : ℝ)))) :
    indepProb V₀ ℱ p ≤ Real.exp (-(2 * p / (3 * q)) * minCoverWeight V₀ ℱ q) := by
  have hlog := cover_probability_ineq_a V₀ ℱ hℱ q p hq hp0 hp1 hgap
  have hp_le : p ≤ - Real.log (1 - p) := by
    have h1 : 1 - p ≤ Real.exp (-p) := by linarith [Real.add_one_le_exp (-p)]
    have h2 := Real.log_le_log (sub_pos.2 hp1) h1
    rw [Real.log_exp] at h2
    linarith
  have hmcw_nn : 0 ≤ minCoverWeight V₀ ℱ q := minCoverWeight_nonneg hq.le
  have hstep : (2 * p / (3 * q)) * minCoverWeight V₀ ℱ q ≤ negLogIndep V₀ ℱ p := by
    have hfac : 2 * p / (3 * q) ≤ 2 * (- Real.log (1 - p)) / (3 * q) :=
      div_le_div_of_nonneg_right (by linarith) (by positivity)
    exact (mul_le_mul_of_nonneg_right hfac hmcw_nn).trans hlog
  unfold negLogIndep at hstep
  have hind_pos : 0 < indepProb V₀ ℱ p := indepProb_pos hℱ hp0 hp1
  have hle : Real.log (indepProb V₀ ℱ p) ≤ -(2 * p / (3 * q)) * minCoverWeight V₀ ℱ q := by
    linarith
  calc indepProb V₀ ℱ p
      = Real.exp (Real.log (indepProb V₀ ℱ p)) := (Real.exp_log hind_pos).symm
    _ ≤ Real.exp (-(2 * p / (3 * q)) * minCoverWeight V₀ ℱ q) := Real.exp_le_exp.2 hle

/-- Global specialization of Theorem 1.1(a) for an $r$-bounded hypergraph when
$p \ge \min(5 r,\; 6{,}500 (\ln N) \ln(e r)) q$ (used directly in Section 5.1). -/
theorem cover_probability_ineq_global_exp
    (V₀ : Finset α) (ℱ : Finset (Finset α)) (hℱ : IsHypergraphOn V₀ ℱ)
    (r : ℕ) (hr : 1 ≤ r) (hbound : ∀ E ∈ ℱ, E.card ≤ r)
    (q p : ℝ) (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hgap : min (5 * (r : ℝ))
      (6500 * Real.log ((max 2 (activeVerts ℱ).card : ℕ) : ℝ) *
        Real.log (Real.exp 1 * (r : ℝ))) * q ≤ p) :
    indepProb V₀ ℱ p ≤ Real.exp (-(2 * p / (3 * q)) * minCoverWeight V₀ ℱ q) := by
  refine cover_probability_ineq_a_exp V₀ ℱ hℱ q p hq hp0 hp1 (Or.inl ?_)
  have hr_le : (effRank (minFamily ℱ) : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast effRank_le_of_forall hr fun E hE => hbound E (minFamily_subset ℱ hE)
  have hN_le : (maxCompVerts (minFamily ℱ) : ℝ) ≤ ((max 2 (activeVerts ℱ).card : ℕ) : ℝ) := by
    exact_mod_cast maxCompVerts_minFamily_le ℱ
  have hmult : unifiedThresholdMult (minFamily ℱ) ≤
      min (5 * (r : ℝ))
        (6500 * Real.log ((max 2 (activeVerts ℱ).card : ℕ) : ℝ) *
          Real.log (Real.exp 1 * (r : ℝ))) := by
    unfold unifiedThresholdMult
    refine le_min ?_ ?_
    · exact (min_le_left _ _).trans (by linarith)
    · refine (min_le_right _ _).trans ((min_le_left _ _).trans ?_)
      have hlogN : Real.log (maxCompVerts (minFamily ℱ) : ℝ) ≤
          Real.log ((max 2 (activeVerts ℱ).card : ℕ) : ℝ) := by
        have h2 : (2 : ℝ) ≤ (maxCompVerts (minFamily ℱ) : ℝ) := by
          exact_mod_cast maxCompVerts_ge_two (minFamily ℱ)
        exact Real.log_le_log (by linarith) hN_le
      have hlogN_nn : 0 ≤ Real.log (maxCompVerts (minFamily ℱ) : ℝ) := by
        have h2 : (2 : ℝ) ≤ (maxCompVerts (minFamily ℱ) : ℝ) := by
          exact_mod_cast maxCompVerts_ge_two (minFamily ℱ)
        exact Real.log_nonneg (by linarith)
      have hlogr : Real.log (Real.exp 1 * (effRank (minFamily ℱ) : ℝ)) ≤
          Real.log (Real.exp 1 * (r : ℝ)) := by
        have hr1 : (1 : ℝ) ≤ (effRank (minFamily ℱ) : ℝ) := by
          exact_mod_cast effRank_ge_one (minFamily ℱ)
        exact Real.log_le_log (by positivity) (by nlinarith [Real.exp_pos 1])
      have hlogr_nn : 0 ≤ Real.log (Real.exp 1 * (effRank (minFamily ℱ) : ℝ)) := by
        have hr1 : (1 : ℝ) ≤ (effRank (minFamily ℱ) : ℝ) := by
          exact_mod_cast effRank_ge_one (minFamily ℱ)
        have : 1 ≤ Real.exp 1 * (effRank (minFamily ℱ) : ℝ) := by
          nlinarith [Real.add_one_le_exp (1 : ℝ)]
        exact Real.log_nonneg this
      have hmul := mul_le_mul hlogN hlogr hlogr_nn (le_trans hlogN_nn hlogN)
      nlinarith
  exact (mul_le_mul_of_nonneg_right hmult hq.le).trans hgap

/-! ## Theorem 1.1(b): Exact Asymptotic Prefactor $c_* = 1$ with Polynomial $C(\varepsilon)$ -/

private lemma Ksr_eps_ge_30 {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    (30 : ℝ) ≤ (Nat.ceil (10 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) := by
  have hinv : (3 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]; linarith only [hε1]
  have hlog : (2 : ℝ) ≤ Real.log (Real.exp 1 / ε) := log_exp_div_ge_two hε0 hε1
  have h1 : (60 : ℝ) ≤ 10 * ε⁻¹ * Real.log (Real.exp 1 / ε) := by nlinarith only [hinv, hlog]
  exact le_trans (by norm_num : (30 : ℝ) ≤ 60) (h1.trans (Nat.le_ceil _))

private lemma Ksr_eps_le_sqrt {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    (Nat.ceil (10 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) ≤ 21 * ε⁻¹ * Real.sqrt ε⁻¹ := by
  have hinv : (3 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]; linarith only [hε1]
  have hsq : (1 : ℝ) ≤ Real.sqrt ε⁻¹ := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hinv])
  have hlog_le : Real.log (Real.exp 1 / ε) ≤ 2 * Real.sqrt ε⁻¹ := log_exp_div_le_two_sqrt hε0
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / ε) := by
    linarith only [log_exp_div_ge_two hε0 hε1]
  have hlt : (Nat.ceil (10 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) <
      10 * ε⁻¹ * Real.log (Real.exp 1 / ε) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hlt, hlog_le, hinv, hsq]

private lemma Ksr_eps_le_sq {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) :
    (Nat.ceil (10 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) ≤ 11 * ε⁻¹ ^ 2 := by
  have hinv : (3 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]; linarith only [hε1]
  have hlog_le : Real.log (Real.exp 1 / ε) ≤ ε⁻¹ := by
    have hinv_pos : 0 < ε⁻¹ := inv_pos.2 hε0
    have hdiv : Real.log (Real.exp 1 / ε) = 1 + Real.log ε⁻¹ := by
      rw [div_eq_mul_inv, Real.log_mul (Real.exp_pos 1).ne' hinv_pos.ne', Real.log_exp]
    linarith only [hdiv, Real.log_le_sub_one_of_pos hinv_pos]
  have hlog_nn : 0 ≤ Real.log (Real.exp 1 / ε) := by
    linarith only [log_exp_div_ge_two hε0 hε1]
  have hlt : (Nat.ceil (10 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) <
      10 * ε⁻¹ * Real.log (Real.exp 1 / ε) + 1 :=
    Nat.ceil_lt_add_one (by positivity)
  nlinarith only [hlt, hlog_le, hinv]

private lemma comp_harris_b
    {V : Finset α} {𝒞 : Finset (Finset α)} (h𝒞 : IsAntichainOn V 𝒞)
    {ε q p : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hgap : 200 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
        Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) * q ≤
      min p (1 / (2 * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)))) :
    ((1 - ε) * (- Real.log (1 - p)) / q) * minCoverWeight V 𝒞 q ≤ negLogIndep V 𝒞 p := by
  set r_c : ℕ := effRank 𝒞
  set Δ_c : ℕ := max 1 (maxDeg 𝒞)
  have hr1 : 1 ≤ r_c := effRank_ge_one 𝒞
  have hΔ1 : 1 ≤ Δ_c := le_max_left 1 _
  set p₀ : ℝ := min p (1 / (2 * (Δ_c : ℝ)))
  have hΔ_pos : (0 : ℝ) < (Δ_c : ℝ) := by positivity
  have hp₀0 : 0 < p₀ := lt_min hp0 (by positivity)
  rcases exists_harris_uMVT_density h𝒞.1 hp0 hp1 hp₀0 (min_le_left _ _)
      (by linarith only [hε0] : 0 < ε / 3) (by linarith only [hε1] : ε / 3 < 1) with
    ⟨ρ₀, hρ0, hρ_lt_p₀, hp₀_lt_ρ₀, hB_le⟩
  have hρ_lt_half : ρ₀ < 1 / (2 * (Δ_c : ℝ)) := lt_of_lt_of_le hρ_lt_p₀ (min_le_right _ _)
  set K_sr : ℝ := (Nat.ceil (10 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ)
  have hK30 : (30 : ℝ) ≤ K_sr := Ksr_eps_ge_30 hε0 hε1
  have hinv : (3 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]; linarith only [hε1]
  have hlog_eε : (2 : ℝ) ≤ Real.log (Real.exp 1 / ε) := log_exp_div_ge_two hε0 hε1
  have hmax_le : max 180 (max (6 * K_sr) (4 / (ε / 6))) ≤
      (200 / 3 : ℝ) * ε⁻¹ * Real.log (Real.exp 1 / ε) := by
    have hprod : (6 : ℝ) ≤ ε⁻¹ * Real.log (Real.exp 1 / ε) := by nlinarith only [hinv, hlog_eε]
    refine max_le (by nlinarith only [hprod]) (max_le ?_ ?_)
    · have hceil : K_sr < 10 * ε⁻¹ * Real.log (Real.exp 1 / ε) + 1 :=
        Nat.ceil_lt_add_one (by positivity)
      linarith only [hceil, hprod]
    · have h4 : 4 / (ε / 6) = 24 * ε⁻¹ := by field_simp [hε0.ne']; norm_num
      rw [h4]
      nlinarith only [hinv, hlog_eε]
  have hlog_erΔ_nn : 0 ≤ Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) := by
    have hr' : (1 : ℝ) ≤ (r_c : ℝ) := by exact_mod_cast hr1
    have hΔ' : (1 : ℝ) ≤ (Δ_c : ℝ) := by exact_mod_cast hΔ1
    have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
    have h1 : 1 ≤ Real.exp 1 * (r_c : ℝ) := by nlinarith only [he1, hr']
    exact Real.log_nonneg (by nlinarith only [h1, hΔ'])
  have hL : max 180 (max (6 * K_sr) (4 / (ε / 6))) *
      Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) ≤ ρ₀ / q := by
    rw [le_div_iff₀ hq]
    have hstep1 : max 180 (max (6 * K_sr) (4 / (ε / 6))) *
          Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) * q ≤
        (200 / 3 : ℝ) * ε⁻¹ * Real.log (Real.exp 1 / ε) *
          Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) * q := by
      have : 0 ≤ Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) * q :=
        mul_nonneg hlog_erΔ_nn hq.le
      nlinarith only [hmax_le, this]
    have hstep2 : (200 / 3 : ℝ) * ε⁻¹ * Real.log (Real.exp 1 / ε) *
          Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) * q =
        (ε / 3) * (200 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
          Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) * q) := by
      field_simp [hε0.ne']
    have hstep3 : (ε / 3) * (200 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
          Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) * q) ≤ (ε / 3) * p₀ :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    linarith only [hstep1, hstep2, hstep3, hp₀_lt_ρ₀]
  have hht := harris_thinning_bound h𝒞 hr1 (fun E hE => card_le_effRank hE)
    hΔ1 (le_max_right 1 _) hρ0 hρ_lt_half hq (by linarith only [hε0] : 0 < ε / 6)
    (by linarith only [hε1] : ε / 6 ≤ 1 / 10) hK30 hL
  have hsm : smallEdgeMult K_sr < (1 - ε / 4)⁻¹ :=
    smallEdgeMult_eps_lt hε0 hε1 (by
      have : 10 / ε * Real.log (Real.exp 1 / ε) = 10 * ε⁻¹ * Real.log (Real.exp 1 / ε) := by ring
      rw [this]; exact Nat.le_ceil _)
  have hlog_p : 0 < - Real.log (1 - p) := by
    linarith only [Real.log_neg (sub_pos.2 hp1) (by linarith only [hp0] : 1 - p < 1)]
  have hB_nn : 0 ≤ expectedBlocked V 𝒞 ρ₀ :=
    expectedBlocked_nonneg h𝒞.1 hρ0 (lt_trans hρ_lt_p₀ (lt_of_le_of_lt (min_le_left _ _) hp1))
  have hM_nn : 0 ≤ negLogIndep V 𝒞 p / (- Real.log (1 - p)) :=
    div_nonneg (negLogIndep_nonneg h𝒞.1 hp0 hp1) hlog_p.le
  have h1m4 : 0 < 1 - ε / 4 := by linarith only [hε1]
  have h1m3 : 0 < 1 - ε / 3 := by linarith only [hε1]
  have hmcw : minCoverWeight V 𝒞 q ≤
      (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
    set Mnorm : ℝ := negLogIndep V 𝒞 p / (- Real.log (1 - p))
    have h1 : smallEdgeMult K_sr * (1 + ε / 6) * q * expectedBlocked V 𝒞 ρ₀ ≤
        (1 - ε / 4)⁻¹ * (1 + ε / 6) * q * ((1 - ε / 3)⁻¹ * Mnorm) := by
      have ha : smallEdgeMult K_sr * (1 + ε / 6) * q ≤ (1 - ε / 4)⁻¹ * (1 + ε / 6) * q := by
        have : 0 ≤ (1 + ε / 6) * q := by positivity
        nlinarith only [hsm, this]
      have hb : expectedBlocked V 𝒞 ρ₀ ≤ (1 - ε / 3)⁻¹ * Mnorm := by
        simpa only [one_div] using hB_le
      exact mul_le_mul ha hb hB_nn (by positivity)
    have h2 : (1 - ε / 4)⁻¹ * (1 + ε / 6) * q * ((1 - ε / 3)⁻¹ * Mnorm) =
        ((1 - ε / 4)⁻¹ * (1 + ε / 6) * (1 - ε / 3)⁻¹) * (q * Mnorm) := by ring
    have h3 : ((1 - ε / 4)⁻¹ * (1 + ε / 6) * (1 - ε / 3)⁻¹) * (q * Mnorm) ≤
        (1 - ε)⁻¹ * (q * Mnorm) :=
      mul_le_mul_of_nonneg_right (eps_factor_le hε0 hε1) (mul_nonneg hq.le hM_nn)
    linarith only [hht, h1, h2, h3]
  exact of_mcw_le_inv_mul hq hp0 hp1 (by linarith only [hε1]) hmcw

private lemma comp_parkPham_b
    {V : Finset α} {𝒞 : Finset (Finset α)} (h𝒞 : IsHypergraphOn V 𝒞)
    {r_c : ℕ} (hr1 : 1 ≤ r_c) (hbound : ∀ E ∈ 𝒞, E.card ≤ r_c)
    {ε q p ρ₀ : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 2 / 3) (hρp : ρ₀ < p)
    (hL_log : 1200 * ε⁻¹ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ ρ₀ / q)
    (hL_num : 7800 * ε⁻¹ ^ 2 ≤ ρ₀ / q)
    (hM : negLogIndep V 𝒞 ρ₀ ≤ ε / 4) :
    ((1 - ε) * (- Real.log (1 - p)) / q) * minCoverWeight V 𝒞 q ≤ negLogIndep V 𝒞 p := by
  have hL' : (150 / (ε / 8)) * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ ρ₀ / q := by
    have : 150 / (ε / 8) = 1200 * ε⁻¹ := by field_simp [hε0.ne']; norm_num
    rwa [this]
  have hpp := parkPham_sprinkle_bound_part2 h𝒞 hr1 hbound hq hρ0 hρ1.le
    (by linarith only [hε0] : 0 < ε / 8) (by linarith only [hε1] : ε / 8 < 1)
    hL' (by linarith only [hε0] : 0 < ε / 4) hM
  have hlog_ρ : 0 < - Real.log (1 - ρ₀) := by
    linarith only [Real.log_neg (by linarith only [hρ1] : 0 < 1 - ρ₀)
      (by linarith only [hρ0] : 1 - ρ₀ < 1)]
  have hmono : negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀)) ≤
      negLogIndep V 𝒞 p / (- Real.log (1 - p)) :=
    monotoneOn_negLogIndep_div_neg_log h𝒞 ⟨hρ0, by linarith only [hρ1]⟩ ⟨hp0, hp1⟩ hρp.le
  have h1m8 : 0 < 1 - ε / 8 := by linarith only [hε1]
  have h1m4 : 0 < 1 - ε / 4 := by linarith only [hε1]
  have h1mε : 0 < 1 - ε := by linarith only [hε1]
  have hcoeff : (((1 + (ε / 8) * Real.log 3) / (1 - ε / 8)) *
      ((Real.exp (ε / 4) - 1) / (ε / 4)) +
      110 * Real.exp (ε / 4) / ((ε / 8) * (ρ₀ / q))) ≤ (1 - ε)⁻¹ := by
    have hexp_div : (Real.exp (ε / 4) - 1) / (ε / 4) ≤ (1 - ε / 4)⁻¹ :=
      exp_sub_one_div_le (by linarith only [hε0]) (by linarith only [hε1])
    have hexp_le : Real.exp (ε / 4) ≤ 12 / 11 := by
      have h1 : 1 - ε / 4 ≤ Real.exp (-(ε / 4)) := by linarith only [Real.add_one_le_exp (-(ε / 4))]
      have h2 : (11 / 12 : ℝ) ≤ Real.exp (-(ε / 4)) := by linarith only [h1, hε1]
      rw [Real.exp_neg] at h2
      have h3 := (le_inv_comm₀ (by norm_num : (0 : ℝ) < 11 / 12) (Real.exp_pos (ε / 4))).1 h2
      linarith only [h3]
    have hterm1 : ((1 + (ε / 8) * Real.log 3) / (1 - ε / 8)) *
        ((Real.exp (ε / 4) - 1) / (ε / 4)) ≤
        (1 + (3 / 20 : ℝ) * ε) / ((1 - ε / 8) * (1 - ε / 4)) := by
      have hlog3 : Real.log 3 < 6 / 5 := by linarith only [log_three_lt_11_10]
      have ha : (1 + (ε / 8) * Real.log 3) / (1 - ε / 8) ≤
          (1 + (3 / 20 : ℝ) * ε) / (1 - ε / 8) :=
        div_le_div_of_nonneg_right (by nlinarith only [hε0, hlog3]) h1m8.le
      have ha0 : 0 ≤ (1 + (ε / 8) * Real.log 3) / (1 - ε / 8) := by
        have : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
        positivity
      have hb0 : 0 ≤ (Real.exp (ε / 4) - 1) / (ε / 4) := by
        have : 1 ≤ Real.exp (ε / 4) := Real.one_le_exp (by linarith only [hε0])
        exact div_nonneg (by linarith only [this]) (by linarith only [hε0])
      have hmul := mul_le_mul ha hexp_div hb0 (by positivity)
      have heq : (1 + (3 / 20 : ℝ) * ε) / (1 - ε / 8) * (1 - ε / 4)⁻¹ =
          (1 + (3 / 20 : ℝ) * ε) / ((1 - ε / 8) * (1 - ε / 4)) := by
        field_simp [h1m8.ne', h1m4.ne']
      linarith only [hmul, heq]
    have hterm2 : 110 * Real.exp (ε / 4) / ((ε / 8) * (ρ₀ / q)) ≤ (1 / 8 : ℝ) * ε := by
      have hden_pos : 0 < (ε / 8) * (ρ₀ / q) := by positivity
      rw [div_le_iff₀ hden_pos]
      have hnum : 110 * Real.exp (ε / 4) ≤ 120 := by linarith only [hexp_le]
      have hden : (ε / 8) * (7800 * ε⁻¹ ^ 2) ≤ (ε / 8) * (ρ₀ / q) :=
        mul_le_mul_of_nonneg_left hL_num (by positivity)
      have hsimp : (1 / 8 : ℝ) * ε * ((ε / 8) * (7800 * ε⁻¹ ^ 2)) = 7800 / 64 := by
        field_simp [hε0.ne']; norm_num
      have h120 : (120 : ℝ) ≤ (1 / 8 : ℝ) * ε * ((ε / 8) * (7800 * ε⁻¹ ^ 2)) := by
        rw [hsimp]; norm_num
      have hmul : (1 / 8 : ℝ) * ε * ((ε / 8) * (7800 * ε⁻¹ ^ 2)) ≤
          (1 / 8 : ℝ) * ε * ((ε / 8) * (ρ₀ / q)) :=
        mul_le_mul_of_nonneg_left hden (by positivity)
      linarith only [hnum, h120, hmul]
    have hcomb : (1 + (3 / 20 : ℝ) * ε) / ((1 - ε / 8) * (1 - ε / 4)) + (1 / 8 : ℝ) * ε ≤
        (1 - ε)⁻¹ := by
      have hd : 0 < (1 - ε / 8) * (1 - ε / 4) := mul_pos h1m8 h1m4
      have hrew : (1 + (3 / 20 : ℝ) * ε) / ((1 - ε / 8) * (1 - ε / 4)) + (1 / 8 : ℝ) * ε =
          ((1 + (3 / 20 : ℝ) * ε) + (1 / 8 : ℝ) * ε * ((1 - ε / 8) * (1 - ε / 4))) /
            ((1 - ε / 8) * (1 - ε / 4)) := by
        symm; rw [add_div, mul_div_cancel_right₀ _ hd.ne']
      rw [hrew, div_le_iff₀ hd, mul_comm ((1 - ε)⁻¹), ← div_eq_mul_inv, le_div_iff₀ h1mε]
      have hprod_le : (1 - ε / 8) * (1 - ε / 4) ≤ 1 := by nlinarith only [hε0, hε1]
      have hprod_ge : 1 - (3 / 8 : ℝ) * ε ≤ (1 - ε / 8) * (1 - ε / 4) := by nlinarith only [hε0, hε1]
      nlinarith only [hε0, hε1, hprod_le, hprod_ge]
    linarith only [hterm1, hterm2, hcomb]
  have hM_nn : 0 ≤ negLogIndep V 𝒞 ρ₀ := negLogIndep_nonneg h𝒞 hρ0 (by linarith only [hρ1])
  have hmcw : minCoverWeight V 𝒞 q ≤
      (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
    calc minCoverWeight V 𝒞 q
        ≤ (((1 + (ε / 8) * Real.log 3) / (1 - ε / 8)) *
            ((Real.exp (ε / 4) - 1) / (ε / 4)) +
            110 * Real.exp (ε / 4) / ((ε / 8) * (ρ₀ / q))) *
            (q / (- Real.log (1 - ρ₀))) * negLogIndep V 𝒞 ρ₀ := hpp
      _ ≤ (1 - ε)⁻¹ * (q / (- Real.log (1 - ρ₀))) * negLogIndep V 𝒞 ρ₀ := by
            have h1 : 0 ≤ (q / (- Real.log (1 - ρ₀))) * negLogIndep V 𝒞 ρ₀ := by positivity
            have : (1 - ε)⁻¹ * (q / (- Real.log (1 - ρ₀))) * negLogIndep V 𝒞 ρ₀ =
                (1 - ε)⁻¹ * ((q / (- Real.log (1 - ρ₀))) * negLogIndep V 𝒞 ρ₀) := by ring
            rw [this, mul_assoc]
            exact mul_le_mul_of_nonneg_right hcoeff h1
      _ = (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀))) := by ring
      _ ≤ (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
  exact of_mcw_le_inv_mul hq hp0 hp1 h1mε hmcw

private lemma comp_global_b
    {V : Finset α} {𝒞 : Finset (Finset α)} (h𝒞 : IsAntichainOn V 𝒞)
    (hV2 : 2 ≤ V.card) (hrN : effRank 𝒞 ≤ V.card)
    {ε q p : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hnotlin : p < (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) * (effRank 𝒞 : ℝ) * q)
    (hgap : 3000 * ε⁻¹ ^ 4 * Real.log (V.card : ℝ) *
        Real.log (Real.exp 1 * (effRank 𝒞 : ℝ)) * q ≤ p) :
    ((1 - ε) * (- Real.log (1 - p)) / q) * minCoverWeight V 𝒞 q ≤ negLogIndep V 𝒞 p := by
  set r_c : ℕ := effRank 𝒞
  have hr1 : 1 ≤ r_c := effRank_ge_one 𝒞
  have hbound : ∀ E ∈ 𝒞, E.card ≤ r_c := fun E hE => card_le_effRank hE
  have hinv : (3 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]; linarith only [hε1]
  have hceil2_le : (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) ≤ 3 * ε⁻¹ ^ 2 := by
    have hlog_le : Real.log (Real.exp 1 / ε) ≤ ε⁻¹ := by
      have hinv_pos : 0 < ε⁻¹ := inv_pos.2 hε0
      have hdiv : Real.log (Real.exp 1 / ε) = 1 + Real.log ε⁻¹ := by
        rw [div_eq_mul_inv, Real.log_mul (Real.exp_pos 1).ne' hinv_pos.ne', Real.log_exp]
      linarith only [hdiv, Real.log_le_sub_one_of_pos hinv_pos]
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / ε) := by
      linarith only [log_exp_div_ge_two hε0 hε1]
    have hlt : (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) <
        2 * ε⁻¹ * Real.log (Real.exp 1 / ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [hlt, hlog_le, hinv]
  have hlog_mono : Real.log ((max 2 r_c : ℕ) : ℝ) ≤ Real.log (V.card : ℝ) :=
    Real.log_le_log (by positivity) (by exact_mod_cast max_le hV2 hrN)
  have hlog_er_pos : 0 < Real.log (Real.exp 1 * (r_c : ℝ)) := by
    have : (1 : ℝ) < Real.exp 1 * (r_c : ℝ) := by
      have : (1 : ℝ) ≤ (r_c : ℝ) := by exact_mod_cast hr1
      nlinarith only [this, Real.add_one_le_exp (1 : ℝ)]
    exact Real.log_pos this
  have hr_ge : 211386 ≤ r_c := by
    apply global_rank_lb hr1
    have h1 : 3000 * ε⁻¹ ^ 4 * Real.log ((max 2 r_c : ℕ) : ℝ) *
          Real.log (Real.exp 1 * (r_c : ℝ)) * q <
        3 * ε⁻¹ ^ 2 * (r_c : ℝ) * q := by
      have ha : 3000 * ε⁻¹ ^ 4 * Real.log ((max 2 r_c : ℕ) : ℝ) *
            Real.log (Real.exp 1 * (r_c : ℝ)) * q ≤ p := by
        have hpos : 0 ≤ 3000 * ε⁻¹ ^ 4 * Real.log (Real.exp 1 * (r_c : ℝ)) * q := by positivity
        have : 3000 * ε⁻¹ ^ 4 * Real.log ((max 2 r_c : ℕ) : ℝ) *
              Real.log (Real.exp 1 * (r_c : ℝ)) * q ≤
            3000 * ε⁻¹ ^ 4 * Real.log (V.card : ℝ) *
              Real.log (Real.exp 1 * (r_c : ℝ)) * q := by
          nlinarith only [hlog_mono, hpos]
        exact this.trans hgap
      have hb : (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) * (r_c : ℝ) * q ≤
          3 * ε⁻¹ ^ 2 * (r_c : ℝ) * q := by
        have hpos : 0 ≤ (r_c : ℝ) * q := by positivity
        nlinarith only [hceil2_le, hpos]
      exact lt_of_le_of_lt ha (lt_of_lt_of_le hnotlin hb)
    have h2 : 1000 * ε⁻¹ ^ 2 * Real.log ((max 2 r_c : ℕ) : ℝ) *
        Real.log (Real.exp 1 * (r_c : ℝ)) < (r_c : ℝ) := by
      have hdiv : 0 < 3 * ε⁻¹ ^ 2 * q := by positivity
      have : 3 * ε⁻¹ ^ 2 * q * (1000 * ε⁻¹ ^ 2 * Real.log ((max 2 r_c : ℕ) : ℝ) *
          Real.log (Real.exp 1 * (r_c : ℝ))) < 3 * ε⁻¹ ^ 2 * q * (r_c : ℝ) := by linarith only [h1]
      exact lt_of_mul_lt_mul_left this hdiv.le
    have hlog2_nn : 0 ≤ Real.log ((max 2 r_c : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast le_trans (by decide : 1 ≤ 2) (le_max_left 2 r_c))
    have h9 : (9 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith only [hinv]
    have hprod_nn : 0 ≤ Real.log ((max 2 r_c : ℕ) : ℝ) * Real.log (Real.exp 1 * (r_c : ℝ)) :=
      mul_nonneg hlog2_nn hlog_er_pos.le
    nlinarith only [h2, h9, hprod_nn]
  rcases exists_sqrt_uMVT_density h𝒞.1 hp0 hp1 (by linarith only [hε0] : 0 < ε / 3)
      (by linarith only [hε1] : ε / 3 ≤ 1 / 3) with
    ⟨ρ₀, hρ0, hρ1, hρp, hρ_lb, hBD_le⟩
  set L : ℝ := ρ₀ / q
  set Λ : ℝ := Real.log (V.card : ℝ)
  set C_scale : ℝ := (1 / (3 * ε)) ^ 2
  have hC_ge : (1 : ℝ) ≤ C_scale := by
    dsimp [C_scale]
    have h1 : (1 : ℝ) ≤ 1 / (3 * ε) := by
      rw [one_le_div (by positivity)]; linarith only [hε1]
    nlinarith only [h1]
  have hL_raw : (3000 / 9 : ℝ) * ε⁻¹ ^ 2 * Λ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ L := by
    dsimp [L, Λ]
    rw [le_div_iff₀ hq]
    have hmul : (ε / 3) ^ 2 * (3000 * ε⁻¹ ^ 4 * Real.log (V.card : ℝ) *
        Real.log (Real.exp 1 * (r_c : ℝ)) * q) ≤ (ε / 3) ^ 2 * p :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    have hsimp : (ε / 3) ^ 2 * (3000 * ε⁻¹ ^ 4 * Real.log (V.card : ℝ) *
        Real.log (Real.exp 1 * (r_c : ℝ)) * q) =
        (3000 / 9 : ℝ) * ε⁻¹ ^ 2 * Real.log (V.card : ℝ) *
          Real.log (Real.exp 1 * (r_c : ℝ)) * q := by
      field_simp [hε0.ne']; ring
    linarith only [hmul, hsimp, hρ_lb]
  have hC_eq : C_scale = ε⁻¹ ^ 2 / 9 := by
    dsimp [C_scale]; field_simp [hε0.ne']; ring
  have hΛ_gt : (12 : ℝ) < Λ := by
    have hle : (211385 : ℝ) ≤ (V.card : ℝ) := by exact_mod_cast (show 211385 ≤ V.card by omega)
    linarith only [log_211385_gt, Real.log_le_log (by norm_num) hle]
  have hlog_er_gt : (13 : ℝ) < Real.log (Real.exp 1 * (r_c : ℝ)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have hle : (211385 : ℝ) ≤ (r_c : ℝ) := by exact_mod_cast (show 211385 ≤ r_c by omega)
    linarith only [log_211385_gt, Real.log_le_log (by norm_num) hle]
  set K_sr : ℝ := (Nat.ceil (10 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ)
  have hK30 : (30 : ℝ) ≤ K_sr := Ksr_eps_ge_30 hε0 hε1
  have hK_le_sqrt : K_sr ≤ 21 * ε⁻¹ * Real.sqrt ε⁻¹ := Ksr_eps_le_sqrt hε0 hε1
  have hsm : smallEdgeMult K_sr < (1 - ε / 4)⁻¹ :=
    smallEdgeMult_eps_lt hε0 hε1 (by
      have : 10 / ε * Real.log (Real.exp 1 / ε) = 10 * ε⁻¹ * Real.log (Real.exp 1 / ε) := by ring
      rw [this]; exact Nat.le_ceil _)
  set K_floor : ℝ := ((2 / 3 : ℝ) / K_sr) * L
  have hKfloor_sqrt : 10 * Real.sqrt ε⁻¹ * Λ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ K_floor := by
    have hrat : 10 * Real.sqrt ε⁻¹ ≤ ((2 / 3 : ℝ) / K_sr) * ((3000 / 9 : ℝ) * ε⁻¹ ^ 2) := by
      have hK_pos : 0 < K_sr := by linarith only [hK30]
      rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]
      have hsq : Real.sqrt ε⁻¹ * Real.sqrt ε⁻¹ = ε⁻¹ := Real.mul_self_sqrt (inv_nonneg.2 hε0.le)
      have h1 : 10 * Real.sqrt ε⁻¹ * K_sr ≤ 10 * Real.sqrt ε⁻¹ * (21 * ε⁻¹ * Real.sqrt ε⁻¹) :=
        mul_le_mul_of_nonneg_left hK_le_sqrt (by positivity)
      have h2 : 10 * Real.sqrt ε⁻¹ * (21 * ε⁻¹ * Real.sqrt ε⁻¹) = 210 * ε⁻¹ ^ 2 := by
        calc 10 * Real.sqrt ε⁻¹ * (21 * ε⁻¹ * Real.sqrt ε⁻¹)
            = 210 * ε⁻¹ * (Real.sqrt ε⁻¹ * Real.sqrt ε⁻¹) := by ring
          _ = 210 * ε⁻¹ * ε⁻¹ := by rw [hsq]
          _ = 210 * ε⁻¹ ^ 2 := by ring
      have h3 : (2 / 3 : ℝ) * ((3000 / 9 : ℝ) * ε⁻¹ ^ 2) = (2000 / 9 : ℝ) * ε⁻¹ ^ 2 := by ring
      have hsq_nn : 0 ≤ ε⁻¹ ^ 2 := sq_nonneg _
      nlinarith only [h1, h2, h3, hsq_nn]
    have hprod_nn : 0 ≤ Λ * Real.log (Real.exp 1 * (r_c : ℝ)) := by nlinarith only [hΛ_gt, hlog_er_gt]
    have h1 : 10 * Real.sqrt ε⁻¹ * Λ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤
        ((2 / 3 : ℝ) / K_sr) * ((3000 / 9 : ℝ) * ε⁻¹ ^ 2 * Λ * Real.log (Real.exp 1 * (r_c : ℝ))) := by
      have := mul_le_mul_of_nonneg_right hrat hprod_nn
      linarith only [this]
    have h2 : ((2 / 3 : ℝ) / K_sr) * ((3000 / 9 : ℝ) * ε⁻¹ ^ 2 * Λ *
          Real.log (Real.exp 1 * (r_c : ℝ))) ≤ K_floor :=
      mul_le_mul_of_nonneg_left hL_raw (by positivity)
    exact h1.trans h2
  have h1mε : 0 < 1 - ε := by linarith only [hε1]
  have hlog_p : 0 < - Real.log (1 - p) := by
    linarith only [Real.log_neg (sub_pos.2 hp1) (by linarith only [hp0] : 1 - p < 1)]
  by_cases hr_small : (r_c : ℝ) ≤ K_floor
  · have hgap_sr : K_sr * (r_c : ℝ) * q ≤ ρ₀ := by
      have hK_pos : 0 < K_sr := by linarith only [hK30]
      have hEq : K_sr * K_floor * q = (2 / 3 : ℝ) * ρ₀ := by
        dsimp [K_floor, L]; field_simp [hq.ne', hK_pos.ne']
      have hle : K_sr * (r_c : ℝ) * q ≤ K_sr * K_floor * q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_small hK_pos.le) hq.le
      linarith only [hle, hEq, hρ0]
    have hsm_b := smallEdge_mult_bound h𝒞.1 hr1 hbound hq (by linarith only [hK30])
      hρ0 (by linarith only [hρ1]) hgap_sr
    have hmono := monotoneOn_negLogIndep_div_neg_log h𝒞.1 ⟨hρ0, by linarith only [hρ1]⟩ ⟨hp0, hp1⟩ hρp.le
    have hinv_le : (1 - ε / 4)⁻¹ ≤ (1 - ε)⁻¹ :=
      inv_anti₀ h1mε (by linarith only [hε0])
    have hM_nn : 0 ≤ negLogIndep V 𝒞 p / (- Real.log (1 - p)) :=
      div_nonneg (negLogIndep_nonneg h𝒞.1 hp0 hp1) hlog_p.le
    have hmcw : minCoverWeight V 𝒞 q ≤
        (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
      have hsm_pos : 0 < smallEdgeMult K_sr :=
        lt_trans zero_lt_one (smallEdgeMult_gt_one (by linarith only [hK30]))
      calc minCoverWeight V 𝒞 q
          ≤ smallEdgeMult K_sr * q * (negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀))) := hsm_b
        _ ≤ smallEdgeMult K_sr * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
            have : 0 ≤ q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by positivity
            nlinarith only [hsm, hinv_le, this]
    exact of_mcw_le_inv_mul hq hp0 hp1 h1mε hmcw
  · push Not at hr_small
    by_cases hM : negLogIndep V 𝒞 ρ₀ ≤ ε / 4
    · have hL_log : 1200 * ε⁻¹ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ L := by
        have h1 : (1200 : ℝ) * ε⁻¹ ≤ (3000 / 9 : ℝ) * ε⁻¹ ^ 2 * Λ := by
          have : (36 : ℝ) ≤ ε⁻¹ * Λ := by nlinarith only [hinv, hΛ_gt]
          nlinarith only [this, hinv]
        have := mul_le_mul_of_nonneg_right h1 hlog_er_pos.le
        linarith only [this, hL_raw]
      have hL_num : 7800 * ε⁻¹ ^ 2 ≤ L := by
        have h1 : (156 : ℝ) ≤ Λ * Real.log (Real.exp 1 * (r_c : ℝ)) := by nlinarith only [hΛ_gt, hlog_er_gt]
        have hsq_nn : 0 ≤ ε⁻¹ ^ 2 := sq_nonneg _
        nlinarith only [h1, hsq_nn, hL_raw]
      exact comp_parkPham_b h𝒞.1 hr1 hbound hε0 hε1 hq hp0 hp1 hρ0 hρ1 hρp hL_log hL_num hM
    · push Not at hM
      have hsq_ge : (1 : ℝ) ≤ Real.sqrt ε⁻¹ := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith only [hinv])
      have hL_bg : 585 * C_scale * Λ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ L := by
        rw [hC_eq]
        have hprod_nn : 0 ≤ ε⁻¹ ^ 2 * Λ * Real.log (Real.exp 1 * (r_c : ℝ)) := by positivity
        nlinarith only [hL_raw, hprod_nn]
      have hKfloor_bg : (39 / 10 : ℝ) * Λ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ K_floor := by
        have hprod_nn : 0 ≤ Λ * Real.log (Real.exp 1 * (r_c : ℝ)) := by nlinarith only [hΛ_gt, hlog_er_gt]
        nlinarith only [hKfloor_sqrt, hsq_ge, hprod_nn]
      have hsw : (1e-14 : ℝ) / C_scale ≤ ε / 40 := by
        rw [div_le_iff₀ (by linarith only [hC_ge]), hC_eq]
        have h1 : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp [hε0.ne']
        have h2 : ε / 40 * (ε⁻¹ ^ 2 / 9) = ε⁻¹ / 360 := by
          calc ε / 40 * (ε⁻¹ ^ 2 / 9) = (ε * ε⁻¹ ^ 2) / 360 := by ring
            _ = ε⁻¹ / 360 := by rw [h1]
        rw [h2]; linarith only [hinv]
      have hbg := backward_global_bound h𝒞 hr_ge hrN hbound hρ0 hρ1 hq hK30
        (by linarith only [hε0] : 0 < ε / 40) (by linarith only [hε1] : ε / 40 ≤ 1 / 100)
        hC_ge hL_bg hKfloor_bg hr_small hsw
      dsimp only at hbg
      have hM_lb : ε / 8 < negLogIndep V 𝒞 p / (- Real.log (1 - p)) := by
        have hlog_ρ_lt : - Real.log (1 - ρ₀) < 2 := by
          have h1 : (1 / 3 : ℝ) < 1 - ρ₀ := by linarith only [hρ1]
          have h2 := Real.log_lt_log (by norm_num) h1
          rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h2
          linarith only [h2, log_three_lt_11_10]
        have hlog_ρ_pos : 0 < - Real.log (1 - ρ₀) := by
          linarith only [Real.log_neg (by linarith only [hρ1] : 0 < 1 - ρ₀)
            (by linarith only [hρ0] : 1 - ρ₀ < 1)]
        have h1 : ε / 8 < negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀)) := by
          rw [lt_div_iff₀ hlog_ρ_pos]; nlinarith only [hM, hlog_ρ_lt, hε0]
        exact lt_of_lt_of_le h1
          (monotoneOn_negLogIndep_div_neg_log h𝒞.1 ⟨hρ0, by linarith only [hρ1]⟩ ⟨hp0, hp1⟩ hρp.le)
      -- Bound the tail by 1e-4 * ε^2
      have htail : 4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
          (1 - Real.exp (-(1 / 20 : ℝ) * Λ)) ≤ 1e-4 * ε ^ 2 := by
        have hden : (1 / 3 : ℝ) ≤ 1 - Real.exp (-(1 / 20 : ℝ) * Λ) := by
          have h2 : Real.exp (-(1 / 20 : ℝ) * Λ) ≤ Real.exp (-(3 / 5 : ℝ)) :=
            Real.exp_le_exp.2 (by linarith only [hΛ_gt])
          have h3 : (8 / 5 : ℝ) ≤ Real.exp (3 / 5 : ℝ) := by
            linarith only [Real.add_one_le_exp (3 / 5 : ℝ)]
          have h4 : Real.exp (-(3 / 5 : ℝ)) ≤ 5 / 8 := by
            rw [Real.exp_neg]
            exact (inv_le_comm₀ (Real.exp_pos _) (by norm_num)).2 (by linarith only [h3])
          linarith only [h2, h4]
        set u : ℝ := (1 / 20 : ℝ) * K_floor * Λ
        have hu_sq : 900 * Real.sqrt ε⁻¹ ≤ u := by
          have hK1 : 1560 * Real.sqrt ε⁻¹ ≤ K_floor := by
            have h156 : (156 : ℝ) ≤ Λ * Real.log (Real.exp 1 * (r_c : ℝ)) := by
              nlinarith only [hΛ_gt, hlog_er_gt]
            have hsq_nn : 0 ≤ Real.sqrt ε⁻¹ := Real.sqrt_nonneg _
            nlinarith only [hKfloor_sqrt, h156, hsq_nn]
          dsimp [u]
          have hsq_nn : 0 ≤ Real.sqrt ε⁻¹ := Real.sqrt_nonneg _
          nlinarith only [hK1, hΛ_gt, hsq_nn]
        have hu_pos : 0 < u := lt_of_lt_of_le (by positivity) hu_sq
        have hpow5 : (u / 5) ^ 5 ≤ Real.exp u := by
          have h1 : u / 5 ≤ Real.exp (u / 5) := by linarith only [Real.add_one_le_exp (u / 5)]
          have h2 := pow_le_pow_left₀ (by linarith only [hu_pos]) h1 5
          have heq : (Real.exp (u / 5)) ^ 5 = Real.exp u := by
            rw [← Real.exp_nat_mul]; congr 1; ring
          rwa [heq] at h2
        have hexp_neg : Real.exp (-u) ≤ 3125 / u ^ 5 := by
          rw [Real.exp_neg, le_div_iff₀ (by positivity)]
          have : u ^ 5 = 3125 * (u / 5) ^ 5 := by ring
          have h1 : (Real.exp u)⁻¹ * (3125 * (u / 5) ^ 5) ≤ (Real.exp u)⁻¹ * (3125 * Real.exp u) := by
            gcongr
          rw [← this] at h1
          have h2 : (Real.exp u)⁻¹ * (3125 * Real.exp u) = 3125 := by
            field_simp [(Real.exp_pos u).ne']
          linarith only [h1, h2]
        have hK_le : 4 * K_floor ≤ 7 * u := by
          have hK_eq : K_floor = 20 * u / Λ := by dsimp [u]; field_simp [hΛ_gt.ne']
          rw [hK_eq, mul_div_assoc', div_le_iff₀ (by linarith only [hΛ_gt])]
          nlinarith only [hΛ_gt, hu_pos]
        have hu4 : 900 ^ 4 * ε⁻¹ ^ 2 ≤ u ^ 4 := by
          have hpow := pow_le_pow_left₀ (by positivity) hu_sq 4
          have hsq4 : (900 * Real.sqrt ε⁻¹) ^ 4 = 900 ^ 4 * ε⁻¹ ^ 2 := by
            have hsq : Real.sqrt ε⁻¹ ^ 2 = ε⁻¹ := Real.sq_sqrt (inv_nonneg.2 hε0.le)
            calc (900 * Real.sqrt ε⁻¹) ^ 4
                = 900 ^ 4 * (Real.sqrt ε⁻¹ ^ 2) ^ 2 := by ring
              _ = 900 ^ 4 * ε⁻¹ ^ 2 := by rw [hsq]
          rwa [hsq4] at hpow
        have hnum : 4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) ≤ 1e-5 * ε ^ 2 := by
          have hneg : -(1 / 20 : ℝ) * K_floor * Λ = -u := by dsimp [u]; ring
          rw [hneg]
          calc 4 * K_floor * Real.exp (-u)
              ≤ (7 * u) * (3125 / u ^ 5) :=
                mul_le_mul hK_le hexp_neg (Real.exp_pos _).le (by positivity)
            _ = 21875 / u ^ 4 := by field_simp [hu_pos.ne']; norm_num
            _ ≤ 21875 / (900 ^ 4 * ε⁻¹ ^ 2) :=
                div_le_div_of_nonneg_left (by norm_num) (by positivity) hu4
            _ = (21875 / 900 ^ 4 : ℝ) * ε ^ 2 := by field_simp [hε0.ne']
            _ ≤ 1e-5 * ε ^ 2 := by
                have hε2 : 0 ≤ ε ^ 2 := sq_nonneg ε
                have hc : (21875 / 900 ^ 4 : ℝ) ≤ 1e-5 := by norm_num
                exact mul_le_mul_of_nonneg_right hc hε2
        calc 4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
              (1 - Real.exp (-(1 / 20 : ℝ) * Λ))
            ≤ (1e-5 * ε ^ 2) / (1 / 3 : ℝ) := div_le_div₀ (by positivity) hnum (by norm_num) hden
          _ ≤ 1e-4 * ε ^ 2 := by
              have : 0 ≤ ε ^ 2 := sq_nonneg ε
              nlinarith only [this]
      have hBD_nn : 0 ≤ expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀ :=
        add_nonneg (expectedBlocked_nonneg h𝒞.1 hρ0 (by linarith only [hρ1]))
          (hcSlack_nonneg h𝒞.1 hρ0 (by linarith only [hρ1]))
      have hmcw : minCoverWeight V 𝒞 q ≤
          (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
        set Mnorm : ℝ := negLogIndep V 𝒞 p / (- Real.log (1 - p))
        have hM_nn : 0 ≤ Mnorm := by linarith only [hM_lb, hε0]
        have h1m4 : 0 < 1 - ε / 4 := by linarith only [hε1]
        have h1m3 : 0 < 1 - ε / 3 := by linarith only [hε1]
        have h1 : smallEdgeMult K_sr * q *
              ((1 + ε / 40) * (expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀)) ≤
            (1 - ε / 4)⁻¹ * q * ((1 + ε / 40) * ((1 - ε / 3)⁻¹ * Mnorm)) := by
          have ha : smallEdgeMult K_sr * q ≤ (1 - ε / 4)⁻¹ * q :=
            mul_le_mul_of_nonneg_right hsm.le hq.le
          have hb : (1 + ε / 40) * (expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀) ≤
              (1 + ε / 40) * ((1 - ε / 3)⁻¹ * Mnorm) := by
            have hBD' : expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀ ≤ (1 - ε / 3)⁻¹ * Mnorm := by
              simpa only [one_div] using hBD_le
            exact mul_le_mul_of_nonneg_left hBD' (by positivity)
          exact mul_le_mul ha hb (by positivity) (by positivity)
        have h2 : (4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
              (1 - Real.exp (-(1 / 20 : ℝ) * Λ))) * q ≤
            (8e-4 * ε) * (q * Mnorm) := by
          have h2a : (4 * K_floor * Real.exp (-(1 / 20 : ℝ) * K_floor * Λ) /
                (1 - Real.exp (-(1 / 20 : ℝ) * Λ))) * q ≤ (1e-4 * ε ^ 2) * q :=
            mul_le_mul_of_nonneg_right htail hq.le
          have h2b : (1e-4 * ε ^ 2) * q ≤ (8e-4 * ε) * (q * Mnorm) := by
            have : ε / 8 * (8e-4 * ε * q) ≤ Mnorm * (8e-4 * ε * q) :=
              mul_le_mul_of_nonneg_right hM_lb.le (by positivity)
            linarith only [this]
          exact h2a.trans h2b
        have hinv4_ge : (1 : ℝ) ≤ (1 - ε / 4)⁻¹ := one_le_inv₀ h1m4 |>.2 (by linarith only [hε0])
        have hinv3_ge : (1 : ℝ) ≤ (1 - ε / 3)⁻¹ := one_le_inv₀ h1m3 |>.2 (by linarith only [hε0])
        have hfac : (1 - ε / 4)⁻¹ * (1 + ε / 40) * (1 - ε / 3)⁻¹ + 8e-4 * ε ≤
            (1 - ε / 4)⁻¹ * (1 + ε / 6) * (1 - ε / 3)⁻¹ := by
          have hprod_ge : (1 : ℝ) ≤ (1 - ε / 4)⁻¹ * (1 - ε / 3)⁻¹ := by
            nlinarith only [hinv4_ge, hinv3_ge]
          nlinarith only [hprod_ge, hε0]
        have htot : (1 - ε / 4)⁻¹ * (1 + ε / 40) * (1 - ε / 3)⁻¹ + 8e-4 * ε ≤ (1 - ε)⁻¹ :=
          hfac.trans (eps_factor_le hε0 hε1)
        have hqM : 0 ≤ q * Mnorm := mul_nonneg hq.le hM_nn
        have hrew : (1 - ε / 4)⁻¹ * q * ((1 + ε / 40) * ((1 - ε / 3)⁻¹ * Mnorm)) +
              8e-4 * ε * (q * Mnorm) =
            ((1 - ε / 4)⁻¹ * (1 + ε / 40) * (1 - ε / 3)⁻¹ + 8e-4 * ε) * (q * Mnorm) := by ring
        have hmul := mul_le_mul_of_nonneg_right htot hqM
        linarith only [hbg, h1, h2, hrew, hmul]
      exact of_mcw_le_inv_mul hq hp0 hp1 h1mε hmcw

private lemma comp_local_b
    {V : Finset α} {𝒞 : Finset (Finset α)} (h𝒞 : IsAntichainOn V 𝒞)
    {ε q p : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3) (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hnotlin : p < (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) * (effRank 𝒞 : ℝ) * q)
    (hgap : 6000 * ε⁻¹ ^ 4 *
      max (Real.log (Real.exp 1 * (effRank 𝒞 : ℝ)))
        (max (Real.log (Real.exp 1 * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)))
          (min (Real.sqrt (Real.log ((max 2 𝒞.card : ℕ) : ℝ)))
            (Real.sqrt ((effRank 𝒞 : ℝ) * Real.log (2 * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)))))) * q ≤ p) :
    ((1 - ε) * (- Real.log (1 - p)) / q) * minCoverWeight V 𝒞 q ≤ negLogIndep V 𝒞 p := by
  set r_c : ℕ := effRank 𝒞
  set Δ_c : ℕ := max 1 (maxDeg 𝒞)
  set X_c : ℝ := max (Real.log (Real.exp 1 * (r_c : ℝ)))
    (max (Real.log (Real.exp 1 * (Δ_c : ℝ)))
      (min (Real.sqrt (Real.log ((max 2 𝒞.card : ℕ) : ℝ)))
        (Real.sqrt ((r_c : ℝ) * Real.log (2 * (Δ_c : ℝ))))))
  have hr1 : 1 ≤ r_c := effRank_ge_one 𝒞
  have hΔ1 : 1 ≤ Δ_c := le_max_left 1 _
  have hbound : ∀ E ∈ 𝒞, E.card ≤ r_c := fun E hE => card_le_effRank hE
  have hlog_er_le_X : Real.log (Real.exp 1 * (r_c : ℝ)) ≤ X_c := le_max_left _ _
  have hlog_eΔ_le_X : Real.log (Real.exp 1 * (Δ_c : ℝ)) ≤ X_c :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hinv : (3 : ℝ) ≤ ε⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hε0]; linarith only [hε1]
  have hceil2_le : (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) ≤ 3 * ε⁻¹ ^ 2 := by
    have hlog_le : Real.log (Real.exp 1 / ε) ≤ ε⁻¹ := by
      have hinv_pos : 0 < ε⁻¹ := inv_pos.2 hε0
      have hdiv : Real.log (Real.exp 1 / ε) = 1 + Real.log ε⁻¹ := by
        rw [div_eq_mul_inv, Real.log_mul (Real.exp_pos 1).ne' hinv_pos.ne', Real.log_exp]
      linarith only [hdiv, Real.log_le_sub_one_of_pos hinv_pos]
    have hlog_nn : 0 ≤ Real.log (Real.exp 1 / ε) := by
      linarith only [log_exp_div_ge_two hε0 hε1]
    have hlt : (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) <
        2 * ε⁻¹ * Real.log (Real.exp 1 / ε) + 1 := Nat.ceil_lt_add_one (by positivity)
    nlinarith only [hlt, hlog_le, hinv]
  have hr_ge : 47035 ≤ r_c := by
    apply local_rank_lb hr1
    have h1 : 6000 * ε⁻¹ ^ 4 * Real.log (Real.exp 1 * (r_c : ℝ)) * q <
        3 * ε⁻¹ ^ 2 * (r_c : ℝ) * q := by
      have ha : 6000 * ε⁻¹ ^ 4 * Real.log (Real.exp 1 * (r_c : ℝ)) * q ≤ p := by
        have hpos : 0 ≤ 6000 * ε⁻¹ ^ 4 * q := by positivity
        have : 6000 * ε⁻¹ ^ 4 * Real.log (Real.exp 1 * (r_c : ℝ)) * q ≤
            6000 * ε⁻¹ ^ 4 * X_c * q := by nlinarith only [hlog_er_le_X, hpos]
        exact this.trans hgap
      have hb : (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) * (r_c : ℝ) * q ≤
          3 * ε⁻¹ ^ 2 * (r_c : ℝ) * q := by
        have hpos : 0 ≤ (r_c : ℝ) * q := by positivity
        nlinarith only [hceil2_le, hpos]
      exact lt_of_le_of_lt ha (lt_of_lt_of_le hnotlin hb)
    have h2 : 2000 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 * (r_c : ℝ)) < (r_c : ℝ) := by
      have hdiv : 0 < 3 * ε⁻¹ ^ 2 * q := by positivity
      have : 3 * ε⁻¹ ^ 2 * q * (2000 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 * (r_c : ℝ))) <
          3 * ε⁻¹ ^ 2 * q * (r_c : ℝ) := by linarith only [h1]
      exact lt_of_mul_lt_mul_left this hdiv.le
    have hlog_er_nn : 0 ≤ Real.log (Real.exp 1 * (r_c : ℝ)) := by
      have : (1 : ℝ) ≤ (r_c : ℝ) := by exact_mod_cast hr1
      exact Real.log_nonneg (by nlinarith only [this, Real.add_one_le_exp (1 : ℝ)])
    have h9 : (9 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith only [hinv]
    nlinarith only [h2, h9, hlog_er_nn]
  rcases exists_sqrt_uMVT_density h𝒞.1 hp0 hp1 (by linarith only [hε0] : 0 < ε / 3)
      (by linarith only [hε1] : ε / 3 ≤ 1 / 3) with
    ⟨ρ₀, hρ0, hρ1, hρp, hρ_lb, hBD_le⟩
  set L : ℝ := ρ₀ / q
  set C_scale : ℝ := (1 / (3 * ε)) ^ 2
  have hC_ge : (1 : ℝ) ≤ C_scale := by
    dsimp [C_scale]
    have h1 : (1 : ℝ) ≤ 1 / (3 * ε) := by
      rw [one_le_div (by positivity)]; linarith only [hε1]
    nlinarith only [h1]
  have hC_eq : C_scale = ε⁻¹ ^ 2 / 9 := by
    dsimp [C_scale]; field_simp [hε0.ne']; ring
  have hL_raw : (6000 / 9 : ℝ) * ε⁻¹ ^ 2 * X_c ≤ L := by
    dsimp [L]
    rw [le_div_iff₀ hq]
    have hmul : (ε / 3) ^ 2 * (6000 * ε⁻¹ ^ 4 * X_c * q) ≤ (ε / 3) ^ 2 * p :=
      mul_le_mul_of_nonneg_left hgap (by positivity)
    have hsimp : (ε / 3) ^ 2 * (6000 * ε⁻¹ ^ 4 * X_c * q) =
        (6000 / 9 : ℝ) * ε⁻¹ ^ 2 * X_c * q := by field_simp [hε0.ne']; ring
    linarith only [hmul, hsimp, hρ_lb]
  have hlog_er_gt : (11.7585 : ℝ) < Real.log (Real.exp 1 * (r_c : ℝ)) := by
    rw [Real.log_mul (Real.exp_pos 1).ne' (by positivity), Real.log_exp]
    have hle : (47034 : ℝ) ≤ (r_c : ℝ) := by exact_mod_cast (show 47034 ≤ r_c by omega)
    linarith only [log_47034_gt, Real.log_le_log (by norm_num) hle]
  set K_sr : ℝ := (Nat.ceil (10 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ)
  have hK30 : (30 : ℝ) ≤ K_sr := Ksr_eps_ge_30 hε0 hε1
  have hK_le_sqrt : K_sr ≤ 21 * ε⁻¹ * Real.sqrt ε⁻¹ := Ksr_eps_le_sqrt hε0 hε1
  have hK_le_sq : K_sr ≤ 11 * ε⁻¹ ^ 2 := Ksr_eps_le_sq hε0 hε1
  have hsm : smallEdgeMult K_sr < (1 - ε / 4)⁻¹ :=
    smallEdgeMult_eps_lt hε0 hε1 (by
      have : 10 / ε * Real.log (Real.exp 1 / ε) = 10 * ε⁻¹ * Real.log (Real.exp 1 / ε) := by ring
      rw [this]; exact Nat.le_ceil _)
  set K_floor : ℝ := ((2 / 3 : ℝ) / K_sr) * L
  have hKfloor_sqrt : 21 * Real.sqrt ε⁻¹ * X_c ≤ K_floor := by
    have hrat : 21 * Real.sqrt ε⁻¹ ≤ ((2 / 3 : ℝ) / K_sr) * ((6000 / 9 : ℝ) * ε⁻¹ ^ 2) := by
      have hK_pos : 0 < K_sr := by linarith only [hK30]
      rw [div_mul_eq_mul_div, le_div_iff₀ hK_pos]
      have hsq : Real.sqrt ε⁻¹ * Real.sqrt ε⁻¹ = ε⁻¹ := Real.mul_self_sqrt (inv_nonneg.2 hε0.le)
      have h1 : 21 * Real.sqrt ε⁻¹ * K_sr ≤ 21 * Real.sqrt ε⁻¹ * (21 * ε⁻¹ * Real.sqrt ε⁻¹) :=
        mul_le_mul_of_nonneg_left hK_le_sqrt (by positivity)
      have h2 : 21 * Real.sqrt ε⁻¹ * (21 * ε⁻¹ * Real.sqrt ε⁻¹) = 441 * ε⁻¹ ^ 2 := by
        calc 21 * Real.sqrt ε⁻¹ * (21 * ε⁻¹ * Real.sqrt ε⁻¹)
            = 441 * ε⁻¹ * (Real.sqrt ε⁻¹ * Real.sqrt ε⁻¹) := by ring
          _ = 441 * ε⁻¹ * ε⁻¹ := by rw [hsq]
          _ = 441 * ε⁻¹ ^ 2 := by ring
      have h3 : (2 / 3 : ℝ) * ((6000 / 9 : ℝ) * ε⁻¹ ^ 2) = (4000 / 9 : ℝ) * ε⁻¹ ^ 2 := by ring
      have hsq_nn : 0 ≤ ε⁻¹ ^ 2 := sq_nonneg _
      nlinarith only [h1, h2, h3, hsq_nn]
    have hX_nn : 0 ≤ X_c := by linarith only [hlog_er_le_X, hlog_er_gt]
    have h1 : 21 * Real.sqrt ε⁻¹ * X_c ≤
        ((2 / 3 : ℝ) / K_sr) * ((6000 / 9 : ℝ) * ε⁻¹ ^ 2 * X_c) := by
      have := mul_le_mul_of_nonneg_right hrat hX_nn
      linarith only [this]
    have h2 : ((2 / 3 : ℝ) / K_sr) * ((6000 / 9 : ℝ) * ε⁻¹ ^ 2 * X_c) ≤ K_floor :=
      mul_le_mul_of_nonneg_left hL_raw (by positivity)
    exact h1.trans h2
  have h1mε : 0 < 1 - ε := by linarith only [hε1]
  have hlog_p : 0 < - Real.log (1 - p) := by
    linarith only [Real.log_neg (sub_pos.2 hp1) (by linarith only [hp0] : 1 - p < 1)]
  by_cases hr_small : (r_c : ℝ) ≤ K_floor
  · have hgap_sr : K_sr * (r_c : ℝ) * q ≤ ρ₀ := by
      have hK_pos : 0 < K_sr := by linarith only [hK30]
      have hEq : K_sr * K_floor * q = (2 / 3 : ℝ) * ρ₀ := by
        dsimp [K_floor, L]; field_simp [hq.ne', hK_pos.ne']
      have hle : K_sr * (r_c : ℝ) * q ≤ K_sr * K_floor * q :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr_small hK_pos.le) hq.le
      linarith only [hle, hEq, hρ0]
    have hsm_b := smallEdge_mult_bound h𝒞.1 hr1 hbound hq (by linarith only [hK30])
      hρ0 (by linarith only [hρ1]) hgap_sr
    have hmono := monotoneOn_negLogIndep_div_neg_log h𝒞.1 ⟨hρ0, by linarith only [hρ1]⟩ ⟨hp0, hp1⟩ hρp.le
    have hinv_le : (1 - ε / 4)⁻¹ ≤ (1 - ε)⁻¹ := inv_anti₀ h1mε (by linarith only [hε0])
    have hM_nn : 0 ≤ negLogIndep V 𝒞 p / (- Real.log (1 - p)) :=
      div_nonneg (negLogIndep_nonneg h𝒞.1 hp0 hp1) hlog_p.le
    have hmcw : minCoverWeight V 𝒞 q ≤
        (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
      have hsm_pos : 0 < smallEdgeMult K_sr :=
        lt_trans zero_lt_one (smallEdgeMult_gt_one (by linarith only [hK30]))
      calc minCoverWeight V 𝒞 q
          ≤ smallEdgeMult K_sr * q * (negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀))) := hsm_b
        _ ≤ smallEdgeMult K_sr * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) :=
            mul_le_mul_of_nonneg_left hmono (by positivity)
        _ ≤ (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
            have : 0 ≤ q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by positivity
            nlinarith only [hsm, hinv_le, this]
    exact of_mcw_le_inv_mul hq hp0 hp1 h1mε hmcw
  · push Not at hr_small
    by_cases hM : negLogIndep V 𝒞 ρ₀ ≤ ε / 4
    · have hL_log : 1200 * ε⁻¹ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤ L := by
        have h1 : (1200 : ℝ) * ε⁻¹ ≤ (6000 / 9 : ℝ) * ε⁻¹ ^ 2 := by nlinarith only [hinv]
        have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (r_c : ℝ)) := by linarith only [hlog_er_gt]
        have h2 : 1200 * ε⁻¹ * Real.log (Real.exp 1 * (r_c : ℝ)) ≤
            (6000 / 9 : ℝ) * ε⁻¹ ^ 2 * Real.log (Real.exp 1 * (r_c : ℝ)) :=
          mul_le_mul_of_nonneg_right h1 hlog_nn
        have h3 : (6000 / 9 : ℝ) * ε⁻¹ ^ 2 * Real.log (Real.exp 1 * (r_c : ℝ)) ≤
            (6000 / 9 : ℝ) * ε⁻¹ ^ 2 * X_c :=
          mul_le_mul_of_nonneg_left hlog_er_le_X (by positivity)
        exact h2.trans (h3.trans hL_raw)
      have hL_num : 7800 * ε⁻¹ ^ 2 ≤ L := by
        have hsq_nn : 0 ≤ ε⁻¹ ^ 2 := sq_nonneg _
        have hX : (11.7585 : ℝ) ≤ X_c := by linarith only [hlog_er_le_X, hlog_er_gt]
        nlinarith only [hX, hsq_nn, hL_raw]
      exact comp_parkPham_b h𝒞.1 hr1 hbound hε0 hε1 hq hp0 hp1 hρ0 hρ1 hρp hL_log hL_num hM
    · push Not at hM
      by_cases hρ_harris : ρ₀ < 1 / (2 * (Δ_c : ℝ))
      · have hlog_prod : Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) ≤ 2 * X_c := by
          have hr_pos : (0 : ℝ) < (r_c : ℝ) := by positivity
          have hΔ_pos : (0 : ℝ) < (Δ_c : ℝ) := by positivity
          have h1 : Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) =
              Real.log (Real.exp 1 * (r_c : ℝ)) + Real.log (Δ_c : ℝ) := by
            rw [Real.log_mul (by positivity) hΔ_pos.ne']
          have h2 : Real.log (Δ_c : ℝ) ≤ Real.log (Real.exp 1 * (Δ_c : ℝ)) := by
            rw [Real.log_mul (Real.exp_pos 1).ne' hΔ_pos.ne', Real.log_exp]; linarith
          linarith only [h1, h2, hlog_er_le_X, hlog_eΔ_le_X]
        have hmax_le : max 180 (max (6 * K_sr) (4 / (ε / 20))) ≤ (1000 / 3 : ℝ) * ε⁻¹ ^ 2 := by
          have h9 : (9 : ℝ) ≤ ε⁻¹ ^ 2 := by nlinarith only [hinv]
          refine max_le (by linarith only [h9]) (max_le ?_ ?_)
          · linarith only [hK_le_sq, h9]
          · have h4 : 4 / (ε / 20) = 80 * ε⁻¹ := by field_simp [hε0.ne']; norm_num
            rw [h4]; nlinarith only [hinv]
        have hlog_prod_nn : 0 ≤ Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) := by
          have hr' : (1 : ℝ) ≤ (r_c : ℝ) := by exact_mod_cast hr1
          have hΔ' : (1 : ℝ) ≤ (Δ_c : ℝ) := by exact_mod_cast hΔ1
          have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have h1 : 1 ≤ Real.exp 1 * (r_c : ℝ) := by nlinarith only [he1, hr']
          exact Real.log_nonneg (by nlinarith only [h1, hΔ'])
        have hLh : max 180 (max (6 * K_sr) (4 / (ε / 20))) *
            Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) ≤ L := by
          have h1 := mul_le_mul_of_nonneg_right hmax_le hlog_prod_nn
          have h2 : (1000 / 3 : ℝ) * ε⁻¹ ^ 2 * Real.log (Real.exp 1 * (r_c : ℝ) * (Δ_c : ℝ)) ≤
              (6000 / 9 : ℝ) * ε⁻¹ ^ 2 * X_c := by
            have hsq_nn : 0 ≤ ε⁻¹ ^ 2 := sq_nonneg _
            nlinarith only [hlog_prod, hsq_nn]
          exact h1.trans (h2.trans hL_raw)
        have hht := harris_thinning_bound h𝒞 hr1 hbound hΔ1 (le_max_right 1 _)
          hρ0 hρ_harris hq (by linarith only [hε0] : 0 < ε / 20)
          (by linarith only [hε1] : ε / 20 ≤ 1 / 10) hK30 hLh
        have hB_le : expectedBlocked V 𝒞 ρ₀ ≤
            (1 - ε / 3)⁻¹ * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
          have h1 : expectedBlocked V 𝒞 ρ₀ ≤ expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀ := by
            linarith only [hcSlack_nonneg h𝒞.1 hρ0 (by linarith only [hρ1])]
          have h2 : expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀ ≤
              (1 - ε / 3)⁻¹ * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
            simpa only [one_div] using hBD_le
          exact h1.trans h2
        have hB_nn : 0 ≤ expectedBlocked V 𝒞 ρ₀ :=
          expectedBlocked_nonneg h𝒞.1 hρ0 (by linarith only [hρ1])
        have hM_nn : 0 ≤ negLogIndep V 𝒞 p / (- Real.log (1 - p)) :=
          div_nonneg (negLogIndep_nonneg h𝒞.1 hp0 hp1) hlog_p.le
        have h1m4 : 0 < 1 - ε / 4 := by linarith only [hε1]
        have h1m3 : 0 < 1 - ε / 3 := by linarith only [hε1]
        have hmcw : minCoverWeight V 𝒞 q ≤
            (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
          set Mnorm : ℝ := negLogIndep V 𝒞 p / (- Real.log (1 - p))
          have h1 : smallEdgeMult K_sr * (1 + ε / 20) * q * expectedBlocked V 𝒞 ρ₀ ≤
              (1 - ε / 4)⁻¹ * (1 + ε / 6) * q * ((1 - ε / 3)⁻¹ * Mnorm) := by
            have ha : smallEdgeMult K_sr * (1 + ε / 20) * q ≤ (1 - ε / 4)⁻¹ * (1 + ε / 6) * q := by
              have hsm_pos : 0 < smallEdgeMult K_sr :=
                lt_trans zero_lt_one (smallEdgeMult_gt_one (by linarith only [hK30]))
              have h1a : smallEdgeMult K_sr * (1 + ε / 20) ≤ (1 - ε / 4)⁻¹ * (1 + ε / 6) := by
                nlinarith only [hsm, hsm_pos, hε0]
              exact mul_le_mul_of_nonneg_right h1a hq.le
            exact mul_le_mul ha hB_le hB_nn (by positivity)
          have h2 : (1 - ε / 4)⁻¹ * (1 + ε / 6) * q * ((1 - ε / 3)⁻¹ * Mnorm) =
              ((1 - ε / 4)⁻¹ * (1 + ε / 6) * (1 - ε / 3)⁻¹) * (q * Mnorm) := by ring
          have h3 := mul_le_mul_of_nonneg_right (eps_factor_le hε0 hε1) (mul_nonneg hq.le hM_nn)
          linarith only [hht, h1, h2, h3]
        exact of_mcw_le_inv_mul hq hp0 hp1 h1mε hmcw
      · push Not at hρ_harris
        set P_tail : ℝ := 110 + 2 * Real.log (1 / ε)
        have hlog_inv_pos : 0 < Real.log (1 / ε) := by
          apply Real.log_pos
          rw [one_lt_div hε0]; linarith only [hε1]
        have hP_ge : (105 : ℝ) ≤ P_tail := by dsimp [P_tail]; linarith only [hlog_inv_pos]
        have hsq_ge : (1.7 : ℝ) ≤ Real.sqrt ε⁻¹ := by
          have h1 : (1.7 : ℝ) ^ 2 ≤ ε⁻¹ := by linarith only [hinv, show (1.7 : ℝ) ^ 2 ≤ 3 by norm_num]
          have h2 := Real.sqrt_le_sqrt h1
          rwa [Real.sqrt_sq (by norm_num)] at h2
        have hP_ratio : P_tail ≤ K_floor := by
          have hlog_le : Real.log (1 / ε) ≤ 2 * Real.sqrt ε⁻¹ := by
            have h1 : Real.log (1 / ε) ≤ Real.log (Real.exp 1 / ε) :=
              Real.log_le_log (by positivity) (div_le_div_of_nonneg_right
                (by linarith only [Real.add_one_le_exp (1 : ℝ)]) hε0.le)
            exact h1.trans (log_exp_div_le_two_sqrt hε0)
          have hP_ub : P_tail ≤ 70 * Real.sqrt ε⁻¹ := by
            dsimp [P_tail]; linarith only [hsq_ge, hlog_le]
          have hX : (11.7585 : ℝ) ≤ X_c := by linarith only [hlog_er_le_X, hlog_er_gt]
          have hsq_nn : 0 ≤ Real.sqrt ε⁻¹ := Real.sqrt_nonneg _
          nlinarith only [hP_ub, hX, hsq_nn, hKfloor_sqrt]
        have hL_bl : 1800 * C_scale * X_c ≤ L := by
          rw [hC_eq]
          have hX_nn : 0 ≤ X_c := by linarith only [hlog_er_le_X, hlog_er_gt]
          have hprod_nn : 0 ≤ ε⁻¹ ^ 2 * X_c := by positivity
          nlinarith only [hL_raw, hprod_nn]
        have hKfloor_bl : 12 * X_c ≤ K_floor := by
          have hX_nn : 0 ≤ X_c := by linarith only [hlog_er_le_X, hlog_er_gt]
          nlinarith only [hKfloor_sqrt, hsq_ge, hX_nn]
        have hsw : (1e-12 : ℝ) / C_scale ≤ ε / 40 := by
          rw [div_le_iff₀ (by linarith only [hC_ge]), hC_eq]
          have h1 : ε * ε⁻¹ ^ 2 = ε⁻¹ := by field_simp [hε0.ne']
          have h2 : ε / 40 * (ε⁻¹ ^ 2 / 9) = ε⁻¹ / 360 := by
            calc ε / 40 * (ε⁻¹ ^ 2 / 9) = (ε * ε⁻¹ ^ 2) / 360 := by ring
              _ = ε⁻¹ / 360 := by rw [h1]
          rw [h2]; linarith only [hinv]
        have hbl := backward_local_bound h𝒞 hr_ge hbound hΔ1 (le_max_right 1 _)
          hρ_harris hρ1 hq hK30 (by linarith only [hε0] : 0 < ε / 40)
          (by linarith only [hε1] : ε / 40 ≤ 1 / 100) hC_ge hP_ge
          hL_bl hKfloor_bl hr_small hP_ratio hsw
        have hM_lb : ε / 8 < negLogIndep V 𝒞 p / (- Real.log (1 - p)) := by
          have hlog_ρ_lt : - Real.log (1 - ρ₀) < 2 := by
            have h1 : (1 / 3 : ℝ) < 1 - ρ₀ := by linarith only [hρ1]
            have h2 := Real.log_lt_log (by norm_num) h1
            rw [Real.log_div one_ne_zero (by norm_num), Real.log_one, zero_sub] at h2
            linarith only [h2, log_three_lt_11_10]
          have hlog_ρ_pos : 0 < - Real.log (1 - ρ₀) := by
            linarith only [Real.log_neg (by linarith only [hρ1] : 0 < 1 - ρ₀)
              (by linarith only [hρ0] : 1 - ρ₀ < 1)]
          have h1 : ε / 8 < negLogIndep V 𝒞 ρ₀ / (- Real.log (1 - ρ₀)) := by
            rw [lt_div_iff₀ hlog_ρ_pos]; nlinarith only [hM, hlog_ρ_lt, hε0]
          exact lt_of_lt_of_le h1
            (monotoneOn_negLogIndep_div_neg_log h𝒞.1 ⟨hρ0, by linarith only [hρ1]⟩ ⟨hp0, hp1⟩ hρp.le)
        have hexp_P : Real.exp (-P_tail) ≤ 1e-6 * ε ^ 2 := by
          have hsplit : Real.exp (-P_tail) = Real.exp (-110 : ℝ) * Real.exp (-(2 * Real.log (1 / ε))) := by
            dsimp [P_tail]; rw [← Real.exp_add]; congr 1; ring
          have h110 : Real.exp (-110 : ℝ) ≤ 1e-6 := by
            have h1 : Real.exp (-110 : ℝ) ≤ Real.exp (-105 : ℝ) := Real.exp_le_exp.2 (by norm_num)
            linarith only [h1, exp_neg_105_lt]
          have h2log : Real.exp (-(2 * Real.log (1 / ε))) = ε ^ 2 := by
            have h1 : -(2 * Real.log (1 / ε)) = (2 : ℕ) * Real.log ε := by
              rw [Real.log_div one_ne_zero hε0.ne', Real.log_one, zero_sub]; norm_num
            rw [h1, Real.exp_nat_mul, Real.exp_log hε0]
          rw [hsplit, h2log]
          exact mul_le_mul_of_nonneg_right h110 (sq_nonneg ε)
        have hBD_nn : 0 ≤ expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀ :=
          add_nonneg (expectedBlocked_nonneg h𝒞.1 hρ0 (by linarith only [hρ1]))
            (hcSlack_nonneg h𝒞.1 hρ0 (by linarith only [hρ1]))
        have hmcw : minCoverWeight V 𝒞 q ≤
            (1 - ε)⁻¹ * q * (negLogIndep V 𝒞 p / (- Real.log (1 - p))) := by
          set Mnorm : ℝ := negLogIndep V 𝒞 p / (- Real.log (1 - p))
          have hM_nn : 0 ≤ Mnorm := by linarith only [hM_lb, hε0]
          have h1m4 : 0 < 1 - ε / 4 := by linarith only [hε1]
          have h1m3 : 0 < 1 - ε / 3 := by linarith only [hε1]
          have hinv4_ge : (1 : ℝ) ≤ (1 - ε / 4)⁻¹ := one_le_inv₀ h1m4 |>.2 (by linarith only [hε0])
          have hinv3_ge : (1 : ℝ) ≤ (1 - ε / 3)⁻¹ := one_le_inv₀ h1m3 |>.2 (by linarith only [hε0])
          have hcoeff : smallEdgeMult K_sr + 2 * Real.exp (-P_tail) * Real.log 3 ≤
              (1 - ε / 4)⁻¹ * (1 + 1e-5 * ε) := by
            have hlog3 : Real.log 3 < 2 := by linarith only [log_three_lt_11_10]
            have hlog3_nn : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
            have hexp_pos : 0 < Real.exp (-P_tail) := Real.exp_pos _
            have h1 : 2 * Real.exp (-P_tail) * Real.log 3 ≤ 4e-6 * ε ^ 2 := by
              nlinarith only [hexp_P, hlog3, hlog3_nn, hexp_pos]
            have h2 : 4e-6 * ε ^ 2 ≤ 1e-5 * ε := by nlinarith only [hε0, hε1]
            have h3 : 1e-5 * ε ≤ (1 - ε / 4)⁻¹ * (1e-5 * ε) := by nlinarith only [hinv4_ge, hε0]
            linarith only [hsm, h1, h2, h3]
          have h1 : (smallEdgeMult K_sr + 2 * Real.exp (-P_tail) * Real.log 3) * q *
                ((1 + ε / 40) * (expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀)) ≤
              ((1 - ε / 4)⁻¹ * (1 + 1e-5 * ε)) * q * ((1 + ε / 40) * ((1 - ε / 3)⁻¹ * Mnorm)) := by
            have ha := mul_le_mul_of_nonneg_right hcoeff hq.le
            have hb : (1 + ε / 40) * (expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀) ≤
                (1 + ε / 40) * ((1 - ε / 3)⁻¹ * Mnorm) := by
              have hBD' : expectedBlocked V 𝒞 ρ₀ + hcSlack V 𝒞 ρ₀ ≤ (1 - ε / 3)⁻¹ * Mnorm := by
                simpa only [one_div] using hBD_le
              exact mul_le_mul_of_nonneg_left hBD' (by positivity)
            exact mul_le_mul ha hb (by positivity) (by positivity)
          have h2 : (2 * Real.exp (-P_tail)) * q ≤ (16e-6 * ε) * (q * Mnorm) := by
            have h2a : (2 * Real.exp (-P_tail)) * q ≤ (2e-6 * ε ^ 2) * q :=
              mul_le_mul_of_nonneg_right (by linarith only [hexp_P]) hq.le
            have h2b : (2e-6 * ε ^ 2) * q ≤ (16e-6 * ε) * (q * Mnorm) := by
              have : ε / 8 * (16e-6 * ε * q) ≤ Mnorm * (16e-6 * ε * q) :=
                mul_le_mul_of_nonneg_right hM_lb.le (by positivity)
              linarith only [this]
            exact h2a.trans h2b
          have hprod_ge : (1 : ℝ) ≤ (1 - ε / 4)⁻¹ * (1 - ε / 3)⁻¹ := by
            nlinarith only [hinv4_ge, hinv3_ge]
          have hfac : (1 - ε / 4)⁻¹ * (1 + 1e-5 * ε) * (1 + ε / 40) * (1 - ε / 3)⁻¹ + 16e-6 * ε ≤
              (1 - ε / 4)⁻¹ * (1 + ε / 6) * (1 - ε / 3)⁻¹ := by
            have hmid : (1 + 1e-5 * ε) * (1 + ε / 40) + 16e-6 * ε ≤ 1 + ε / 6 := by
              nlinarith only [hε0, hε1]
            nlinarith only [hmid, hprod_ge, hε0]
          have htot := hfac.trans (eps_factor_le hε0 hε1)
          have hqM : 0 ≤ q * Mnorm := mul_nonneg hq.le hM_nn
          have hrew : ((1 - ε / 4)⁻¹ * (1 + 1e-5 * ε)) * q * ((1 + ε / 40) * ((1 - ε / 3)⁻¹ * Mnorm)) +
                16e-6 * ε * (q * Mnorm) =
              ((1 - ε / 4)⁻¹ * (1 + 1e-5 * ε) * (1 + ε / 40) * (1 - ε / 3)⁻¹ + 16e-6 * ε) * (q * Mnorm) := by
            ring
          have hmul := mul_le_mul_of_nonneg_right htot hqM
          linarith only [hbl, h1, h2, hrew, hmul]
        exact of_mcw_le_inv_mul hq hp0 hp1 h1mε hmcw

/-- Theorem 1.1(b) (Exact Asymptotic Prefactor $c_* = 1$):
for every $\varepsilon \in (0, 1/3]$, every $q > 0$, and every $p \in (0, 1)$ satisfying either
$p \ge K_*^{(\varepsilon)}(\mathcal{F}_0) q$ or
$\min(p, \frac{1}{2\Delta_0}) \ge 200 \varepsilon^{-2} \ln(e/\varepsilon) \ln(e r_0 \Delta_0) q$,
$$M_p(\mathcal{F}) \ge (1 - \varepsilon) \frac{-\ln(1 - p)}{q} \tau_q(\mathcal{F}).$$ -/
theorem cover_probability_ineq_b
    (V₀ : Finset α) (ℱ : Finset (Finset α)) (hℱ : IsHypergraphOn V₀ ℱ)
    (ε q p : ℝ) (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 3)
    (hq : 0 < q) (hp0 : 0 < p) (hp1 : p < 1)
    (hgap :
      unifiedThresholdMultEps (minFamily ℱ) ε * q ≤ p ∨
      200 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
        Real.log (Real.exp 1 * (effRank (minFamily ℱ) : ℝ) *
          ((max 1 (maxDeg (minFamily ℱ)) : ℕ) : ℝ)) * q ≤
        min p (1 / (2 * ((max 1 (maxDeg (minFamily ℱ)) : ℕ) : ℝ)))) :
    ((1 - ε) * (- Real.log (1 - p)) / q) * minCoverWeight V₀ ℱ q ≤ negLogIndep V₀ ℱ p := by
  refine reduce_to_components hℱ hq hp0 hp1 (by linarith only [hε1]) (by linarith only [hε0])
    fun 𝒞 h𝒞 hV2 => ?_
  set ℱ₀ := minFamily ℱ
  have h𝒞_anti : IsAntichainOn (activeVerts 𝒞) 𝒞 :=
    component_isAntichainOn (minFamily_isAntichainOn hℱ) h𝒞
  have hr_le : (effRank 𝒞 : ℝ) ≤ (effRank ℱ₀ : ℝ) := by exact_mod_cast component_effRank_le h𝒞
  have hΔ_le : ((max 1 (maxDeg 𝒞) : ℕ) : ℝ) ≤ ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) := by
    exact_mod_cast max_le_max_left 1 (component_maxDeg_le h𝒞)
  have hN_le : ((activeVerts 𝒞).card : ℝ) ≤ (maxCompVerts ℱ₀ : ℝ) := by
    exact_mod_cast component_card_activeVerts_le h𝒞
  have hr_pos : (0 : ℝ) < (effRank 𝒞 : ℝ) := by
    have := effRank_ge_one 𝒞; positivity
  have hΔ_pos : (0 : ℝ) < ((max 1 (maxDeg 𝒞) : ℕ) : ℝ) := by
    have : 1 ≤ max 1 (maxDeg 𝒞) := le_max_left 1 _; positivity
  have hlog_er_le : Real.log (Real.exp 1 * (effRank 𝒞 : ℝ)) ≤
      Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ)) :=
    Real.log_le_log (by positivity) (by nlinarith only [hr_le, Real.exp_pos 1])
  have hlog_erΔ_le :
      Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) ≤
      Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) := by
    refine Real.log_le_log (by positivity) ?_
    have : Real.exp 1 * (effRank 𝒞 : ℝ) ≤ Real.exp 1 * (effRank ℱ₀ : ℝ) := by
      nlinarith only [hr_le, Real.exp_pos 1]
    exact mul_le_mul this hΔ_le hΔ_pos.le (by positivity)
  have hlog_eε_pos : 0 < Real.log (Real.exp 1 / ε) := by
    linarith only [log_exp_div_ge_two hε0 hε1]
  by_cases hlin : (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) * (effRank 𝒞 : ℝ) * q ≤ p
  · refine smallEdge_eps_bound h𝒞_anti.1 (effRank_ge_one 𝒞)
      (fun E hE => card_le_effRank hE) hq hε0 hε1 ?_ hp0 hp1 hlin
    have : 2 / ε * Real.log (Real.exp 1 / ε) = 2 * ε⁻¹ * Real.log (Real.exp 1 / ε) := by ring
    rw [this]; exact Nat.le_ceil _
  · push Not at hlin
    rcases hgap with hK | hH
    · unfold unifiedThresholdMultEps at hK
      simp only [min_mul_of_nonneg _ _ hq.le, min_le_iff] at hK
      rcases hK with h1 | h2 | h3 | h4
      · have hceil_nn : (0 : ℝ) ≤ (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) :=
          Nat.cast_nonneg _
        have : (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) * (effRank 𝒞 : ℝ) * q ≤
            (Nat.ceil (2 * ε⁻¹ * Real.log (Real.exp 1 / ε)) : ℝ) * (effRank ℱ₀ : ℝ) * q := by
          have := mul_le_mul_of_nonneg_left hr_le hceil_nn
          exact mul_le_mul_of_nonneg_right this hq.le
        linarith only [this, h1, hlin]
      · refine comp_global_b h𝒞_anti hV2 (effRank_le_card_activeVerts (by omega)) hε0 hε1 hq hp0 hp1 hlin ?_
        have hlogN : Real.log ((activeVerts 𝒞).card : ℝ) ≤ Real.log (maxCompVerts ℱ₀ : ℝ) :=
          Real.log_le_log (by positivity) hN_le
        have hlogN_nn : 0 ≤ Real.log ((activeVerts 𝒞).card : ℝ) :=
          Real.log_nonneg (by exact_mod_cast (show 1 ≤ (activeVerts 𝒞).card by omega))
        have hloger_nn : 0 ≤ Real.log (Real.exp 1 * (effRank 𝒞 : ℝ)) := by
          have : (1 : ℝ) ≤ (effRank 𝒞 : ℝ) := by exact_mod_cast effRank_ge_one 𝒞
          exact Real.log_nonneg (by nlinarith only [this, Real.add_one_le_exp (1 : ℝ)])
        have hmul := mul_le_mul hlogN hlog_er_le hloger_nn (le_trans hlogN_nn hlogN)
        have hpos : 0 ≤ 3000 * ε⁻¹ ^ 4 * q := by positivity
        nlinarith only [hmul, hpos, h2]
      · refine comp_harris_b h𝒞_anti hε0 hε1 hq hp0 hp1 ?_
        have hΔ0_ge : (1 : ℝ) ≤ ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) := by
          exact_mod_cast le_max_left 1 (maxDeg ℱ₀)
        have hlog_nn : 0 ≤ Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) *
            ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) := by
          have hr0 : (1 : ℝ) ≤ (effRank ℱ₀ : ℝ) := by exact_mod_cast effRank_ge_one ℱ₀
          have he1 : (1 : ℝ) ≤ Real.exp 1 := by linarith only [Real.add_one_le_exp (1 : ℝ)]
          have h1 : 1 ≤ Real.exp 1 * (effRank ℱ₀ : ℝ) := by nlinarith only [he1, hr0]
          exact Real.log_nonneg (by nlinarith only [h1, hΔ0_ge])
        have hfac_pos : 0 < 200 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) * q := by positivity
        refine le_min ?_ ?_
        · have hle1 : 200 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
                Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) * q ≤
              400 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
                Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q := by
            nlinarith only [hlog_erΔ_le, hlog_nn, hfac_pos]
          have hle2 : 400 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
                Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q ≤
              400 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) *
                Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q := by
            have h0 : 0 ≤ 400 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
                Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q := by
              nlinarith only [hlog_nn, hfac_pos]
            nlinarith only [hΔ0_ge, h0]
          linarith only [hle1, hle2, h3]
        · rw [le_div_iff₀ (by positivity)]
          have hprod : Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) *
                ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ) ≤
              Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) *
                ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) :=
            mul_le_mul hlog_erΔ_le hΔ_le hΔ_pos.le hlog_nn
          have hle : 200 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
                Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) * q *
                (2 * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) ≤
              400 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ) *
                Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q := by
            nlinarith only [hprod, hfac_pos]
          linarith only [hle, h3, hp1]
      · refine comp_local_b h𝒞_anti hε0 hε1 hq hp0 hp1 hlin ?_
        have hX := localDegScale_component_le h𝒞
        dsimp only at hX
        have hpos : 0 ≤ 6000 * ε⁻¹ ^ 4 * q := by positivity
        nlinarith only [hX, hpos, h4]
    · refine comp_harris_b h𝒞_anti hε0 hε1 hq hp0 hp1 ?_
      have hmin_le : min p (1 / (2 * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ))) ≤
          min p (1 / (2 * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ))) := by
        refine min_le_min_left p ?_
        exact div_le_div_of_nonneg_left zero_le_one (by positivity) (by linarith only [hΔ_le])
      have hfac_pos : 0 < 200 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) * q := by positivity
      have h1 : 200 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
            Real.log (Real.exp 1 * (effRank 𝒞 : ℝ) * ((max 1 (maxDeg 𝒞) : ℕ) : ℝ)) * q ≤
          200 * ε⁻¹ ^ 2 * Real.log (Real.exp 1 / ε) *
            Real.log (Real.exp 1 * (effRank ℱ₀ : ℝ) * ((max 1 (maxDeg ℱ₀) : ℕ) : ℝ)) * q := by
        nlinarith only [hlog_erΔ_le, hfac_pos]
      exact h1.trans (hH.trans hmin_le)

end MainCoverTheorem

end OneDensityUniversality
