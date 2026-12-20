module

public import OuterTree
public import SmallEdge

/-!
# BackwardCore: Abel Stall Lemma and Unified Filtration-Free Finite-Tree 1-Pass Kernel

Formalizes the shared infrastructure of Section 4.2 (Lemma 4.2 and Proposition 4.3 Steps 1–4):
- `abel_stall_lemma` (Lemma 4.2): 5-line Abel-summation LP-duality stall lemma.
- Linear fugacity schedule (`linFugacity`, `linDensity`, `linGamma`) and its exact step identities.
- `PassSpec`, `TreeState`, finite Markov transition kernel (`stepMidMap`, `stepLeafMap`,
  `stepNextState`), expected unresolved tail (`stepUnresolved`), and backward survival potential
  (`stepSurvivalPot`).
- Generic Step 3 cover-cost backward induction (`cover_cost_backward_ind`).
- Generic Step 4 survival-potential exponential bound (`survival_pot_le_exp`) and its two
  finite-tree trajectory unfoldings (`unresolved_le_of_min_stalls` and
  `unresolved_le_of_abel_stall`).
-/

@[expose] public section

namespace OneDensityUniversality

open scoped BigOperators

section BackwardCoreSection

variable {α : Type*} [DecidableEq α]

/-! ## Lemma 4.2: 5-Line Abel-Summation LP-Duality Stall Lemma -/

/-- Lemma 4.2 (5-Line Abel-Summation LP-Duality Stall Lemma):
for any strictly decreasing positive sequence $k_0 > k_1 > \dots > k_{s-1} > 0$ and any
nondecreasing integer sequence $0 \le i_0 \le \dots \le i_T \le s - 1$ with
$T > (s - 1) + A \Lambda \ln(e k_0 / k_{s-1})$, some level $j' < s$ has stall count
$m_{j'} \ge 1$ and tail-weighted stall sum $\sum_{r = j'}^{s - 1} m_r k_r > A k_{j'} \Lambda$. -/
private lemma seq_le_of_mono {n : ℕ} (seq : ℕ → ℕ) (hmono : ∀ t < n, seq t ≤ seq (t + 1)) :
    seq 0 ≤ seq n := by
  induction n with
  | zero => exact le_rfl
  | succ m ih =>
    exact (ih fun t ht => hmono t (Nat.lt_succ_of_lt ht)).trans (hmono m (Nat.lt_succ_self m))

private lemma card_jumps_le {T : ℕ} (seq : ℕ → ℕ)
    (hmono : ∀ t < T, seq t ≤ seq (t + 1)) :
    ((Finset.range T).filter fun t => seq t < seq (t + 1)).card ≤ seq T - seq 0 := by
  induction T with
  | zero => simp
  | succ n ih =>
    have hmono' : ∀ t < n, seq t ≤ seq (t + 1) := fun t ht => hmono t (Nat.lt_succ_of_lt ht)
    have hih := ih hmono'
    have hstep := hmono n (Nat.lt_succ_self n)
    have h0n : seq 0 ≤ seq n := seq_le_of_mono seq hmono'
    rw [Finset.range_add_one, Finset.filter_insert]
    split_ifs with hlt
    · rw [Finset.card_insert_of_notMem (by simp)]
      omega
    · omega

private lemma sum_log_diff_Ico {s : ℕ} (hs : 1 ≤ s) (k : ℕ → ℝ) :
    ∑ r ∈ Finset.Ico 1 s, (Real.log (k (r - 1)) - Real.log (k r)) =
      Real.log (k 0) - Real.log (k (s - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  induction m with
  | zero => simp
  | succ n ih =>
    have h1 : 1 ≤ n + 1 := by omega
    have hIco : Finset.Ico 1 (n + 1 + 1) = insert (n + 1) (Finset.Ico 1 (n + 1)) := by
      ext x
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco, Finset.sum_insert (by simp), ih h1]
    simp only [Nat.add_sub_cancel]
    ring

theorem abel_stall_lemma
    {s T : ℕ} (hs : 1 ≤ s)
    (k : ℕ → ℝ) (hk_pos : ∀ r < s, 0 < k r)
    (hk_dec : ∀ r, r + 1 < s → k (r + 1) < k r)
    {Λ A : ℝ} (hΛ : 0 < Λ) (hA : 0 < A)
    (seq : ℕ → ℕ) (hseq_le : ∀ t ≤ T, seq t < s)
    (hseq_mono : ∀ t < T, seq t ≤ seq (t + 1))
    (hT : ((s - 1 : ℕ) : ℝ) + A * Λ * Real.log (Real.exp 1 * k 0 / k (s - 1)) < (T : ℝ)) :
    ∃ j' < s,
      1 ≤ ((Finset.range T).filter fun t => seq t = j' ∧ seq (t + 1) = j').card ∧
      A * k j' * Λ <
        ∑ r ∈ Finset.Ico j' s,
          (((Finset.range T).filter fun t => seq t = r ∧ seq (t + 1) = r).card : ℝ) * k r := by
  let m : ℕ → ℕ := fun r => ((Finset.range T).filter fun t => seq t = r ∧ seq (t + 1) = r).card
  let S : ℕ → ℝ := fun j => ∑ r ∈ Finset.Ico j s, (m r : ℝ) * k r
  -- Step 1: Total stalls ≥ T - (s - 1).
  have hstalls_ge : T ≤ (s - 1) + ∑ r ∈ Finset.range s, m r := by
    let stalls := (Finset.range T).filter fun t => seq t = seq (t + 1)
    let jumps := (Finset.range T).filter fun t => seq t < seq (t + 1)
    have hunion : Finset.range T = stalls ∪ jumps := by
      ext t
      simp only [stalls, jumps, Finset.mem_union, Finset.mem_filter, Finset.mem_range]
      constructor
      · intro ht
        have hm := hseq_mono t ht
        rcases eq_or_lt_of_le hm with heq | hlt
        · exact Or.inl ⟨ht, heq⟩
        · exact Or.inr ⟨ht, hlt⟩
      · rintro (⟨ht, _⟩ | ⟨ht, _⟩) <;> exact ht
    have hdisj : Disjoint stalls jumps := by
      rw [Finset.disjoint_left]
      intro t h1 h2
      have h1' := (Finset.mem_filter.1 h1).2
      have h2' := (Finset.mem_filter.1 h2).2
      omega
    have hcard_T : T = stalls.card + jumps.card := by
      have := congrArg Finset.card hunion
      rw [Finset.card_range, Finset.card_union_of_disjoint hdisj] at this
      exact this
    have hjumps : jumps.card ≤ s - 1 := by
      have h1 : jumps.card ≤ seq T - seq 0 := card_jumps_le seq hseq_mono
      have h2 : seq T < s := hseq_le T le_rfl
      omega
    have hstalls_eq : stalls.card = ∑ r ∈ Finset.range s, m r := by
      have hpart : stalls = (Finset.range s).biUnion (fun r =>
          (Finset.range T).filter fun t => seq t = r ∧ seq (t + 1) = r) := by
        ext t
        simp only [stalls, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_range]
        constructor
        · rintro ⟨ht, heq⟩
          exact ⟨seq t, hseq_le t (le_of_lt ht), ht, rfl, heq.symm⟩
        · rintro ⟨r, _, ht, h1, h2⟩
          exact ⟨ht, h1.trans h2.symm⟩
      rw [hpart, Finset.card_biUnion]
      intro r₁ _ r₂ _ hne
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro t h1 h2
      have e1 := (Finset.mem_filter.1 h1).2.1
      have e2 := (Finset.mem_filter.1 h2).2.1
      exact hne (e1.symm.trans e2)
    omega
  -- Step 2: By contradiction, assume every active level j has S j ≤ A * k j * Λ.
  by_contra hcontra
  push Not at hcontra
  have hS_all : ∀ j < s, S j ≤ A * k j * Λ := by
    intro j hj
    -- Downward induction on d = s - 1 - j
    suffices ∀ d, d < s → S (s - 1 - d) ≤ A * k (s - 1 - d) * Λ by
      have hd : s - 1 - j < s := by omega
      have hidx : s - 1 - (s - 1 - j) = j := by omega
      simpa [hidx] using this (s - 1 - j) hd
    intro d hd
    induction d with
    | zero =>
      have hidx : s - 1 - 0 = s - 1 := by omega
      rw [hidx]
      by_cases hm : 1 ≤ m (s - 1)
      · exact hcontra (s - 1) (by omega) hm
      · have hm0 : m (s - 1) = 0 := by omega
        have hIco : Finset.Ico (s - 1) s = {s - 1} := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
        have hS0 : S (s - 1) = 0 := by simp [S, hIco, hm0]
        rw [hS0]
        exact mul_nonneg (mul_nonneg hA.le (hk_pos (s - 1) (by omega)).le) hΛ.le
    | succ n ih =>
      set j₀ := s - 1 - (n + 1)
      have hj₀ : j₀ < s := by omega
      by_cases hm : 1 ≤ m j₀
      · exact hcontra j₀ hj₀ hm
      · have hm0 : m j₀ = 0 := by omega
        have hnext : j₀ + 1 = s - 1 - n := by omega
        have hS_eq : S j₀ = S (j₀ + 1) := by
          have hIco : Finset.Ico j₀ s = insert j₀ (Finset.Ico (j₀ + 1) s) := by
            ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
          simp [S, hIco, hm0]
        rw [hS_eq, hnext]
        have hih := ih (by omega)
        have hklt : k (s - 1 - n) < k j₀ := by
          rw [← hnext]
          exact hk_dec j₀ (by omega)
        have hAΛ : 0 < A * Λ := mul_pos hA hΛ
        calc S (s - 1 - n) ≤ A * k (s - 1 - n) * Λ := hih
          _ = (A * Λ) * k (s - 1 - n) := by ring
          _ ≤ (A * Λ) * k j₀ := mul_le_mul_of_nonneg_left hklt.le hAΛ.le
          _ = A * k j₀ * Λ := by ring
  -- Step 3: Abel summation identity.
  have hS_diff : ∀ r < s, (m r : ℝ) = (S r - S (r + 1)) / k r := by
    intro r hr
    have hIco : Finset.Ico r s = insert r (Finset.Ico (r + 1) s) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    have hSr : S r = (m r : ℝ) * k r + S (r + 1) := by
      dsimp only [S]
      rw [hIco, Finset.sum_insert (by simp)]
    have hk_ne : k r ≠ 0 := (hk_pos r hr).ne'
    rw [hSr, add_sub_cancel_right, mul_div_cancel_right₀ _ hk_ne]
  have hS_s : S s = 0 := by simp [S]
  have habel : ∑ r ∈ Finset.range s, (m r : ℝ) =
      S 0 / k 0 + ∑ r ∈ Finset.Ico 1 s, S r * (1 / k r - 1 / k (r - 1)) := by
    have h1 : ∑ r ∈ Finset.range s, (m r : ℝ) =
        (∑ r ∈ Finset.range s, S r / k r) - (∑ r ∈ Finset.range s, S (r + 1) / k r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hS_diff r (Finset.mem_range.1 hr), sub_div]
    have h2 : ∑ r ∈ Finset.range s, S r / k r =
        S 0 / k 0 + ∑ r ∈ Finset.Ico 1 s, S r / k r := by
      have hpart : Finset.range s = insert 0 (Finset.Ico 1 s) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
      rw [hpart, Finset.sum_insert (by simp)]
    have h3 : ∑ r ∈ Finset.range s, S (r + 1) / k r =
        ∑ r ∈ Finset.Ico 1 s, S r / k (r - 1) := by
      have hpart : Finset.range s = insert (s - 1) (Finset.range (s - 1)) := by
        ext x; simp only [Finset.mem_range, Finset.mem_insert]; omega
      rw [hpart, Finset.sum_insert (by simp)]
      have hlast : S (s - 1 + 1) / k (s - 1) = 0 := by
        rw [Nat.sub_add_cancel hs, hS_s, zero_div]
      rw [hlast, zero_add]
      refine Finset.sum_nbij (fun r => r + 1) ?_ ?_ ?_ ?_
      · intro r hr; simp only [Finset.mem_range, Finset.mem_Ico] at hr ⊢; omega
      · intro r₁ _ r₂ _ h; dsimp only at h; omega
      · intro r hr
        simp only [Finset.mem_coe, Finset.mem_Ico] at hr
        exact ⟨r - 1, Finset.mem_coe.2 (Finset.mem_range.2 (by omega)), by dsimp only; omega⟩
      · intro r _; simp
    rw [h1, h2, h3, add_sub_assoc, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun r _ => by ring
  -- Step 4: Bound each term using S r ≤ A * k r * Λ and 1 - x ≤ -log x.
  have hterm0 : S 0 / k 0 ≤ A * Λ := by
    have hk0 := hk_pos 0 (by omega)
    rw [div_le_iff₀ hk0]
    have := hS_all 0 (by omega)
    linarith
  have hsum_bound : ∑ r ∈ Finset.Ico 1 s, S r * (1 / k r - 1 / k (r - 1)) ≤
      A * Λ * (Real.log (k 0) - Real.log (k (s - 1))) := by
    calc ∑ r ∈ Finset.Ico 1 s, S r * (1 / k r - 1 / k (r - 1))
        ≤ ∑ r ∈ Finset.Ico 1 s, A * Λ * (Real.log (k (r - 1)) - Real.log (k r)) := by
          refine Finset.sum_le_sum fun r hr => ?_
          have hr1 : 1 ≤ r := (Finset.mem_Ico.1 hr).1
          have hrs : r < s := (Finset.mem_Ico.1 hr).2
          have hkr := hk_pos r hrs
          have hkr1 := hk_pos (r - 1) (by omega)
          have hklt : k r < k (r - 1) := by
            have := hk_dec (r - 1) (by omega)
            rwa [Nat.sub_add_cancel hr1] at this
          have hdiff_nn : 0 ≤ 1 / k r - 1 / k (r - 1) := by
            rw [sub_nonneg]
            exact one_div_le_one_div_of_le hkr hklt.le
          have h1 : S r * (1 / k r - 1 / k (r - 1)) ≤
              (A * k r * Λ) * (1 / k r - 1 / k (r - 1)) :=
            mul_le_mul_of_nonneg_right (hS_all r hrs) hdiff_nn
          have h2 : (A * k r * Λ) * (1 / k r - 1 / k (r - 1)) =
              A * Λ * (1 - k r / k (r - 1)) := by
            field_simp [hkr.ne', hkr1.ne']
          have hlog : 1 - k r / k (r - 1) ≤ Real.log (k (r - 1)) - Real.log (k r) := by
            have hle := Real.log_le_sub_one_of_pos (div_pos hkr hkr1)
            rw [Real.log_div hkr.ne' hkr1.ne'] at hle
            linarith
          have h3 : A * Λ * (1 - k r / k (r - 1)) ≤
              A * Λ * (Real.log (k (r - 1)) - Real.log (k r)) :=
            mul_le_mul_of_nonneg_left hlog (mul_pos hA hΛ).le
          exact h1.trans (h2.le.trans h3)
      _ = A * Λ * ∑ r ∈ Finset.Ico 1 s, (Real.log (k (r - 1)) - Real.log (k r)) := by
          rw [← Finset.mul_sum]
      _ = A * Λ * (Real.log (k 0) - Real.log (k (s - 1))) := by
          rw [sum_log_diff_Ico hs k]
  have hlog_eq : Real.log (Real.exp 1 * k 0 / k (s - 1)) =
      1 + (Real.log (k 0) - Real.log (k (s - 1))) := by
    have hk0 := hk_pos 0 (by omega)
    have hks := hk_pos (s - 1) (by omega)
    rw [Real.log_div (mul_pos (Real.exp_pos 1) hk0).ne' hks.ne',
      Real.log_mul (Real.exp_pos 1).ne' hk0.ne', Real.log_exp]
    ring
  have hstalls_real : (T : ℝ) ≤ ((s - 1 : ℕ) : ℝ) + ∑ r ∈ Finset.range s, (m r : ℝ) := by
    exact_mod_cast hstalls_ge
  have hupper : ∑ r ∈ Finset.range s, (m r : ℝ) ≤
      A * Λ * Real.log (Real.exp 1 * k 0 / k (s - 1)) := by
    rw [habel, hlog_eq]
    linarith
  linarith

/-! ## Linear Fugacity Schedule -/

/-- Linear fugacity $\lambda_{\rho_t} = \lambda_{\rho_0}(1 - \frac{t}{T}(1 - \sigma))$. -/
noncomputable def linFugacity (ρ₀ σ : ℝ) (T t : ℕ) : ℝ :=
  activity ρ₀ * (1 - ((t : ℝ) / (T : ℝ)) * (1 - σ))

/-- Induced thinning density $\rho_t = \lambda_{\rho_t} / (1 + \lambda_{\rho_t})$. -/
noncomputable def linDensity (ρ₀ σ : ℝ) (T t : ℕ) : ℝ :=
  linFugacity ρ₀ σ T t / (1 + linFugacity ρ₀ σ T t)

/-- Step-$t$ thinning parameter $\gamma_t = \frac{1 - \sigma}{T - (t - 1)(1 - \sigma)}$ ($1 \le t \le T$). -/
noncomputable def linGamma (σ : ℝ) (T t : ℕ) : ℝ :=
  (1 - σ) / ((T : ℝ) - ((t - 1 : ℕ) : ℝ) * (1 - σ))

private lemma linFugacity_ge_sigma {ρ₀ σ : ℝ} {T t : ℕ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht : t ≤ T) :
    σ * activity ρ₀ ≤ linFugacity ρ₀ σ T t := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have htT : (t : ℝ) / (T : ℝ) ≤ 1 := (div_le_one hTpos).2 (Nat.cast_le.2 ht)
  have hfac : σ ≤ 1 - ((t : ℝ) / (T : ℝ)) * (1 - σ) := by nlinarith
  have hact : 0 < activity ρ₀ := activity_pos hρ0 hρ1
  unfold linFugacity
  nlinarith

private lemma linFugacity_pos {ρ₀ σ : ℝ} {T t : ℕ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht : t ≤ T) :
    0 < linFugacity ρ₀ σ T t :=
  lt_of_lt_of_le (mul_pos hσ0 (activity_pos hρ0 hρ1))
    (linFugacity_ge_sigma hρ0 hρ1 hσ0 hσ1 hT ht)

private lemma linFugacity_le_init {ρ₀ σ : ℝ} {T t : ℕ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hσ1 : σ < 1) (hT : 1 ≤ T) :
    linFugacity ρ₀ σ T t ≤ activity ρ₀ := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hnn : 0 ≤ ((t : ℝ) / (T : ℝ)) * (1 - σ) :=
    mul_nonneg (div_nonneg (Nat.cast_nonneg t) hTpos.le) (sub_nonneg.2 hσ1.le)
  have hact : 0 < activity ρ₀ := activity_pos hρ0 hρ1
  unfold linFugacity
  nlinarith

theorem linDensity_zero {ρ₀ σ : ℝ} {T : ℕ} (hρ1 : ρ₀ < 1) (hT : 1 ≤ T) :
    linDensity ρ₀ σ T 0 = ρ₀ := by
  have h1ρ : 1 - ρ₀ ≠ 0 := (sub_pos.2 hρ1).ne'
  have _ := hT
  unfold linDensity linFugacity activity
  simp only [Nat.cast_zero, zero_div, zero_mul, sub_zero, mul_one]
  field_simp [h1ρ]
  ring

theorem linDensity_pos {ρ₀ σ : ℝ} {T t : ℕ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht : t ≤ T) :
    0 < linDensity ρ₀ σ T t := by
  have hpos := linFugacity_pos hρ0 hρ1 hσ0 hσ1 hT ht
  exact div_pos hpos (by linarith)

theorem linDensity_lt_one {ρ₀ σ : ℝ} {T t : ℕ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht : t ≤ T) :
    linDensity ρ₀ σ T t < 1 := by
  have hpos := linFugacity_pos hρ0 hρ1 hσ0 hσ1 hT ht
  exact (div_lt_one (by linarith)).2 (by linarith)

theorem linDensity_le_init {ρ₀ σ : ℝ} {T t : ℕ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht : t ≤ T) :
    linDensity ρ₀ σ T t ≤ ρ₀ := by
  have hpos := linFugacity_pos hρ0 hρ1 hσ0 hσ1 hT ht
  have hle := linFugacity_le_init (t := t) hρ0 hρ1 hσ1 hT
  have h1ρ : 0 < 1 - ρ₀ := sub_pos.2 hρ1
  unfold linDensity
  rw [div_le_iff₀ (by linarith)]
  unfold activity at hle
  have hmul : linFugacity ρ₀ σ T t * (1 - ρ₀) ≤ ρ₀ := by
    exact (le_div_iff₀ h1ρ).1 hle
  nlinarith

theorem linGamma_pos {σ : ℝ} {T t : ℕ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    0 < linGamma σ T t := by
  have hden : 0 < (T : ℝ) - ((t - 1 : ℕ) : ℝ) * (1 - σ) := by
    have hlt : ((t - 1 : ℕ) : ℝ) < (T : ℝ) := Nat.cast_lt.2 (by omega)
    have hnn : 0 ≤ ((t - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  exact div_pos (sub_pos.2 hσ1) hden

theorem linGamma_lt_one {σ : ℝ} {T t : ℕ}
    (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht1 : 1 ≤ t) (htT : t ≤ T) :
    linGamma σ T t < 1 := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have ht_cast : ((t - 1 : ℕ) : ℝ) + 1 = (t : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel ht1
  have ht_le : (t : ℝ) ≤ (T : ℝ) := Nat.cast_le.2 htT
  have hden : 0 < (T : ℝ) - ((t - 1 : ℕ) : ℝ) * (1 - σ) := by nlinarith
  unfold linGamma
  rw [div_lt_one hden]
  nlinarith

theorem linDensity_step {ρ₀ σ : ℝ} {T t : ℕ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht : t < T) :
    linDensity ρ₀ σ T (t + 1) =
      thinNextDensity (linDensity ρ₀ σ T t) (linGamma σ T (t + 1)) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hlam_t : 0 < linFugacity ρ₀ σ T t := linFugacity_pos hρ0 hρ1 hσ0 hσ1 hT (le_of_lt ht)
  have hlam_tp1 : 0 < linFugacity ρ₀ σ T (t + 1) :=
    linFugacity_pos hρ0 hρ1 hσ0 hσ1 hT (Nat.succ_le_of_lt ht)
  have hγ0 : 0 < linGamma σ T (t + 1) :=
    linGamma_pos hσ0 hσ1 hT (Nat.succ_pos t) (Nat.succ_le_of_lt ht)
  have hγ1 : linGamma σ T (t + 1) < 1 :=
    linGamma_lt_one hσ0 hσ1 hT (Nat.succ_pos t) (Nat.succ_le_of_lt ht)
  have hden : 0 < (T : ℝ) - (t : ℝ) * (1 - σ) := by
    have : (t : ℝ) < (T : ℝ) := Nat.cast_lt.2 ht
    nlinarith
  have hstep_lam : (1 - linGamma σ T (t + 1)) * linFugacity ρ₀ σ T t =
      linFugacity ρ₀ σ T (t + 1) := by
    unfold linGamma linFugacity
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    have hden' : (T : ℝ) - (t : ℝ) * (1 - σ) ≠ 0 := hden.ne'
    have hT' : (T : ℝ) ≠ 0 := hTpos.ne'
    rw [one_sub_div hden']
    field_simp [hden', hT']
    ring
  have hρt_lt1 : linDensity ρ₀ σ T t < 1 :=
    linDensity_lt_one hρ0 hρ1 hσ0 hσ1 hT (le_of_lt ht)
  have h1γρ : 0 < 1 - linGamma σ T (t + 1) * linDensity ρ₀ σ T t := by
    have hρt0 : 0 < linDensity ρ₀ σ T t := linDensity_pos hρ0 hρ1 hσ0 hσ1 hT (le_of_lt ht)
    nlinarith
  unfold thinNextDensity linDensity
  rw [← hstep_lam]
  set x := linFugacity ρ₀ σ T t
  set γ := linGamma σ T (t + 1)
  have h1 : 1 + x ≠ 0 := by linarith
  have h2 : 1 + (1 - γ) * x ≠ 0 := by rw [hstep_lam]; linarith
  have hden3 : 1 - γ * (x / (1 + x)) = (1 + (1 - γ) * x) / (1 + x) := by
    field_simp [h1]; ring
  rw [hden3]
  field_simp [h1, h2]

theorem linDensity_ge_sigma_mul {ρ₀ σ : ℝ} {T t : ℕ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht : t ≤ T) :
    σ * ρ₀ ≤ linDensity ρ₀ σ T t := by
  have hge := linFugacity_ge_sigma hρ0 hρ1 hσ0 hσ1 hT ht
  have hpos := linFugacity_pos hρ0 hρ1 hσ0 hσ1 hT ht
  have h1ρ : 0 < 1 - ρ₀ := sub_pos.2 hρ1
  unfold linDensity
  rw [le_div_iff₀ (by linarith)]
  have h1 : σ * ρ₀ ≤ (1 - ρ₀) * linFugacity ρ₀ σ T t := by
    unfold activity at hge
    have := mul_le_mul_of_nonneg_left hge h1ρ.le
    have hcancel : (1 - ρ₀) * (σ * (ρ₀ / (1 - ρ₀))) = σ * ρ₀ := by
      field_simp [h1ρ.ne']
    linarith
  have h2 : σ * ρ₀ * linFugacity ρ₀ σ T t ≤ ρ₀ * linFugacity ρ₀ σ T t :=
    mul_le_mul_of_nonneg_right (by nlinarith) hpos.le
  linarith

theorem linGamma_ratio_gt {ρ₀ σ : ℝ} {T t : ℕ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht : t < T) :
    ((1 - σ) / (T : ℝ)) * ρ₀ <
      linGamma σ T (t + 1) * linDensity ρ₀ σ T t /
        (1 - linGamma σ T (t + 1) * linDensity ρ₀ σ T t) := by
  have hTpos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have h1ρ : 0 < 1 - ρ₀ := sub_pos.2 hρ1
  have hlam_t : 0 < linFugacity ρ₀ σ T t := linFugacity_pos hρ0 hρ1 hσ0 hσ1 hT (le_of_lt ht)
  have hlam_le : linFugacity ρ₀ σ T t ≤ activity ρ₀ := linFugacity_le_init hρ0 hρ1 hσ1 hT
  have hγ0 : 0 < linGamma σ T (t + 1) :=
    linGamma_pos hσ0 hσ1 hT (Nat.succ_pos t) (Nat.succ_le_of_lt ht)
  have hγ1 : linGamma σ T (t + 1) < 1 :=
    linGamma_lt_one hσ0 hσ1 hT (Nat.succ_pos t) (Nat.succ_le_of_lt ht)
  have hden : 0 < (T : ℝ) - (t : ℝ) * (1 - σ) := by
    have : (t : ℝ) < (T : ℝ) := Nat.cast_lt.2 ht
    nlinarith
  have hγlam : linGamma σ T (t + 1) * linFugacity ρ₀ σ T t =
      ((1 - σ) / (T : ℝ)) * (ρ₀ / (1 - ρ₀)) := by
    unfold linGamma linFugacity activity
    simp only [Nat.add_sub_cancel]
    have hsub : 1 - (t : ℝ) / (T : ℝ) * (1 - σ) = ((T : ℝ) - (t : ℝ) * (1 - σ)) / (T : ℝ) := by
      field_simp [hTpos.ne']
    rw [hsub]
    have hden2 : (T : ℝ) - (1 - σ) * (t : ℝ) ≠ 0 := by linarith
    field_simp [hden.ne', hden2, hTpos.ne', h1ρ.ne']
  have hρt0 : 0 < linDensity ρ₀ σ T t := linDensity_pos hρ0 hρ1 hσ0 hσ1 hT (le_of_lt ht)
  have hρt1 : linDensity ρ₀ σ T t < 1 := linDensity_lt_one hρ0 hρ1 hσ0 hσ1 hT (le_of_lt ht)
  have h1γρ : 0 < 1 - linGamma σ T (t + 1) * linDensity ρ₀ σ T t := by nlinarith
  have hrewrite :
      linGamma σ T (t + 1) * linDensity ρ₀ σ T t /
        (1 - linGamma σ T (t + 1) * linDensity ρ₀ σ T t) =
      (linGamma σ T (t + 1) * linFugacity ρ₀ σ T t) /
        (1 + (1 - linGamma σ T (t + 1)) * linFugacity ρ₀ σ T t) := by
    unfold linDensity
    set x := linFugacity ρ₀ σ T t
    set γ := linGamma σ T (t + 1)
    have h1 : 1 + x ≠ 0 := by linarith
    have h2 : 1 + (1 - γ) * x ≠ 0 := by nlinarith
    have hden3 : 1 - γ * (x / (1 + x)) = (1 + (1 - γ) * x) / (1 + x) := by
      field_simp [h1]; ring
    rw [hden3]
    field_simp [h1, h2]
  rw [hrewrite, hγlam]
  have hden2 : 0 < 1 + (1 - linGamma σ T (t + 1)) * linFugacity ρ₀ σ T t := by nlinarith
  rw [lt_div_iff₀ hden2]
  have hlt1 : (1 - ρ₀) * (1 + (1 - linGamma σ T (t + 1)) * linFugacity ρ₀ σ T t) < 1 := by
    have hmul : (1 - ρ₀) * linFugacity ρ₀ σ T t ≤ ρ₀ := by
      unfold activity at hlam_le
      have := (le_div_iff₀ h1ρ).1 hlam_le
      linarith
    have hpos_prod : 0 < linGamma σ T (t + 1) * ((1 - ρ₀) * linFugacity ρ₀ σ T t) :=
      mul_pos hγ0 (mul_pos h1ρ hlam_t)
    nlinarith
  have hcoeff : 0 < ((1 - σ) / (T : ℝ)) * ρ₀ :=
    mul_pos (div_pos (sub_pos.2 hσ1) hTpos) hρ0
  have hgoal : ((1 - σ) / (T : ℝ)) * ρ₀ *
      ((1 - ρ₀) * (1 + (1 - linGamma σ T (t + 1)) * linFugacity ρ₀ σ T t)) <
      ((1 - σ) / (T : ℝ)) * ρ₀ * 1 :=
    mul_lt_mul_of_pos_left hlt1 hcoeff
  have hdiv : ((1 - σ) / (T : ℝ)) * (ρ₀ / (1 - ρ₀)) =
      ((1 - σ) / (T : ℝ)) * ρ₀ / (1 - ρ₀) := by ring
  rw [hdiv, lt_div_iff₀ h1ρ]
  linarith

theorem linNegLog_ge_sigma_mul {ρ₀ σ : ℝ} {T t : ℕ}
    (hρ0 : 0 < ρ₀) (hρ1 : ρ₀ < 1) (hσ0 : 0 < σ) (hσ1 : σ < 1) (hT : 1 ≤ T) (ht : t ≤ T) :
    σ * (- Real.log (1 - ρ₀)) ≤ - Real.log (1 - linDensity ρ₀ σ T t) := by
  have h1ρ : 0 < 1 - ρ₀ := sub_pos.2 hρ1
  have hact : 0 < activity ρ₀ := activity_pos hρ0 hρ1
  have hlam : 0 < linFugacity ρ₀ σ T t := linFugacity_pos hρ0 hρ1 hσ0 hσ1 hT ht
  have hge := linFugacity_ge_sigma hρ0 hρ1 hσ0 hσ1 hT ht
  have hlog_init : - Real.log (1 - ρ₀) = Real.log (1 + activity ρ₀) := by
    have heq : 1 + activity ρ₀ = (1 - ρ₀)⁻¹ := by
      unfold activity; field_simp [h1ρ.ne']; ring
    rw [heq, Real.log_inv]
  have hlog_t : - Real.log (1 - linDensity ρ₀ σ T t) = Real.log (1 + linFugacity ρ₀ σ T t) := by
    have heq : 1 - linDensity ρ₀ σ T t = (1 + linFugacity ρ₀ σ T t)⁻¹ := by
      unfold linDensity
      have h1 : 1 + linFugacity ρ₀ σ T t ≠ 0 := by linarith
      field_simp [h1]; ring
    rw [heq, Real.log_inv, neg_neg]
  rw [hlog_init, hlog_t]
  have hconc := strictConcaveOn_log_Ioi.concaveOn
  have h1 : (1 : ℝ) ∈ Set.Ioi (0 : ℝ) := by norm_num
  have h2 : (1 + activity ρ₀ : ℝ) ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.2 (by linarith)
  have hineq := hconc.2 h1 h2 (sub_nonneg.2 hσ1.le) hσ0.le (by ring : (1 - σ) + σ = 1)
  simp only [smul_eq_mul, Real.log_one, mul_zero, zero_add] at hineq
  have hcomb : (1 - σ) * 1 + σ * (1 + activity ρ₀) = 1 + σ * activity ρ₀ := by ring
  rw [hcomb] at hineq
  have hpos1 : 0 < 1 + σ * activity ρ₀ := by positivity
  exact hineq.trans (Real.log_le_log hpos1 (by linarith))

/-! ## Unified 1-Pass Finite-Tree Parameters, States, and Markov Transition Kernel -/

/-- Parameter package for a single 1-pass filtration-free finite-tree backward recursion
(Proposition 4.3, shared by both the global and local-degree regimes). -/
structure PassSpec (α : Type*) [DecidableEq α] where
  V₀ : Finset α
  Δ₀ : ℕ
  M₀ : ℕ
  s : ℕ
  T : ℕ
  k : ℕ → ℕ
  ρ₀ : ℝ
  q : ℝ
  β : ℝ
  c : ℝ
  σ : ℝ
  K_sr : ℝ
  d_sw : ℝ
  hρ0 : 0 < ρ₀
  hρ1 : ρ₀ < 1
  hq0 : 0 < q
  hq1 : q < 1
  hβ0 : 0 < β
  hβ1 : β < Real.exp (-1)
  hc0 : 0 < c
  hcβ : c < β
  hσ0 : 0 < σ
  hσ1 : σ < 1
  hσβ : σ * (Real.log (1 / β) - 1) = 1
  hK : 2 ≤ K_sr
  hd0 : 0 < d_sw
  hs1 : 1 ≤ s
  hT1 : 1 ≤ T
  hk_dec : ∀ i < s, k (i + 1) < k i
  hk_pos : 1 ≤ k s
  hks_floor : K_sr * (k s : ℝ) * q ≤ σ * ρ₀

/-- A state $\mathfrak{s} = (V', \mathcal{H}, \mathcal{G})$ in the finite Markov tree. -/
structure TreeState (α : Type*) where
  V : Finset α
  ℋ : Finset (Finset α)
  𝒢 : Finset (Finset α)

/-- State invariant preserved across all transitions of the finite Markov kernel. -/
def TreeState.Valid (P : PassSpec α) (st : TreeState α) : Prop :=
  st.V ⊆ P.V₀ ∧
  IsAntichainOn st.V st.ℋ ∧
  st.𝒢 ⊆ st.ℋ ∧
  (∀ E ∈ st.𝒢, E.card ≤ P.k 0) ∧
  maxDeg st.𝒢 ≤ P.Δ₀ ∧
  st.𝒢.card ≤ P.M₀

/-- Bucket index $\mathrm{bkt}(m) \in \{0, \dots, s\}$: returns the unique $i < s$ with
$k_{i+1} < m \le k_i$, or $s$ if $m \le k_s$ (or $m > k_0$). -/
noncomputable def bktIdx (P : PassSpec α) (m : ℕ) : ℕ :=
  open Classical in
  if h : ∃ i < P.s, P.k (i + 1) < m ∧ m ≤ P.k i then
    Nat.find h
  else P.s

/-- Edges of $\mathcal{G}$ in bucket $i$: $\mathcal{G}^{(i)} = \{E \in \mathcal{G} : \mathrm{bkt}(|E|) = i\}$. -/
noncomputable def bucketEdges (P : PassSpec α) (𝒢 : Finset (Finset α)) (i : ℕ) :
    Finset (Finset α) :=
  open Classical in
  𝒢.filter fun E => bktIdx P E.card = i

/-- Large (unresolved) edges $\mathcal{G}^{> k_s} = \{E \in \mathcal{G} : |E| > k_s\}$. -/
def largeEdges (P : PassSpec α) (𝒢 : Finset (Finset α)) : Finset (Finset α) :=
  𝒢.filter fun E => P.k P.s < E.card

/-- Outer-tree leaf list at step $t$ (density $\rho_{t+1}$) on $(V_A, \mathcal{H}_A)$
(empty outside valid inputs). -/
noncomputable def stepOuterLeaves (P : PassSpec α) (t : ℕ) (st : TreeState α) (A : Finset α) :
    List (OuterLeaf α) :=
  open Classical in
  if h : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t < P.T then
    (Classical.choice (exists_outer_tree
      (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A)
      (thinRemHyp_isAntichainOn h.1 h.2.1)
      (linDensity P.ρ₀ P.σ P.T (t + 1)) P.β
      (linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (Nat.succ_le_of_lt h.2.2))
      (linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (Nat.succ_le_of_lt h.2.2))
      P.hβ0 P.hβ1)).leaves
  else []

/-- Deterministic mid-step map $\phi^{\mathrm{mid}}_{\mathfrak{s}, A} : \mathcal{G} \to \mathcal{H}_A \cup \{\bot\}$
(Proposition 4.3, Step 2.1). -/
noncomputable def stepMidMap (P : PassSpec α) (t : ℕ) (st : TreeState α)
    (A E : Finset α) : Option (Finset α) :=
  open Classical in
  if ¬ Disjoint E (blockedSet st.V st.ℋ A) then none
  else
    let i := bktIdx P E.card
    if hi : i < P.s then
      let 𝒢i := bucketEdges P st.𝒢 i
      let ρ_t := linDensity P.ρ₀ P.σ P.T t
      let γ_tp1 := linGamma P.σ P.T (t + 1)
      if hF : ∃ F ∈ kAStar st.V st.ℋ 𝒢i A, F ⊆ E \ A then
        let F := hF.choose
        if P.k (i + 1) < F.card ∧
            ∃ I ∈ cCliff st.V st.ℋ 𝒢i (P.k (i + 1)) ρ_t γ_tp1 P.c A, I ⊆ F then
          none
        else some F
      else none
    else
      if hF : ∃ F ∈ thinRemHyp st.ℋ A, F ⊆ E \ A then some hF.choose else none

/-- Deterministic full-step map $\phi_{\mathfrak{s}, A, \ell} : \mathcal{G} \to \mathcal{H}_\ell \cup \{\bot\}$
(Proposition 4.3, Step 2.2). -/
noncomputable def stepLeafMap (P : PassSpec α) (t : ℕ) (st : TreeState α)
    (A : Finset α) (ℓ : OuterLeaf α) (E : Finset α) : Option (Finset α) :=
  open Classical in
  match stepMidMap P t st A E with
  | none => none
  | some F =>
    if ¬ Disjoint F ℓ.D then none
    else if hF' : ∃ F' ∈ ℓ.ℋ, F' ⊆ F \ ℓ.C then some hF'.choose else none

/-- Next state $\mathfrak{s}_{A, \ell} = (V_\ell, \mathcal{H}_\ell, \mathcal{G}_{A, \ell})$. -/
noncomputable def stepNextState (P : PassSpec α) (t : ℕ) (st : TreeState α)
    (A : Finset α) (ℓ : OuterLeaf α) : TreeState α :=
  open Classical in
  { V := ℓ.V
    ℋ := ℓ.ℋ
    𝒢 := st.𝒢.biUnion fun E =>
      match stepLeafMap P t st A ℓ E with
      | none => ∅
      | some F' => {F'} }

/-- Expected unresolved large-edge count $U_t(\mathfrak{s})$ defined by backward recursion on
$r = T - t$. -/
noncomputable def stepUnresolvedAux (P : PassSpec α) : ℕ → TreeState α → ℝ
  | 0, st => ((largeEdges P st.𝒢).card : ℝ)
  | r + 1, st =>
    let t := P.T - (r + 1)
    let ρ_t := linDensity P.ρ₀ P.σ P.T t
    let γ_tp1 := linGamma P.σ P.T (t + 1)
    ∑ A ∈ indepSets st.V st.ℋ,
      thinLaw st.V st.ℋ ρ_t γ_tp1 A *
        ((stepOuterLeaves P t st A).map fun ℓ =>
          ℓ.prob * stepUnresolvedAux P r (stepNextState P t st A ℓ)).sum

/-- Expected unresolved large-edge count $U_t(\mathfrak{s})$ at step $t \le T$. -/
noncomputable def stepUnresolved (P : PassSpec α) (t : ℕ) (st : TreeState α) : ℝ :=
  stepUnresolvedAux P (P.T - t) st

/-- Backward survival potential $\Phi_t(\mathfrak{s}, X)$ defined by backward recursion on
$r = T - t$. -/
noncomputable def stepSurvivalPotAux (P : PassSpec α) (w : ℕ → ℝ) :
    ℕ → TreeState α → Finset α → ℝ
  | 0, st, X => if X ∈ largeEdges P st.𝒢 then 1 else 0
  | r + 1, st, X =>
    let t := P.T - (r + 1)
    let ρ_t := linDensity P.ρ₀ P.σ P.T t
    let γ_tp1 := linGamma P.σ P.T (t + 1)
    ∑ A ∈ indepSets st.V st.ℋ,
      thinLaw st.V st.ℋ ρ_t γ_tp1 A *
        ((stepOuterLeaves P t st A).map fun ℓ =>
          match stepLeafMap P t st A ℓ X with
          | none => 0
          | some X' =>
            if X' ∈ largeEdges P (stepNextState P t st A ℓ).𝒢 then
              ℓ.prob *
                (if bktIdx P X'.card = bktIdx P X.card then Real.exp (w (bktIdx P X.card)) else 1) *
                stepSurvivalPotAux P w r (stepNextState P t st A ℓ) X'
            else 0).sum

/-- Backward survival potential $\Phi_t(\mathfrak{s}, X)$ at step $t \le T$. -/
noncomputable def stepSurvivalPot (P : PassSpec α) (w : ℕ → ℝ)
    (t : ℕ) (st : TreeState α) (X : Finset α) : ℝ :=
  stepSurvivalPotAux P w (P.T - t) st X

/-! ## Private Kernel Helpers, Invariants, and One-Step Cover Bound -/

private lemma k_anti_of_le (P : PassSpec α) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ P.s) :
    P.k j ≤ P.k i := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hij
  induction d with
  | zero => exact le_rfl
  | succ m ih =>
    have h1 := P.hk_dec (i + m) (by omega)
    have h2 := ih (by omega)
    have hidx : i + (m + 1) = (i + m) + 1 := by omega
    rw [hidx]
    omega

private lemma k_strictAnti_of_lt (P : PassSpec α) {i j : ℕ} (hij : i < j) (hj : j ≤ P.s) :
    P.k j < P.k i := by
  have h1 := P.hk_dec i (by omega)
  have h2 : P.k j ≤ P.k (i + 1) := k_anti_of_le P (Nat.succ_le_of_lt hij) hj
  omega

private lemma exists_bkt_aux {s : ℕ} {k : ℕ → ℕ} {m : ℕ}
    (hk_dec : ∀ i < s, k (i + 1) < k i) (hlo : k s < m) (hhi : m ≤ k 0) :
    ∃ i < s, k (i + 1) < m ∧ m ≤ k i := by
  induction s with
  | zero => omega
  | succ n ih =>
    by_cases hm : m ≤ k n
    · exact ⟨n, Nat.lt_succ_self n, hlo, hm⟩
    · have ⟨i, hi, h1, h2⟩ := ih (fun j hj => hk_dec j (Nat.lt_succ_of_lt hj)) (by omega)
      exact ⟨i, Nat.lt_succ_of_lt hi, h1, h2⟩

private lemma bktIdx_le (P : PassSpec α) (m : ℕ) : bktIdx P m ≤ P.s := by
  classical
  unfold bktIdx
  split_ifs with h
  · exact le_of_lt (Nat.find_spec h).1
  · exact le_rfl

private lemma bktIdx_spec (P : PassSpec α) {m : ℕ} (hlt : bktIdx P m < P.s) :
    P.k (bktIdx P m + 1) < m ∧ m ≤ P.k (bktIdx P m) := by
  classical
  unfold bktIdx at hlt ⊢
  split_ifs at hlt ⊢ with h
  · exact (Nat.find_spec h).2
  · exact absurd hlt (lt_irrefl _)

private lemma bktIdx_lt_iff (P : PassSpec α) {m : ℕ} (hm : m ≤ P.k 0) :
    bktIdx P m < P.s ↔ P.k P.s < m := by
  classical
  constructor
  · intro hlt
    have hsp := bktIdx_spec P hlt
    have hks : P.k P.s ≤ P.k (bktIdx P m + 1) := k_anti_of_le P (Nat.succ_le_of_lt hlt) le_rfl
    omega
  · intro hlo
    have hex : ∃ i < P.s, P.k (i + 1) < m ∧ m ≤ P.k i := exists_bkt_aux P.hk_dec hlo hm
    unfold bktIdx
    rw [dif_pos hex]
    exact (Nat.find_spec hex).1

private lemma bktIdx_anti (P : PassSpec α) {m₁ m₂ : ℕ} (hle : m₁ ≤ m₂) (hm₂ : m₂ ≤ P.k 0) :
    bktIdx P m₂ ≤ bktIdx P m₁ := by
  by_cases h1 : bktIdx P m₁ < P.s
  · have hks1 : P.k P.s < m₁ := (bktIdx_lt_iff P (hle.trans hm₂)).1 h1
    have h2 : bktIdx P m₂ < P.s := (bktIdx_lt_iff P hm₂).2 (by omega)
    by_contra hlt
    push Not at hlt
    have hsp1 := bktIdx_spec P h1
    have hsp2 := bktIdx_spec P h2
    have hk : P.k (bktIdx P m₂) ≤ P.k (bktIdx P m₁ + 1) :=
      k_anti_of_le P (Nat.succ_le_of_lt hlt) (le_of_lt h2)
    omega
  · have h1eq : bktIdx P m₁ = P.s := le_antisymm (bktIdx_le P m₁) (by omega)
    rw [h1eq]
    exact bktIdx_le P m₂

private lemma bktIdx_gt_of_le_next (P : PassSpec α) {m₁ m₂ : ℕ}
    (h2 : bktIdx P m₂ < P.s) (hle : m₁ ≤ P.k (bktIdx P m₂ + 1)) :
    bktIdx P m₂ < bktIdx P m₁ := by
  by_cases h1 : bktIdx P m₁ < P.s
  · by_contra hge
    push Not at hge
    have hsp1 := bktIdx_spec P h1
    have hk : P.k (bktIdx P m₂ + 1) ≤ P.k (bktIdx P m₁ + 1) :=
      k_anti_of_le P (Nat.succ_le_succ hge) (Nat.succ_le_of_lt h2)
    omega
  · have h1eq : bktIdx P m₁ = P.s := le_antisymm (bktIdx_le P m₁) (by omega)
    rw [h1eq]
    exact h2

private noncomputable def stepOuterTree (P : PassSpec α) (t : ℕ) (st : TreeState α) (A : Finset α)
    (h : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t < P.T) :
    OuterTreeResult (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A)
      (linDensity P.ρ₀ P.σ P.T (t + 1)) P.β :=
  Classical.choice (exists_outer_tree
    (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A)
    (thinRemHyp_isAntichainOn h.1 h.2.1)
    (linDensity P.ρ₀ P.σ P.T (t + 1)) P.β
    (linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (Nat.succ_le_of_lt h.2.2))
    (linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (Nat.succ_le_of_lt h.2.2))
    P.hβ0 P.hβ1)

private lemma stepOuterLeaves_eq (P : PassSpec α) (t : ℕ) (st : TreeState α) (A : Finset α)
    (h : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t < P.T) :
    stepOuterLeaves P t st A = (stepOuterTree P t st A h).leaves := by
  classical
  unfold stepOuterLeaves stepOuterTree
  rw [dif_pos h]

private lemma list_map_sum_le_sum {β : Type*} (L : List β) (f g : β → ℝ)
    (h : ∀ x ∈ L, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a (List.mem_cons_self ..))
      (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

private lemma list_map_sum_add {β : Type*} (L : List β) (f g : β → ℝ) :
    (L.map fun x => f x + g x).sum = (L.map f).sum + (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_mul_left_sum {β : Type*} (L : List β) (c : ℝ) (f : β → ℝ) :
    (L.map fun x => c * f x).sum = c * (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma list_map_sum_const_mul {β : Type*} (L : List β) (c : ℝ) (f : β → ℝ) :
    (L.map fun x => f x * c).sum = (L.map f).sum * c := by
  induction L with
  | nil => simp
  | cons a tl ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma stepMidMap_spec (P : PassSpec α) (t : ℕ) (st : TreeState α) (A E F : Finset α)
    (h : stepMidMap P t st A E = some F) :
    Disjoint E (blockedSet st.V st.ℋ A) ∧ F ∈ thinRemHyp st.ℋ A ∧ F ⊆ E \ A := by
  classical
  unfold stepMidMap at h
  by_cases hdisj : Disjoint E (blockedSet st.V st.ℋ A)
  · rw [if_neg (not_not.2 hdisj)] at h
    dsimp only at h
    by_cases hi : bktIdx P E.card < P.s
    · rw [dif_pos hi] at h
      by_cases hF : ∃ F ∈ kAStar st.V st.ℋ (bucketEdges P st.𝒢 (bktIdx P E.card)) A, F ⊆ E \ A
      · rw [dif_pos hF] at h
        by_cases hcl : P.k (bktIdx P E.card + 1) < hF.choose.card ∧
            ∃ I ∈ cCliff st.V st.ℋ (bucketEdges P st.𝒢 (bktIdx P E.card))
              (P.k (bktIdx P E.card + 1)) (linDensity P.ρ₀ P.σ P.T t)
              (linGamma P.σ P.T (t + 1)) P.c A, I ⊆ hF.choose
        · rw [if_pos hcl] at h; cases h
        · rw [if_neg hcl] at h
          cases h
          exact ⟨hdisj, (Finset.mem_filter.1 hF.choose_spec.1).1, hF.choose_spec.2⟩
      · rw [dif_neg hF] at h; cases h
    · rw [dif_neg hi] at h
      by_cases hF2 : ∃ F ∈ thinRemHyp st.ℋ A, F ⊆ E \ A
      · rw [dif_pos hF2] at h
        cases h
        exact ⟨hdisj, hF2.choose_spec.1, hF2.choose_spec.2⟩
      · rw [dif_neg hF2] at h; cases h
  · rw [if_pos hdisj] at h; cases h

private lemma stepLeafMap_spec (P : PassSpec α) (t : ℕ) (st : TreeState α)
    (A : Finset α) (ℓ : OuterLeaf α) (E F' : Finset α)
    (h : stepLeafMap P t st A ℓ E = some F') :
    ∃ F, stepMidMap P t st A E = some F ∧ Disjoint F ℓ.D ∧ F' ∈ ℓ.ℋ ∧ F' ⊆ F \ ℓ.C := by
  classical
  unfold stepLeafMap at h
  cases hmid : stepMidMap P t st A E with
  | none => simp [hmid] at h
  | some F =>
    simp only [hmid] at h
    by_cases hD : Disjoint F ℓ.D
    · rw [if_neg (not_not.2 hD)] at h
      by_cases hF' : ∃ F' ∈ ℓ.ℋ, F' ⊆ F \ ℓ.C
      · rw [dif_pos hF'] at h
        cases h
        exact ⟨F, rfl, hD, hF'.choose_spec.1, hF'.choose_spec.2⟩
      · rw [dif_neg hF'] at h; cases h
    · rw [if_pos hD] at h; cases h

private lemma stepLeafMap_subset (P : PassSpec α) (t : ℕ) (st : TreeState α)
    (A : Finset α) (ℓ : OuterLeaf α) (E F' : Finset α)
    (h : stepLeafMap P t st A ℓ E = some F') : F' ⊆ E := by
  rcases stepLeafMap_spec P t st A ℓ E F' h with ⟨F, hmid, _, _, hF'sub⟩
  have hFsub := (stepMidMap_spec P t st A E F hmid).2.2
  exact hF'sub.trans (Finset.sdiff_subset.trans (hFsub.trans Finset.sdiff_subset))

private lemma stepNextState_valid (P : PassSpec α) {t : ℕ} (ht : t < P.T)
    {st : TreeState α} (hst : st.Valid P) {A : Finset α} (hA : A ∈ indepSets st.V st.ℋ)
    {ℓ : OuterLeaf α} (hℓ : ℓ ∈ stepOuterLeaves P t st A) :
    (stepNextState P t st A ℓ).Valid P := by
  classical
  have hvalid : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t < P.T := ⟨hst.2.1, hA, ht⟩
  rw [stepOuterLeaves_eq P t st A hvalid] at hℓ
  have hinv := (stepOuterTree P t st A hvalid).leaf_inv ℓ hℓ
  set st' := stepNextState P t st A ℓ
  have hmem_pre : ∀ F' ∈ st'.𝒢, ∃ E ∈ st.𝒢, stepLeafMap P t st A ℓ E = some F' := by
    intro F' hF'
    rcases Finset.mem_biUnion.1 hF' with ⟨E, hE, hmem⟩
    cases hmap : stepLeafMap P t st A ℓ E with
    | none => simp [hmap] at hmem
    | some G =>
      simp only [hmap, Finset.mem_singleton] at hmem
      exact ⟨E, hE, hmem ▸ hmap⟩
  let pre : Finset α → Finset α := fun F' =>
    if h : F' ∈ st'.𝒢 then (hmem_pre F' h).choose else ∅
  have hpre_mem : ∀ F' ∈ st'.𝒢, pre F' ∈ st.𝒢 := by
    intro F' hF'
    simpa [pre, hF'] using (hmem_pre F' hF').choose_spec.1
  have hpre_map : ∀ F' ∈ st'.𝒢, stepLeafMap P t st A ℓ (pre F') = some F' := by
    intro F' hF'
    simpa [pre, hF'] using (hmem_pre F' hF').choose_spec.2
  have hpre_inj : Set.InjOn pre st'.𝒢 := by
    intro F₁ hF₁ F₂ hF₂ heq
    have h1 := hpre_map F₁ hF₁
    have h2 := hpre_map F₂ hF₂
    rw [heq] at h1
    exact Option.some.inj (h1.symm.trans h2)
  refine ⟨?_, hinv.1, ?_, ?_, ?_, ?_⟩
  · exact hinv.2.1.trans ((thinRemVerts_subset st.V st.ℋ A).trans hst.1)
  · intro F' hF'
    rcases hmem_pre F' hF' with ⟨E, _, hmap⟩
    exact (stepLeafMap_spec P t st A ℓ E F' hmap).choose_spec.2.2.1
  · intro F' hF'
    rcases hmem_pre F' hF' with ⟨E, hE, hmap⟩
    exact (Finset.card_le_card (stepLeafMap_subset P t st A ℓ E F' hmap)).trans (hst.2.2.2.1 E hE)
  · exact (shrinking_map_maxDeg_le pre hpre_mem
      (fun F' hF' => stepLeafMap_subset P t st A ℓ (pre F') F' (hpre_map F' hF'))
      hpre_inj).trans hst.2.2.2.2.1
  · exact (shrinking_map_card_le pre hpre_mem hpre_inj).trans hst.2.2.2.2.2

private lemma exists_thinRemHyp_of_disj {V : Finset α} {ℋ : Finset (Finset α)} {A E : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hA : A ∈ indepSets V ℋ)
    (hE : E ∈ ℋ) (hdisj : Disjoint (E \ A) (blockedSet V ℋ A)) :
    ∃ F ∈ thinRemHyp ℋ A, F ⊆ E \ A := by
  have hmem : E \ A ∈ ℋ.image (· \ A) := Finset.mem_image.2 ⟨E, hE, rfl⟩
  rcases exists_mem_minFamily_subset hmem with ⟨F, hFmin, hFsub⟩
  refine ⟨F, Finset.mem_filter.2 ⟨hFmin, ?_⟩, hFsub⟩
  rcases Finset.mem_image.1 (minFamily_subset _ hFmin) with ⟨E', hE', hE'eq⟩
  have hE'notA : ¬ E' ⊆ A := (mem_indepSets.1 hA).2 E' hE'
  have hFne : F.Nonempty := by
    rw [← hE'eq, Finset.sdiff_nonempty]
    exact hE'notA
  by_contra hlt2
  have hcard1 : F.card = 1 := by
    have := Finset.card_pos.2 hFne
    omega
  rcases Finset.card_eq_one.1 hcard1 with ⟨u, hu⟩
  have huF : u ∈ F := by rw [hu]; exact Finset.mem_singleton_self u
  have huEA : u ∈ E \ A := hFsub huF
  have huV : u ∈ V := (hℋ.1 E hE).2 (Finset.mem_sdiff.1 huEA).1
  have huA : u ∉ A := (Finset.mem_sdiff.1 huEA).2
  have hE'sub : E' ⊆ insert u A := by
    intro x hx
    by_cases hxA : x ∈ A
    · exact Finset.mem_insert_of_mem hxA
    · have hxF : x ∈ F := hE'eq ▸ Finset.mem_sdiff.2 ⟨hx, hxA⟩
      rw [hu, Finset.mem_singleton] at hxF
      exact hxF ▸ Finset.mem_insert_self u A
  have hnotInd : insert u A ∉ indepSets V ℋ := fun hind =>
    (mem_indepSets.1 hind).2 E' hE' hE'sub
  have hublk : u ∈ blockedSet V ℋ A :=
    Finset.mem_filter.2 ⟨Finset.mem_sdiff.2 ⟨huV, huA⟩, hnotInd⟩
  exact Finset.disjoint_left.1 hdisj huEA hublk

private lemma coverWeight_singletons {q : ℝ} (S : Finset α) :
    coverWeight q (S.image fun v => ({v} : Finset α)) = q * (S.card : ℝ) := by
  unfold coverWeight
  rw [Finset.sum_image (by intro a _ b _ h; exact Finset.singleton_injective h)]
  simp only [Finset.card_singleton, pow_one, Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma coverWeight_biUnion_le {ι : Type*} [DecidableEq ι] {q : ℝ} (hq : 0 ≤ q)
    (s : Finset ι) (f : ι → Finset (Finset α)) :
    coverWeight q (s.biUnion f) ≤ ∑ i ∈ s, coverWeight q (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [coverWeight_empty]
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (coverWeight_union_le hq _ _).trans (add_le_add_right ih _)

private lemma minCoverWeight_step_le (P : PassSpec α) {t : ℕ} (ht : t < P.T)
    {st : TreeState α} (hst : st.Valid P) {A : Finset α} (hA : A ∈ indepSets st.V st.ℋ)
    {ℓ : OuterLeaf α} (hℓ : ℓ ∈ stepOuterLeaves P t st A) :
    minCoverWeight st.V st.𝒢 P.q ≤
      P.q * ((blockedSet st.V st.ℋ A).card : ℝ) +
      (∑ i ∈ Finset.range P.s,
        coverWeight P.q
          (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1))
            (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) P.c A)) +
      P.q * (ℓ.D.card : ℝ) +
      minCoverWeight (stepNextState P t st A ℓ).V (stepNextState P t st A ℓ).𝒢 P.q := by
  classical
  have hvalid : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t < P.T := ⟨hst.2.1, hA, ht⟩
  have hℓ' : ℓ ∈ (stepOuterTree P t st A hvalid).leaves := by
    rwa [stepOuterLeaves_eq P t st A hvalid] at hℓ
  have hst' := stepNextState_valid P ht hst hA hℓ
  set st' := stepNextState P t st A ℓ
  set ρ_t := linDensity P.ρ₀ P.σ P.T t
  set γ_tp1 := linGamma P.σ P.T (t + 1)
  have h𝒢hyp : IsHypergraphOn st.V st.𝒢 := isHypergraphOn_subset hst.2.2.1 hst.2.1.1
  have h𝒢'hyp : IsHypergraphOn st'.V st'.𝒢 := isHypergraphOn_subset hst'.2.2.1 hst'.2.1.1
  rcases exists_minCoverWeight P.q h𝒢'hyp with ⟨𝒞', _, h𝒞'cov, h𝒞'eq⟩
  let 𝒞_S : Finset (Finset α) := (blockedSet st.V st.ℋ A).image fun v => {v}
  let 𝒞_cl : Finset (Finset α) := (Finset.range P.s).biUnion fun i =>
    cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A
  let 𝒞_D : Finset (Finset α) := ℓ.D.image fun v => {v}
  let 𝒞_all : Finset (Finset α) := 𝒞_S ∪ 𝒞_cl ∪ 𝒞_D ∪ 𝒞'
  have hcov : IsCover 𝒞_all st.𝒢 := by
    intro E hE
    by_cases hdisjS : Disjoint E (blockedSet st.V st.ℋ A)
    · -- First check if stepMidMap returns some F
      have hmid_or_cl :
          (∃ C ∈ 𝒞_cl, C.Nonempty ∧ C ⊆ E) ∨
          ∃ F, stepMidMap P t st A E = some F := by
        unfold stepMidMap
        rw [if_neg (not_not.2 hdisjS)]
        dsimp only
        by_cases hi : bktIdx P E.card < P.s
        · rw [dif_pos hi]
          have hE_bkt : E ∈ bucketEdges P st.𝒢 (bktIdx P E.card) :=
            Finset.mem_filter.2 ⟨hE, rfl⟩
          have hEA_mem : E \ A ∈ ((bucketEdges P st.𝒢 (bktIdx P E.card)).image (· \ A)).filter
              (fun G => Disjoint G (blockedSet st.V st.ℋ A)) :=
            Finset.mem_filter.2 ⟨Finset.mem_image.2 ⟨E, hE_bkt, rfl⟩,
              Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjS⟩
          rcases exists_mem_minFamily_subset hEA_mem with ⟨G, hGmin, hGsub⟩
          have hGspec := Finset.mem_filter.1 (minFamily_subset _ hGmin)
          rcases Finset.mem_image.1 hGspec.1 with ⟨E', hE'bkt, rfl⟩
          have hE'ℋ : E' ∈ st.ℋ := hst.2.2.1 (Finset.mem_filter.1 hE'bkt).1
          rcases exists_thinRemHyp_of_disj hst.2.1 hA hE'ℋ hGspec.2 with ⟨F₀, hF₀ℋ, hF₀sub⟩
          have hF₀kA : F₀ ∈ kAStar st.V st.ℋ (bucketEdges P st.𝒢 (bktIdx P E.card)) A :=
            Finset.mem_filter.2 ⟨hF₀ℋ, E' \ A, hGmin, hF₀sub⟩
          have hFex : ∃ F ∈ kAStar st.V st.ℋ (bucketEdges P st.𝒢 (bktIdx P E.card)) A, F ⊆ E \ A :=
            ⟨F₀, hF₀kA, hF₀sub.trans hGsub⟩
          rw [dif_pos hFex]
          set F := hFex.choose
          by_cases hcl : P.k (bktIdx P E.card + 1) < F.card ∧
              ∃ I ∈ cCliff st.V st.ℋ (bucketEdges P st.𝒢 (bktIdx P E.card))
                (P.k (bktIdx P E.card + 1)) ρ_t γ_tp1 P.c A, I ⊆ F
          · left
            rcases hcl.2 with ⟨I, hI, hIF⟩
            have hIcard : P.k (bktIdx P E.card + 1) < I.card := (Finset.mem_filter.1 hI).2.1
            have hks : 1 ≤ P.k (bktIdx P E.card + 1) :=
              P.hk_pos.trans (k_anti_of_le P (Nat.succ_le_of_lt hi) le_rfl)
            exact ⟨I, Finset.mem_biUnion.2 ⟨bktIdx P E.card, Finset.mem_range.2 hi, hI⟩,
              Finset.card_pos.1 (by omega), hIF.trans (hFex.choose_spec.2.trans Finset.sdiff_subset)⟩
          · right
            refine ⟨F, ?_⟩
            rw [if_neg hcl]
        · rw [dif_neg hi]
          have hEℋ : E ∈ st.ℋ := hst.2.2.1 hE
          have hFex : ∃ F ∈ thinRemHyp st.ℋ A, F ⊆ E \ A :=
            exists_thinRemHyp_of_disj hst.2.1 hA hEℋ
              (Finset.disjoint_of_subset_left Finset.sdiff_subset hdisjS)
          right
          exact ⟨hFex.choose, dif_pos hFex⟩
      rcases hmid_or_cl with ⟨C, hC, hCne, hCE⟩ | ⟨F, hmid⟩
      · exact ⟨C, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hC)),
          hCne, hCE⟩
      · have hFspec := stepMidMap_spec P t st A E F hmid
        by_cases hdisjD : Disjoint F ℓ.D
        · have hdesc := (stepOuterTree P t st A hvalid).edge_descends ℓ hℓ' F hFspec.2.1 hdisjD
          have hleaf : stepLeafMap P t st A ℓ E = some hdesc.choose := by
            unfold stepLeafMap
            simp only [hmid, not_not.2 hdisjD, ↓reduceIte, hdesc, ↓reduceDIte]
          have hF'mem : hdesc.choose ∈ st'.𝒢 := by
            refine Finset.mem_biUnion.2 ⟨E, hE, ?_⟩
            simp [hleaf]
          rcases h𝒞'cov hdesc.choose hF'mem with ⟨C, hC, hCne, hCF'⟩
          exact ⟨C, Finset.mem_union_right _ hC, hCne,
            hCF'.trans (stepLeafMap_subset P t st A ℓ E hdesc.choose hleaf)⟩
        · rw [Finset.not_disjoint_iff] at hdisjD
          rcases hdisjD with ⟨v, hvF, hvD⟩
          exact ⟨{v}, Finset.mem_union_left _ (Finset.mem_union_right _
              (Finset.mem_image.2 ⟨v, hvD, rfl⟩)),
            Finset.singleton_nonempty v,
            Finset.singleton_subset_iff.2 (Finset.sdiff_subset (hFspec.2.2 hvF))⟩
    · rw [Finset.not_disjoint_iff] at hdisjS
      rcases hdisjS with ⟨v, hvE, hvS⟩
      exact ⟨{v}, Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.2 ⟨v, hvS, rfl⟩))),
        Finset.singleton_nonempty v, Finset.singleton_subset_iff.2 hvE⟩
  calc minCoverWeight st.V st.𝒢 P.q
      ≤ coverWeight P.q 𝒞_all := minCoverWeight_le_coverWeight h𝒢hyp P.hq0.le hcov
    _ ≤ coverWeight P.q 𝒞_S + coverWeight P.q 𝒞_cl + coverWeight P.q 𝒞_D + coverWeight P.q 𝒞' := by
        have h1 := coverWeight_union_le P.hq0.le (𝒞_S ∪ 𝒞_cl ∪ 𝒞_D) 𝒞'
        have h2 := coverWeight_union_le P.hq0.le (𝒞_S ∪ 𝒞_cl) 𝒞_D
        have h3 := coverWeight_union_le P.hq0.le 𝒞_S 𝒞_cl
        linarith
    _ ≤ P.q * ((blockedSet st.V st.ℋ A).card : ℝ) +
        (∑ i ∈ Finset.range P.s,
          coverWeight P.q
            (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)) +
        P.q * (ℓ.D.card : ℝ) +
        minCoverWeight st'.V st'.𝒢 P.q := by
        rw [coverWeight_singletons, coverWeight_singletons, h𝒞'eq]
        have hcl_le := coverWeight_biUnion_le P.hq0.le (Finset.range P.s) (fun i =>
          cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)
        linarith

/-! ## Generic Step 3 (Cover-Cost Backward Induction) and Step 4 (Survival Potential) -/

/-- Generic Step 3 (Proposition 4.3): given a per-step switching bound
$\sum_{i < s} \mathbb{E}[w_q(\mathcal{C}_{\mathrm{cliff}}^{(i)}(A))] \le \frac{d_{\mathrm{sw}}}{T} q B_{\rho_t}(\mathcal{H})$,
backward induction from $t = T$ down to $t = 0$ yields
$$\tau_q(\mathcal{G}) \le M(K_{\mathrm{sr}}) q (1 + d_{\mathrm{sw}})(B_{\rho_0}(\mathcal{H}) + \widetilde{D}(\mathcal{H}, \rho_0)) + q U_0(\mathfrak{s}).$$ -/
theorem cover_cost_backward_ind
    (P : PassSpec α)
    (hsw : ∀ t < P.T, ∀ st : TreeState α, st.Valid P →
      ∑ i ∈ Finset.range P.s,
        ∑ A ∈ indepSets st.V st.ℋ,
          thinLaw st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) A *
            coverWeight P.q
              (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1))
                (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) P.c A) ≤
        (P.d_sw / (P.T : ℝ)) * P.q *
          expectedBlocked st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t))
    {st : TreeState α} (hst : st.Valid P) :
    minCoverWeight st.V st.𝒢 P.q ≤
      smallEdgeMult P.K_sr * P.q *
        ((1 + P.d_sw) * (expectedBlocked st.V st.ℋ P.ρ₀ + hcSlack st.V st.ℋ P.ρ₀)) +
      P.q * stepUnresolved P 0 st := by
  let α_w : ℕ → ℝ := fun t => 1 + P.d_sw * ((P.T - t : ℕ) : ℝ) / (P.T : ℝ)
  let μ_D : ℝ := (1 + P.d_sw) / (- Real.log (1 - P.ρ₀))
  have hlog0_pos : 0 < - Real.log (1 - P.ρ₀) := by
    have := Real.log_neg (sub_pos.2 P.hρ1) (by linarith [P.hρ0] : 1 - P.ρ₀ < 1)
    linarith
  have hμD_pos : 0 < μ_D := div_pos (by linarith [P.hd0]) hlog0_pos
  have hM_gt1 : 1 < smallEdgeMult P.K_sr := smallEdgeMult_gt_one P.hK
  have hM_pos : 0 < smallEdgeMult P.K_sr := by linarith
  have hT_pos : (0 : ℝ) < (P.T : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one P.hT1)
  have hβlog_pos : 0 < Real.log (1 / P.β) - 1 := by
    have : 0 < P.σ * (Real.log (1 / P.β) - 1) := by rw [P.hσβ]; norm_num
    nlinarith [P.hσ0]
  have hind : ∀ r ≤ P.T, ∀ st : TreeState α, st.Valid P →
      minCoverWeight st.V st.𝒢 P.q ≤
        smallEdgeMult P.K_sr * P.q *
          (α_w (P.T - r) * expectedBlocked st.V st.ℋ (linDensity P.ρ₀ P.σ P.T (P.T - r)) +
            μ_D * hcUnnormSlack st.V st.ℋ (linDensity P.ρ₀ P.σ P.T (P.T - r))) +
        P.q * stepUnresolvedAux P r st := by
    intro r
    induction r with
    | zero =>
      intro _ st hst
      simp only [Nat.sub_zero, stepUnresolvedAux]
      have hαT : α_w P.T = 1 := by simp [α_w]
      rw [hαT, one_mul]
      set ρ_T := linDensity P.ρ₀ P.σ P.T P.T
      have hρT0 : 0 < ρ_T := linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 le_rfl
      have hρT1 : ρ_T < 1 := linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 le_rfl
      have hlogT_pos : 0 < - Real.log (1 - ρ_T) := by
        have := Real.log_neg (sub_pos.2 hρT1) (by linarith : 1 - ρ_T < 1)
        linarith
      let 𝒢_sm := st.𝒢.filter fun E => E.card ≤ P.k P.s
      let 𝒢_lg := largeEdges P st.𝒢
      have hsplit : st.𝒢 = 𝒢_sm ∪ 𝒢_lg := by
        ext E
        simp only [𝒢_sm, 𝒢_lg, largeEdges, Finset.mem_union, Finset.mem_filter]
        constructor
        · intro hE
          rcases le_or_gt E.card (P.k P.s) with hle | hgt
          · exact Or.inl ⟨hE, hle⟩
          · exact Or.inr ⟨hE, hgt⟩
        · rintro (⟨hE, _⟩ | ⟨hE, _⟩) <;> exact hE
      have h𝒢sm_hyp : IsHypergraphOn st.V 𝒢_sm :=
        isHypergraphOn_subset (Finset.filter_subset _ _) (isHypergraphOn_subset hst.2.2.1 hst.2.1.1)
      have h𝒢lg_hyp : IsHypergraphOn st.V 𝒢_lg :=
        isHypergraphOn_subset (Finset.filter_subset _ _) (isHypergraphOn_subset hst.2.2.1 hst.2.1.1)
      have hunion_le : minCoverWeight st.V st.𝒢 P.q ≤
          minCoverWeight st.V 𝒢_sm P.q + minCoverWeight st.V 𝒢_lg P.q := by
        rw [hsplit]
        exact minCoverWeight_union_le h𝒢sm_hyp h𝒢lg_hyp P.hq0.le
      have hlg_le : minCoverWeight st.V 𝒢_lg P.q ≤ P.q * (𝒢_lg.card : ℝ) := by
        calc minCoverWeight st.V 𝒢_lg P.q
            ≤ coverWeight P.q 𝒢_lg :=
              minCoverWeight_le_coverWeight h𝒢lg_hyp P.hq0.le (isCover_self h𝒢lg_hyp)
          _ = ∑ E ∈ 𝒢_lg, P.q ^ E.card := rfl
          _ ≤ ∑ _E ∈ 𝒢_lg, P.q := by
              refine Finset.sum_le_sum fun E hE => ?_
              have hEne : 1 ≤ E.card := Finset.card_pos.2 (h𝒢lg_hyp E hE).1
              calc P.q ^ E.card ≤ P.q ^ 1 := pow_le_pow_of_le_one P.hq0.le P.hq1.le hEne
                _ = P.q := pow_one P.q
          _ = P.q * (𝒢_lg.card : ℝ) := by
              simp [Finset.sum_const, nsmul_eq_mul, mul_comm]
      have hsm_le : minCoverWeight st.V 𝒢_sm P.q ≤
          smallEdgeMult P.K_sr * P.q *
            (expectedBlocked st.V st.ℋ ρ_T + μ_D * hcUnnormSlack st.V st.ℋ ρ_T) := by
        have hgap : P.K_sr * (P.k P.s : ℝ) * P.q ≤ ρ_T :=
          P.hks_floor.trans (linDensity_ge_sigma_mul P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 le_rfl)
        have h1 := smallEdge_mult_bound h𝒢sm_hyp P.hk_pos
          (fun E hE => (Finset.mem_filter.1 hE).2) P.hq0 P.hK hρT0 hρT1 hgap
        have h2 : negLogIndep st.V 𝒢_sm ρ_T ≤ negLogIndep st.V st.ℋ ρ_T :=
          negLogIndep_mono_hypergraph hst.2.1.1
            ((Finset.filter_subset _ _).trans hst.2.2.1) hρT0 hρT1
        have h3 : negLogIndep st.V st.ℋ ρ_T / (- Real.log (1 - ρ_T)) ≤
            expectedBlocked st.V st.ℋ ρ_T := by
          rw [div_le_iff₀ hlogT_pos]
          have := negLogIndep_le_neg_log_one_sub_mul_expectedBlocked hst.2.1.1 hρT0 hρT1
          linarith
        have h4 : negLogIndep st.V 𝒢_sm ρ_T / (- Real.log (1 - ρ_T)) ≤
            expectedBlocked st.V st.ℋ ρ_T :=
          (div_le_div_of_nonneg_right h2 hlogT_pos.le).trans h3
        have hD_nn : 0 ≤ μ_D * hcUnnormSlack st.V st.ℋ ρ_T :=
          mul_nonneg hμD_pos.le (hcUnnormSlack_nonneg hst.2.1.1 hρT0 hρT1)
        have hMq_pos : 0 ≤ smallEdgeMult P.K_sr * P.q := mul_nonneg hM_pos.le P.hq0.le
        exact h1.trans (mul_le_mul_of_nonneg_left (by linarith) hMq_pos)
      linarith
    | succ r ih =>
      intro hr st hst
      set t := P.T - (r + 1)
      have ht_lt : t < P.T := by omega
      have htp1 : t + 1 = P.T - r := by omega
      have hr_le : r ≤ P.T := by omega
      set ρ_t := linDensity P.ρ₀ P.σ P.T t
      set ρ_tp1 := linDensity P.ρ₀ P.σ P.T (t + 1)
      set γ_tp1 := linGamma P.σ P.T (t + 1)
      have hρt0 : 0 < ρ_t := linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht_lt)
      have hρt1 : ρ_t < 1 := linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht_lt)
      have hρtp10 : 0 < ρ_tp1 :=
        linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (Nat.succ_le_of_lt ht_lt)
      have hρtp11 : ρ_tp1 < 1 :=
        linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (Nat.succ_le_of_lt ht_lt)
      have hγ0 : 0 < γ_tp1 :=
        linGamma_pos P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t) (Nat.succ_le_of_lt ht_lt)
      have hγ1 : γ_tp1 < 1 :=
        linGamma_lt_one P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t) (Nat.succ_le_of_lt ht_lt)
      have hρ_step : ρ_tp1 = thinNextDensity ρ_t γ_tp1 :=
        linDensity_step P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 ht_lt
      have hα_ge1 : 1 ≤ α_w (t + 1) := by
        dsimp only [α_w]
        have : 0 ≤ P.d_sw * ((P.T - (t + 1) : ℕ) : ℝ) / (P.T : ℝ) :=
          div_nonneg (mul_nonneg P.hd0.le (Nat.cast_nonneg _)) hT_pos.le
        linarith
      have hα_le : α_w (t + 1) ≤ 1 + P.d_sw := by
        dsimp only [α_w]
        have hle : ((P.T - (t + 1) : ℕ) : ℝ) / (P.T : ℝ) ≤ 1 :=
          (div_le_one hT_pos).2 (Nat.cast_le.2 (Nat.sub_le _ _))
        have hmul : P.d_sw * (((P.T - (t + 1) : ℕ) : ℝ) / (P.T : ℝ)) ≤ P.d_sw * 1 :=
          mul_le_mul_of_nonneg_left hle P.hd0.le
        have heq : P.d_sw * ((P.T - (t + 1) : ℕ) : ℝ) / (P.T : ℝ) =
            P.d_sw * (((P.T - (t + 1) : ℕ) : ℝ) / (P.T : ℝ)) := by ring
        linarith
      have hα_step : α_w (t + 1) + P.d_sw / (P.T : ℝ) = α_w t := by
        dsimp only [α_w]
        have hsub : ((P.T - t : ℕ) : ℝ) = ((P.T - (t + 1) : ℕ) : ℝ) + 1 := by
          exact_mod_cast (show P.T - t = P.T - (t + 1) + 1 by omega)
        rw [hsub]
        field_simp [hT_pos.ne']
        ring
      have hμ_cond : α_w (t + 1) / (Real.log (1 / P.β) - 1) ≤ μ_D * (- Real.log (1 - ρ_tp1)) := by
        have h1 : P.σ * (- Real.log (1 - P.ρ₀)) ≤ - Real.log (1 - ρ_tp1) :=
          linNegLog_ge_sigma_mul P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (Nat.succ_le_of_lt ht_lt)
        have h2 : μ_D * (P.σ * (- Real.log (1 - P.ρ₀))) = (1 + P.d_sw) * P.σ := by
          dsimp only [μ_D]
          rw [mul_comm P.σ, ← mul_assoc, div_mul_cancel₀ _ hlog0_pos.ne']
        have h3 : (1 + P.d_sw) * P.σ = (1 + P.d_sw) / (Real.log (1 / P.β) - 1) := by
          rw [eq_div_iff hβlog_pos.ne', mul_assoc, P.hσβ, mul_one]
        calc α_w (t + 1) / (Real.log (1 / P.β) - 1)
            ≤ (1 + P.d_sw) / (Real.log (1 / P.β) - 1) :=
              div_le_div_of_nonneg_right hα_le hβlog_pos.le
          _ = μ_D * (P.σ * (- Real.log (1 - P.ρ₀))) := by rw [← h3, ← h2]
          _ ≤ μ_D * (- Real.log (1 - ρ_tp1)) := mul_le_mul_of_nonneg_left h1 hμD_pos.le
      -- Per-A averaged bound over outer-tree leaves
      have hperA : ∀ A ∈ indepSets st.V st.ℋ,
          minCoverWeight st.V st.𝒢 P.q ≤
            P.q * ((blockedSet st.V st.ℋ A).card : ℝ) +
            (∑ i ∈ Finset.range P.s,
              coverWeight P.q
                (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)) +
            smallEdgeMult P.K_sr * P.q *
              (α_w (t + 1) * expectedBlocked (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1 +
                μ_D * hcUnnormSlack (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1) +
            P.q * ((stepOuterLeaves P t st A).map fun ℓ =>
              ℓ.prob * stepUnresolvedAux P r (stepNextState P t st A ℓ)).sum := by
        intro A hA
        have hvalid : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t < P.T :=
          ⟨hst.2.1, hA, ht_lt⟩
        set Ttree := stepOuterTree P t st A hvalid
        have hL_eq : stepOuterLeaves P t st A = Ttree.leaves :=
          stepOuterLeaves_eq P t st A hvalid
        rw [hL_eq]
        set cA := P.q * ((blockedSet st.V st.ℋ A).card : ℝ) +
          ∑ i ∈ Finset.range P.s,
            coverWeight P.q
              (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)
        have hleaf_le : ∀ ℓ ∈ Ttree.leaves,
            ℓ.prob * minCoverWeight st.V st.𝒢 P.q ≤
              ℓ.prob * cA +
              (smallEdgeMult P.K_sr * P.q) *
                (ℓ.prob * (ℓ.D.card : ℝ) +
                  ℓ.prob * (α_w (t + 1) * expectedBlocked ℓ.V ℓ.ℋ ρ_tp1 +
                    μ_D * hcUnnormSlack ℓ.V ℓ.ℋ ρ_tp1)) +
              P.q * (ℓ.prob * stepUnresolvedAux P r (stepNextState P t st A ℓ)) := by
          intro ℓ hℓ
          have hℓ' : ℓ ∈ stepOuterLeaves P t st A := hL_eq ▸ hℓ
          have hstep := minCoverWeight_step_le P ht_lt hst hA hℓ'
          have hst' := stepNextState_valid P ht_lt hst hA hℓ'
          have hih := ih hr_le (stepNextState P t st A ℓ) hst'
          rw [← htp1] at hih
          have hD_le : P.q * (ℓ.D.card : ℝ) ≤ smallEdgeMult P.K_sr * P.q * (ℓ.D.card : ℝ) := by
            have hnn : 0 ≤ P.q * (ℓ.D.card : ℝ) := mul_nonneg P.hq0.le (Nat.cast_nonneg _)
            nlinarith
          have hcomb : minCoverWeight st.V st.𝒢 P.q ≤
              cA +
              (smallEdgeMult P.K_sr * P.q) *
                ((ℓ.D.card : ℝ) +
                  (α_w (t + 1) * expectedBlocked ℓ.V ℓ.ℋ ρ_tp1 +
                    μ_D * hcUnnormSlack ℓ.V ℓ.ℋ ρ_tp1)) +
              P.q * stepUnresolvedAux P r (stepNextState P t st A ℓ) := by
            dsimp only [cA, ρ_tp1]
            have hst'V : (stepNextState P t st A ℓ).V = ℓ.V := rfl
            have hst'ℋ : (stepNextState P t st A ℓ).ℋ = ℓ.ℋ := rfl
            rw [hst'V, hst'ℋ] at hih
            rw [hst'V] at hstep
            linarith
          have hp0 : 0 ≤ ℓ.prob := (Ttree.prob_pos ℓ hℓ).le
          have hmul := mul_le_mul_of_nonneg_left hcomb hp0
          linarith
        have hsum_le := list_map_sum_le_sum Ttree.leaves _ _ hleaf_le
        rw [list_map_sum_const_mul, Ttree.sum_prob, one_mul] at hsum_le
        rw [list_map_sum_add, list_map_sum_add,
          list_map_sum_const_mul, Ttree.sum_prob, one_mul,
          list_map_mul_left_sum, list_map_sum_add, list_map_mul_left_sum] at hsum_le
        have hdrift := outerTree_drift_unnorm Ttree hρtp10 hρtp11 hα_ge1 hμ_cond
        have hMq_nn : 0 ≤ smallEdgeMult P.K_sr * P.q := mul_nonneg hM_pos.le P.hq0.le
        have hdrift' : (smallEdgeMult P.K_sr * P.q) *
            ((Ttree.leaves.map fun ℓ => ℓ.prob * (ℓ.D.card : ℝ)).sum +
              (Ttree.leaves.map fun ℓ => ℓ.prob *
                (α_w (t + 1) * expectedBlocked ℓ.V ℓ.ℋ ρ_tp1 +
                  μ_D * hcUnnormSlack ℓ.V ℓ.ℋ ρ_tp1)).sum) ≤
            (smallEdgeMult P.K_sr * P.q) *
              (α_w (t + 1) * expectedBlocked (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1 +
                μ_D * hcUnnormSlack (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1) :=
          mul_le_mul_of_nonneg_left (by linarith) hMq_nn
        linarith
      -- Average hperA over A ∈ indepSets st.V st.ℋ with thinLaw weights
      have hsum_law : ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A = 1 :=
        sum_thinLaw hst.2.1.1 hρt0 hρt1 hγ0 hγ1
      have havg : minCoverWeight st.V st.𝒢 P.q ≤
          ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (P.q * ((blockedSet st.V st.ℋ A).card : ℝ) +
              (∑ i ∈ Finset.range P.s,
                coverWeight P.q
                  (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)) +
              smallEdgeMult P.K_sr * P.q *
                (α_w (t + 1) * expectedBlocked (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1 +
                  μ_D * hcUnnormSlack (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1) +
              P.q * ((stepOuterLeaves P t st A).map fun ℓ =>
                ℓ.prob * stepUnresolvedAux P r (stepNextState P t st A ℓ)).sum) := by
        calc minCoverWeight st.V st.𝒢 P.q
            = (∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A) *
                minCoverWeight st.V st.𝒢 P.q := by rw [hsum_law, one_mul]
          _ = ∑ A ∈ indepSets st.V st.ℋ,
                thinLaw st.V st.ℋ ρ_t γ_tp1 A * minCoverWeight st.V st.𝒢 P.q :=
              Finset.sum_mul _ _ _
          _ ≤ _ := Finset.sum_le_sum fun A hA =>
              mul_le_mul_of_nonneg_left (hperA A hA)
                (thinLaw_nonneg hst.2.1.1 hρt0 hρt1 hγ0 hγ1 A)
      -- Split the four sums
      have hB_term :
          ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (P.q * ((blockedSet st.V st.ℋ A).card : ℝ) +
              smallEdgeMult P.K_sr * P.q * α_w (t + 1) *
                expectedBlocked (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1) ≤
          smallEdgeMult P.K_sr * P.q * α_w (t + 1) * expectedBlocked st.V st.ℋ ρ_t := by
        have hdecomp := expectedBlocked_thin_decomp hst.2.1 hρt0 hρt1 hγ0 hγ1
        rw [← hρ_step] at hdecomp
        rw [hdecomp, Finset.mul_sum]
        refine Finset.sum_le_sum fun A hA => ?_
        have hlaw_nn := thinLaw_nonneg hst.2.1.1 hρt0 hρt1 hγ0 hγ1 A
        have hS_le : P.q * ((blockedSet st.V st.ℋ A).card : ℝ) ≤
            smallEdgeMult P.K_sr * P.q * α_w (t + 1) * ((blockedSet st.V st.ℋ A).card : ℝ) := by
          have h1 : 1 ≤ smallEdgeMult P.K_sr * α_w (t + 1) := by nlinarith
          have hnn : 0 ≤ P.q * ((blockedSet st.V st.ℋ A).card : ℝ) :=
            mul_nonneg P.hq0.le (Nat.cast_nonneg _)
          nlinarith
        nlinarith
      have hsw_term :
          ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (∑ i ∈ Finset.range P.s,
              coverWeight P.q
                (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)) ≤
          smallEdgeMult P.K_sr * P.q * (P.d_sw / (P.T : ℝ)) * expectedBlocked st.V st.ℋ ρ_t := by
        have hcomm :
            ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
              (∑ i ∈ Finset.range P.s,
                coverWeight P.q
                  (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)) =
            ∑ i ∈ Finset.range P.s, ∑ A ∈ indepSets st.V st.ℋ,
              thinLaw st.V st.ℋ ρ_t γ_tp1 A *
                coverWeight P.q
                  (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A) := by
          trans (∑ A ∈ indepSets st.V st.ℋ, ∑ i ∈ Finset.range P.s,
            thinLaw st.V st.ℋ ρ_t γ_tp1 A *
              coverWeight P.q
                (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A))
          · refine Finset.sum_congr rfl fun A _ => Finset.mul_sum _ _ _
          · exact Finset.sum_comm
        rw [hcomm]
        have h1 := hsw t ht_lt st hst
        have hB_nn := expectedBlocked_nonneg hst.2.1.1 hρt0 hρt1
        have hnn : 0 ≤ (P.d_sw / (P.T : ℝ)) * P.q * expectedBlocked st.V st.ℋ ρ_t :=
          mul_nonneg (mul_nonneg (div_nonneg P.hd0.le hT_pos.le) P.hq0.le) hB_nn
        nlinarith
      have hD_term :
          ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (smallEdgeMult P.K_sr * P.q * μ_D *
              hcUnnormSlack (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1) ≤
          smallEdgeMult P.K_sr * P.q * μ_D * hcUnnormSlack st.V st.ℋ ρ_t := by
        have hzero := thin_unnorm_kl_zero_drift hst.2.1 hρt0 hρt1 hγ0 hγ1
        rw [← hρ_step] at hzero
        have hcoeff_nn : 0 ≤ smallEdgeMult P.K_sr * P.q * μ_D :=
          mul_nonneg (mul_nonneg hM_pos.le P.hq0.le) hμD_pos.le
        have hrew : ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (smallEdgeMult P.K_sr * P.q * μ_D *
              hcUnnormSlack (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1) =
            (smallEdgeMult P.K_sr * P.q * μ_D) *
              ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
                hcUnnormSlack (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun A _ => by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_left hzero hcoeff_nn
      have hU_term :
          ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (P.q * ((stepOuterLeaves P t st A).map fun ℓ =>
              ℓ.prob * stepUnresolvedAux P r (stepNextState P t st A ℓ)).sum) =
          P.q * stepUnresolvedAux P (r + 1) st := by
        rw [show stepUnresolvedAux P (r + 1) st =
            ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
              ((stepOuterLeaves P t st A).map fun ℓ =>
                ℓ.prob * stepUnresolvedAux P r (stepNextState P t st A ℓ)).sum from rfl]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun A _ => by ring
      have hsum_split :
          ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (P.q * ((blockedSet st.V st.ℋ A).card : ℝ) +
              (∑ i ∈ Finset.range P.s,
                coverWeight P.q
                  (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A)) +
              smallEdgeMult P.K_sr * P.q *
                (α_w (t + 1) * expectedBlocked (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1 +
                  μ_D * hcUnnormSlack (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1) +
              P.q * ((stepOuterLeaves P t st A).map fun ℓ =>
                ℓ.prob * stepUnresolvedAux P r (stepNextState P t st A ℓ)).sum) =
          (∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (P.q * ((blockedSet st.V st.ℋ A).card : ℝ) +
              smallEdgeMult P.K_sr * P.q * α_w (t + 1) *
                expectedBlocked (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1)) +
          (∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (∑ i ∈ Finset.range P.s,
              coverWeight P.q
                (cCliff st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1)) ρ_t γ_tp1 P.c A))) +
          (∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (smallEdgeMult P.K_sr * P.q * μ_D *
              hcUnnormSlack (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A) ρ_tp1)) +
          (∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
            (P.q * ((stepOuterLeaves P t st A).map fun ℓ =>
              ℓ.prob * stepUnresolvedAux P r (stepNextState P t st A ℓ)).sum)) := by
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun A _ => by ring
      have hcomb :
          smallEdgeMult P.K_sr * P.q * α_w (t + 1) * expectedBlocked st.V st.ℋ ρ_t +
          smallEdgeMult P.K_sr * P.q * (P.d_sw / (P.T : ℝ)) * expectedBlocked st.V st.ℋ ρ_t +
          smallEdgeMult P.K_sr * P.q * μ_D * hcUnnormSlack st.V st.ℋ ρ_t +
          P.q * stepUnresolvedAux P (r + 1) st =
          smallEdgeMult P.K_sr * P.q *
            (α_w t * expectedBlocked st.V st.ℋ ρ_t + μ_D * hcUnnormSlack st.V st.ℋ ρ_t) +
          P.q * stepUnresolvedAux P (r + 1) st := by
        rw [← hα_step]; ring
      linarith
  have hfinal := hind P.T le_rfl st hst
  simp only [Nat.sub_self] at hfinal
  have hρ0 : linDensity P.ρ₀ P.σ P.T 0 = P.ρ₀ := linDensity_zero P.hρ1 P.hT1
  have hα0 : α_w 0 = 1 + P.d_sw := by
    dsimp only [α_w]
    simp only [Nat.sub_zero]
    field_simp [hT_pos.ne']
  have hD0 : μ_D * hcUnnormSlack st.V st.ℋ P.ρ₀ = (1 + P.d_sw) * hcSlack st.V st.ℋ P.ρ₀ := by
    rw [hcUnnormSlack_eq_mul_hcSlack st.V st.ℋ P.hρ0 P.hρ1]
    dsimp only [μ_D]
    rw [← mul_assoc, div_mul_cancel₀ _ hlog0_pos.ne']
  rw [hρ0, hα0, hD0] at hfinal
  have hU0 : stepUnresolved P 0 st = stepUnresolvedAux P P.T st := by
    simp [stepUnresolved]
  rw [hU0]
  linarith

private lemma binomLe_mono_local {n₁ n₂ j₁ j₂ : ℕ} (hn : n₁ ≤ n₂) (hj : j₁ ≤ j₂) :
    binomLe n₁ j₁ ≤ binomLe n₂ j₂ := by
  unfold binomLe
  calc ∑ b ∈ Finset.range (j₁ + 1), n₁.choose b
      ≤ ∑ b ∈ Finset.range (j₁ + 1), n₂.choose b :=
        Finset.sum_le_sum fun b _ => Nat.choose_le_choose b hn
    _ ≤ ∑ b ∈ Finset.range (j₂ + 1), n₂.choose b :=
        Finset.sum_le_sum_of_subset (Finset.range_mono (Nat.succ_le_succ hj))

private lemma list_filter_sum_le_finset_sum_local {β ι : Type*}
    (L : List β) (ℬ : Finset ι)
    (P : β → Prop) [DecidablePred P]
    (Q : ι → β → Prop) [∀ j, DecidablePred (Q j)]
    (w : β → ℝ) (hw : ∀ x ∈ L, 0 ≤ w x)
    (hcov : ∀ x ∈ L, P x → ∃ j ∈ ℬ, Q j x) :
    ((L.filter fun x => decide (P x)).map w).sum ≤
      ∑ j ∈ ℬ, ((L.filter fun x => decide (Q j x)).map w).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    have hih := ih (fun y hy => hw y (List.mem_cons_of_mem x hy))
      (fun y hy hp => hcov y (List.mem_cons_of_mem x hy) hp)
    have hstep :
        (if P x then w x else 0) ≤ ∑ j ∈ ℬ, (if Q j x then w x else 0) := by
      split_ifs with hp
      · rcases hcov x List.mem_cons_self hp with ⟨j₀, hj₀, hQ₀⟩
        calc w x = (if Q j₀ x then w x else 0) := by simp [hQ₀]
          _ ≤ ∑ j ∈ ℬ, (if Q j x then w x else 0) :=
              Finset.single_le_sum (f := fun j => if Q j x then w x else 0)
                (fun j _ => by split_ifs <;> [exact hw x List.mem_cons_self; exact le_rfl]) hj₀
      · exact Finset.sum_nonneg fun j _ => by split_ifs <;> [exact hw x List.mem_cons_self; exact le_rfl]
    have hL : ((List.filter (fun y => decide (P y)) (x :: xs)).map w).sum =
        (if P x then w x else 0) + ((xs.filter fun y => decide (P y)).map w).sum := by
      by_cases hp : P x <;> simp [List.filter_cons, hp]
    have hR : ∑ j ∈ ℬ, ((List.filter (fun y => decide (Q j y)) (x :: xs)).map w).sum =
        (∑ j ∈ ℬ, (if Q j x then w x else 0)) +
          ∑ j ∈ ℬ, ((xs.filter fun y => decide (Q j y)).map w).sum := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hq : Q j x <;> simp [List.filter_cons, hq]
    linarith

private lemma list_map_ite_eq_filter_sum {β : Type*} (L : List β) (P : β → Prop) [DecidablePred P]
    (w : β → ℝ) :
    (L.map fun x => if P x then w x else 0).sum =
      ((L.filter fun x => decide (P x)).map w).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    by_cases hp : P x <;> simp [List.filter_cons, hp, ih]

private lemma outerTree_perEdge_exists_survival_decay
    {V : Finset α} {ℋ 𝒢_rem : Finset (Finset α)} {k_cur k_next : ℕ}
    {ρ γ c β : ℝ} {A F : Finset α}
    (hℋ : IsAntichainOn V ℋ) (hA : A ∈ indepSets V ℋ)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hc0 : 0 < c) (hcβ : c < β) (hβ1 : β < Real.exp (-1))
    (hk1 : 1 ≤ k_next) (hklt : k_next < k_cur)
    (hF : F ∈ fSurvStar V ℋ 𝒢_rem k_next ρ γ c A) (hFcard : F.card ≤ k_cur)
    (T : OuterTreeResult (thinRemVerts V ℋ A) (thinRemHyp ℋ A) (thinNextDensity ρ γ) β) :
    ((T.leaves.filter (fun ℓ =>
      decide (Disjoint F ℓ.D ∧ ∃ F' ∈ ℓ.ℋ, F' ⊆ F \ ℓ.C ∧ k_next < F'.card))).map
        OuterLeaf.prob).sum <
    (binomLe k_cur (k_cur - k_next) : ℝ) * (c / β) ^ k_next := by
  classical
  have hFtop : F ∈ fTop V ℋ 𝒢_rem k_next A := (Finset.mem_filter.1 hF).1
  have hk_lt_F : k_next < F.card := (Finset.mem_filter.1 hFtop).2
  have hρ'0 : 0 < thinNextDensity ρ γ := thinNextDensity_pos hρ0 hρ1 hγ0 hγ1
  have hρ'1 : thinNextDensity ρ γ < 1 := thinNextDensity_lt_one hρ0 hρ1 hγ0 hγ1
  have hβ0 : 0 < β := hc0.trans hcβ
  let ℬ : Finset (Finset α) := F.powerset.filter (fun J => J ⊂ F ∧ k_next ≤ J.card)
  have hℬne : ℬ.Nonempty := by
    rcases Finset.card_pos.1 (by omega : 0 < F.card) with ⟨u, hu⟩
    refine ⟨F.erase u, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.erase_subset u F),
      Finset.erase_ssubset hu, ?_⟩⟩
    rw [Finset.card_erase_of_mem hu]
    omega
  have hcov :
      ∀ ℓ ∈ T.leaves,
        (Disjoint F ℓ.D ∧ ∃ F' ∈ ℓ.ℋ, F' ⊆ F \ ℓ.C ∧ k_next < F'.card) →
        ∃ J ∈ ℬ, Disjoint J ℓ.D ∧ J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ := by
    intro ℓ hℓ ⟨hdisjFD, F', hF'ℋ, hF'sub, hF'card⟩
    rcases Finset.card_pos.1 (by omega : 0 < F'.card) with ⟨u, huF'⟩
    let J := (F'.erase u) ∪ (F ∩ ℓ.C)
    have hJF : J ⊆ F :=
      Finset.union_subset ((Finset.erase_subset u F').trans (hF'sub.trans Finset.sdiff_subset))
        Finset.inter_subset_left
    have huF : u ∈ F := (Finset.mem_sdiff.1 (hF'sub huF')).1
    have huC : u ∉ ℓ.C := (Finset.mem_sdiff.1 (hF'sub huF')).2
    have huJ : u ∉ J := by
      simp only [J, Finset.mem_union, Finset.mem_erase, Finset.mem_inter, not_or, not_and]
      exact ⟨fun h _ => h rfl, fun _ hC => huC hC⟩
    have hJss : J ⊂ F := (Finset.ssubset_iff_of_subset hJF).2 ⟨u, huF, huJ⟩
    have hJcard : k_next ≤ J.card := by
      have h1 : (F'.erase u).card ≤ J.card := Finset.card_le_card Finset.subset_union_left
      rw [Finset.card_erase_of_mem huF'] at h1
      omega
    have hJ_sdiff_C : J \ ℓ.C = F'.erase u := by
      have hF'disjC : Disjoint F' ℓ.C :=
        Finset.disjoint_of_subset_left hF'sub Finset.sdiff_disjoint
      ext x
      simp only [J, Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter, Finset.mem_erase]
      constructor
      · rintro ⟨⟨hx1, hx2⟩ | ⟨_, hxC⟩, hxnC⟩
        · exact ⟨hx1, hx2⟩
        · exact (hxnC hxC).elim
      · rintro ⟨hxu, hxF'⟩
        exact ⟨Or.inl ⟨hxu, hxF'⟩, fun hxC => Finset.disjoint_left.1 hF'disjC hxF' hxC⟩
    have hJind : J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ := by
      rw [hJ_sdiff_C, mem_indepSets]
      have hℓac : IsAntichainOn ℓ.V ℓ.ℋ := (T.leaf_inv ℓ hℓ).1
      refine ⟨(Finset.erase_subset u F').trans (hℓac.1 F' hF'ℋ).2, fun E hE hEsub => ?_⟩
      have hEF' : E = F' := hℓac.2 E hE F' hF'ℋ (hEsub.trans (Finset.erase_subset u F'))
      rw [hEF'] at hEsub
      exact (Finset.notMem_erase u F') (hEsub huF')
    exact ⟨J, Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJF, hJss, hJcard⟩,
      Finset.disjoint_of_subset_left hJF hdisjFD, hJind⟩
  have hunion := list_filter_sum_le_finset_sum_local T.leaves ℬ _ _ OuterLeaf.prob
    (fun ℓ hℓ => (T.prob_pos ℓ hℓ).le) hcov
  have hsum_lt :
      ∑ J ∈ ℬ, ((T.leaves.filter (fun ℓ =>
        decide (Disjoint J ℓ.D ∧ J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ))).map OuterLeaf.prob).sum <
      ∑ _J ∈ ℬ, (c / β) ^ k_next := by
    refine Finset.sum_lt_sum_of_nonempty hℬne fun J hJℬ => ?_
    rcases (Finset.mem_filter.1 hJℬ).2 with ⟨hJss, hJcard⟩
    rcases uniform_c_badness hℋ hA hρ0 hρ1 hγ0 hγ1 hc0 hF hJss hJcard with ⟨hJind, hJbad⟩
    have hJne : J.Nonempty := Finset.card_pos.1 (by omega)
    have hcontr := outerTree_survival_contraction T hρ'0 hρ'1 hc0 hcβ hβ1 hJind hJne hJbad
    have hcβ_pos : 0 ≤ c / β := (div_pos hc0 hβ0).le
    have hcβ_le1 : c / β ≤ 1 := (div_le_one hβ0).2 hcβ.le
    exact lt_of_lt_of_le hcontr (pow_le_pow_of_le_one hcβ_pos hcβ_le1 hJcard)
  have hℬcard : ℬ.card ≤ binomLe k_cur (k_cur - k_next) := by
    have hinj : ℬ.card ≤ (F.powerset.filter (fun S => S.card ≤ F.card - k_next)).card := by
      refine Finset.card_le_card_of_injOn (fun J => F \ J) ?_ ?_
      · intro J hJℬ
        rcases Finset.mem_filter.1 hJℬ with ⟨hJpow, _, hJcard⟩
        have hJF : J ⊆ F := Finset.mem_powerset.1 hJpow
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 Finset.sdiff_subset, ?_⟩
        dsimp only
        have hsum : (F \ J).card + J.card = F.card := Finset.card_sdiff_add_card_eq_card hJF
        omega
      · intro J₁ hJ₁ J₂ hJ₂ heq
        have h1 : J₁ ⊆ F := Finset.mem_powerset.1 (Finset.mem_filter.1 hJ₁).1
        have h2 : J₂ ⊆ F := Finset.mem_powerset.1 (Finset.mem_filter.1 hJ₂).1
        have h := congrArg (F \ ·) heq
        simpa [Finset.sdiff_sdiff_eq_self h1, Finset.sdiff_sdiff_eq_self h2] using h
    rw [card_powerset_filter_le] at hinj
    exact hinj.trans (binomLe_mono_local hFcard (Nat.sub_le_sub_right hFcard k_next))
  have hsum_const : ∑ _J ∈ ℬ, (c / β) ^ k_next = (ℬ.card : ℝ) * (c / β) ^ k_next := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have hcard_le_real : (ℬ.card : ℝ) ≤ (binomLe k_cur (k_cur - k_next) : ℝ) := by
    exact_mod_cast hℬcard
  have hpow_nonneg : 0 ≤ (c / β) ^ k_next := pow_nonneg (div_pos hc0 hβ0).le k_next
  calc ((T.leaves.filter (fun ℓ =>
          decide (Disjoint F ℓ.D ∧ ∃ F' ∈ ℓ.ℋ, F' ⊆ F \ ℓ.C ∧ k_next < F'.card))).map
          OuterLeaf.prob).sum
      ≤ ∑ J ∈ ℬ, ((T.leaves.filter (fun ℓ =>
          decide (Disjoint J ℓ.D ∧ J \ ℓ.C ∈ indepSets ℓ.V ℓ.ℋ))).map OuterLeaf.prob).sum :=
        hunion
    _ < ∑ _J ∈ ℬ, (c / β) ^ k_next := hsum_lt
    _ = (ℬ.card : ℝ) * (c / β) ^ k_next := hsum_const
    _ ≤ (binomLe k_cur (k_cur - k_next) : ℝ) * (c / β) ^ k_next :=
        mul_le_mul_of_nonneg_right hcard_le_real hpow_nonneg

private lemma stepMidMap_fSurvStar (P : PassSpec α) (t : ℕ) (st : TreeState α) (A X F : Finset α)
    (hi : bktIdx P X.card < P.s) (hmid : stepMidMap P t st A X = some F)
    (hFcard : P.k (bktIdx P X.card + 1) < F.card) :
    F ∈ fSurvStar st.V st.ℋ (bucketEdges P st.𝒢 (bktIdx P X.card)) (P.k (bktIdx P X.card + 1))
      (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) P.c A := by
  classical
  unfold stepMidMap at hmid
  by_cases hdisj : Disjoint X (blockedSet st.V st.ℋ A)
  · simp only [not_not.2 hdisj, ↓reduceIte, hi, ↓reduceDIte] at hmid
    by_cases hF : ∃ F ∈ kAStar st.V st.ℋ (bucketEdges P st.𝒢 (bktIdx P X.card)) A, F ⊆ X \ A
    · simp only [hF, ↓reduceDIte] at hmid
      by_cases hcl : P.k (bktIdx P X.card + 1) < hF.choose.card ∧
          ∃ I ∈ cCliff st.V st.ℋ (bucketEdges P st.𝒢 (bktIdx P X.card))
            (P.k (bktIdx P X.card + 1)) (linDensity P.ρ₀ P.σ P.T t)
            (linGamma P.σ P.T (t + 1)) P.c A, I ⊆ hF.choose
      · simp only [hcl, ↓reduceIte] at hmid; cases hmid
      · simp only [hcl, ↓reduceIte] at hmid
        cases hmid
        refine Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨hF.choose_spec.1, hFcard⟩, ?_⟩
        intro I hI hIF
        exact hcl ⟨hFcard, I, hI, hIF⟩
    · simp only [hF, ↓reduceDIte] at hmid; cases hmid
  · simp only [hdisj, not_false_eq_true, ↓reduceIte] at hmid; cases hmid

private lemma outerTreeResult_cast_leaves {V : Finset α} {ℋ : Finset (Finset α)} {ρ₁ ρ₂ β : ℝ}
    (h : ρ₁ = ρ₂) (T : OuterTreeResult V ℋ ρ₁ β) :
    (h ▸ T : OuterTreeResult V ℋ ρ₂ β).leaves = T.leaves := by
  subst h; rfl

/-- Generic Step 4a (Proposition 4.3): backward induction bound
$\Phi_t(\mathfrak{s}, X) \le e^{\varepsilon_{\mathrm{step}}(T - t)}$. -/
theorem survival_pot_le_exp
    (P : PassSpec α) (w : ℕ → ℝ) (ε_step : ℝ)
    (hε0 : 0 ≤ ε_step)
    (hstall : ∀ r < P.s,
      Real.exp (w r) *
        ((binomLe (P.k r) (P.k r - P.k (r + 1)) : ℝ) * (P.c / P.β) ^ P.k (r + 1)) ≤ ε_step)
    {t : ℕ} (ht : t ≤ P.T) {st : TreeState α} (hst : st.Valid P) {X : Finset α} :
    stepSurvivalPot P w t st X ≤ Real.exp (ε_step * ((P.T - t : ℕ) : ℝ)) := by
  suffices hind : ∀ r ≤ P.T, ∀ st : TreeState α, st.Valid P → ∀ X : Finset α,
      stepSurvivalPotAux P w r st X ≤ Real.exp (ε_step * (r : ℝ)) by
    exact hind (P.T - t) (Nat.sub_le P.T t) st hst X
  intro r
  induction r with
  | zero =>
    intro _ st _ X
    simp only [stepSurvivalPotAux, Nat.cast_zero, mul_zero, Real.exp_zero]
    split_ifs <;> norm_num
  | succ r ih =>
    intro hr st hst X
    set t₀ := P.T - (r + 1)
    have ht₀_lt : t₀ < P.T := by omega
    have hr_le : r ≤ P.T := by omega
    set ρ_t := linDensity P.ρ₀ P.σ P.T t₀
    set γ_tp1 := linGamma P.σ P.T (t₀ + 1)
    have hρt0 : 0 < ρ_t := linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht₀_lt)
    have hρt1 : ρ_t < 1 := linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht₀_lt)
    have hγ0 : 0 < γ_tp1 :=
      linGamma_pos P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t₀) (Nat.succ_le_of_lt ht₀_lt)
    have hγ1 : γ_tp1 < 1 :=
      linGamma_lt_one P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t₀) (Nat.succ_le_of_lt ht₀_lt)
    have hsum_law : ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A = 1 :=
      sum_thinLaw hst.2.1.1 hρt0 hρt1 hγ0 hγ1
    have hperA : ∀ A ∈ indepSets st.V st.ℋ,
        ((stepOuterLeaves P t₀ st A).map fun ℓ =>
          match stepLeafMap P t₀ st A ℓ X with
          | none => 0
          | some X' =>
            if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
              ℓ.prob *
                (if bktIdx P X'.card = bktIdx P X.card then Real.exp (w (bktIdx P X.card)) else 1) *
                stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
            else 0).sum ≤ Real.exp (ε_step * ((r + 1 : ℕ) : ℝ)) := by
      intro A hA
      have hvalid : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t₀ < P.T :=
        ⟨hst.2.1, hA, ht₀_lt⟩
      set Ttree := stepOuterTree P t₀ st A hvalid
      rw [stepOuterLeaves_eq P t₀ st A hvalid]
      have hexp_mono : Real.exp (ε_step * (r : ℝ)) ≤ Real.exp (ε_step * ((r + 1 : ℕ) : ℝ)) := by
        apply Real.exp_le_exp.2
        simp only [Nat.cast_add, Nat.cast_one]
        nlinarith
      cases hmid : stepMidMap P t₀ st A X with
      | none =>
        have hzero : ∀ ℓ ∈ Ttree.leaves,
            (match stepLeafMap P t₀ st A ℓ X with
              | none => (0 : ℝ)
              | some X' =>
                if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                  ℓ.prob *
                    (if bktIdx P X'.card = bktIdx P X.card then Real.exp (w (bktIdx P X.card)) else 1) *
                    stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
                else 0) = 0 := by
          intro ℓ _
          have hnone : stepLeafMap P t₀ st A ℓ X = none := by
            unfold stepLeafMap; simp [hmid]
          simp [hnone]
        have hsum0 : (Ttree.leaves.map fun ℓ =>
            match stepLeafMap P t₀ st A ℓ X with
            | none => (0 : ℝ)
            | some X' =>
              if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                ℓ.prob *
                  (if bktIdx P X'.card = bktIdx P X.card then Real.exp (w (bktIdx P X.card)) else 1) *
                  stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
              else 0).sum = 0 := by
          rw [List.map_congr_left hzero]
          simp
        rw [hsum0]
        exact (Real.exp_pos _).le
      | some F =>
        by_cases hcase : bktIdx P X.card < P.s ∧ P.k (bktIdx P X.card + 1) < F.card
        · -- Subcase 2c: F ∈ fSurvStar
          rcases hcase with ⟨hi, hFcard_gt⟩
          set i := bktIdx P X.card
          have hXspec := bktIdx_spec P hi
          have hFsubX : F ⊆ X :=
            (stepMidMap_spec P t₀ st A X F hmid).2.2.trans Finset.sdiff_subset
          have hFcard_le : F.card ≤ P.k i := (Finset.card_le_card hFsubX).trans hXspec.2
          have hFsurv : F ∈ fSurvStar st.V st.ℋ (bucketEdges P st.𝒢 i) (P.k (i + 1))
              ρ_t γ_tp1 P.c A := stepMidMap_fSurvStar P t₀ st A X F hi hmid hFcard_gt
          have hρ_step : linDensity P.ρ₀ P.σ P.T (t₀ + 1) = thinNextDensity ρ_t γ_tp1 :=
            linDensity_step P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 ht₀_lt
          let Ttree' : OuterTreeResult (thinRemVerts st.V st.ℋ A) (thinRemHyp st.ℋ A)
              (thinNextDensity ρ_t γ_tp1) P.β := hρ_step ▸ Ttree
          have hTtree'_leaves : Ttree'.leaves = Ttree.leaves :=
            outerTreeResult_cast_leaves hρ_step Ttree
          have hdecay := outerTree_perEdge_exists_survival_decay hst.2.1 hA hρt0 hρt1 hγ0 hγ1
            P.hc0 P.hcβ P.hβ1 (P.hk_pos.trans (k_anti_of_le P (Nat.succ_le_of_lt hi) le_rfl))
            (P.hk_dec i hi) hFsurv hFcard_le Ttree'
          rw [hTtree'_leaves] at hdecay
          classical
          let pBad : OuterLeaf α → Prop := fun ℓ =>
            Disjoint F ℓ.D ∧ ∃ F' ∈ ℓ.ℋ, F' ⊆ F \ ℓ.C ∧ P.k (i + 1) < F'.card
          have hleaf_bound : ∀ ℓ ∈ Ttree.leaves,
              (match stepLeafMap P t₀ st A ℓ X with
                | none => (0 : ℝ)
                | some X' =>
                  if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                    ℓ.prob *
                      (if bktIdx P X'.card = i then Real.exp (w i) else 1) *
                      stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
                  else 0) ≤
              (ℓ.prob + if pBad ℓ then Real.exp (w i) * ℓ.prob else 0) *
                Real.exp (ε_step * (r : ℝ)) := by
            intro ℓ hℓ
            have hp0 : 0 ≤ ℓ.prob := (Ttree.prob_pos ℓ hℓ).le
            have hexp_r : 0 ≤ Real.exp (ε_step * (r : ℝ)) := (Real.exp_pos _).le
            have hbr_nn : 0 ≤ ℓ.prob + if pBad ℓ then Real.exp (w i) * ℓ.prob else 0 := by
              split_ifs
              · exact add_nonneg hp0 (mul_nonneg (Real.exp_pos _).le hp0)
              · exact add_nonneg hp0 le_rfl
            cases hleaf : stepLeafMap P t₀ st A ℓ X with
            | none => exact mul_nonneg hbr_nn hexp_r
            | some X' =>
              dsimp only
              by_cases hlg : X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢
              · rw [if_pos hlg]
                by_cases hsame : bktIdx P X'.card = i
                · rw [if_pos hsame]
                  have hℓ' : ℓ ∈ stepOuterLeaves P t₀ st A := by
                    rw [stepOuterLeaves_eq P t₀ st A hvalid]; exact hℓ
                  have hst' := stepNextState_valid P ht₀_lt hst hA hℓ'
                  have hih := ih hr_le (stepNextState P t₀ st A ℓ) hst' X'
                  rcases stepLeafMap_spec P t₀ st A ℓ X X' hleaf with ⟨F₁, hmid₁, hD, hX'ℋ, hX'sub⟩
                  have hFeq : F₁ = F := Option.some.inj (hmid₁.symm.trans hmid)
                  rw [hFeq] at hD hX'sub
                  have hX'gt : P.k (i + 1) < X'.card := by
                    have hlt : bktIdx P X'.card < P.s := hsame.symm ▸ hi
                    have hsp := bktIdx_spec P hlt
                    rw [hsame] at hsp
                    exact hsp.1
                  have hbad : pBad ℓ := ⟨hD, X', hX'ℋ, hX'sub, hX'gt⟩
                  have h1 : ℓ.prob * Real.exp (w i) * stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X' ≤
                      (ℓ.prob * Real.exp (w i)) * Real.exp (ε_step * (r : ℝ)) :=
                    mul_le_mul_of_nonneg_left hih (mul_nonneg hp0 (Real.exp_pos _).le)
                  have h2 : ℓ.prob * Real.exp (w i) ≤
                      ℓ.prob + if pBad ℓ then Real.exp (w i) * ℓ.prob else 0 := by
                    rw [if_pos hbad]; linarith
                  exact h1.trans (mul_le_mul_of_nonneg_right h2 hexp_r)
                · rw [if_neg hsame]
                  have hℓ' : ℓ ∈ stepOuterLeaves P t₀ st A := by
                    rw [stepOuterLeaves_eq P t₀ st A hvalid]; exact hℓ
                  have hst' := stepNextState_valid P ht₀_lt hst hA hℓ'
                  have hih := ih hr_le (stepNextState P t₀ st A ℓ) hst' X'
                  have h1 : ℓ.prob * 1 * stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X' ≤
                      ℓ.prob * Real.exp (ε_step * (r : ℝ)) := by
                    rw [mul_one]; exact mul_le_mul_of_nonneg_left hih hp0
                  have h2 : ℓ.prob ≤ ℓ.prob + if pBad ℓ then Real.exp (w i) * ℓ.prob else 0 := by
                    split_ifs
                    · linarith [mul_nonneg (Real.exp_pos (w i)).le hp0]
                    · linarith
                  exact h1.trans (mul_le_mul_of_nonneg_right h2 hexp_r)
              · rw [if_neg hlg]
                exact mul_nonneg hbr_nn hexp_r
          have hsum_le := list_map_sum_le_sum Ttree.leaves _ _ hleaf_bound
          rw [list_map_sum_const_mul, list_map_sum_add, Ttree.sum_prob,
            list_map_ite_eq_filter_sum, list_map_mul_left_sum] at hsum_le
          have hbad_le : Real.exp (w i) *
              ((Ttree.leaves.filter fun ℓ => decide (pBad ℓ)).map OuterLeaf.prob).sum ≤ ε_step := by
            calc Real.exp (w i) *
                  ((Ttree.leaves.filter fun ℓ => decide (pBad ℓ)).map OuterLeaf.prob).sum
                ≤ Real.exp (w i) *
                    ((binomLe (P.k i) (P.k i - P.k (i + 1)) : ℝ) * (P.c / P.β) ^ P.k (i + 1)) :=
                  mul_le_mul_of_nonneg_left hdecay.le (Real.exp_pos _).le
              _ ≤ ε_step := hstall i hi
          have h1pe : 1 + ε_step ≤ Real.exp ε_step := by linarith [Real.add_one_le_exp ε_step]
          have hcomb : (1 + Real.exp (w i) *
                ((Ttree.leaves.filter fun ℓ => decide (pBad ℓ)).map OuterLeaf.prob).sum) *
                Real.exp (ε_step * (r : ℝ)) ≤
              Real.exp (ε_step * ((r + 1 : ℕ) : ℝ)) := by
            calc (1 + Real.exp (w i) *
                  ((Ttree.leaves.filter fun ℓ => decide (pBad ℓ)).map OuterLeaf.prob).sum) *
                  Real.exp (ε_step * (r : ℝ))
                ≤ (1 + ε_step) * Real.exp (ε_step * (r : ℝ)) :=
                  mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
              _ ≤ Real.exp ε_step * Real.exp (ε_step * (r : ℝ)) :=
                  mul_le_mul_of_nonneg_right h1pe (Real.exp_pos _).le
              _ = Real.exp (ε_step * ((r + 1 : ℕ) : ℝ)) := by
                  rw [← Real.exp_add]
                  congr 1
                  simp only [Nat.cast_add, Nat.cast_one]
                  ring
          exact hsum_le.trans hcomb
        · -- Subcases 2a & 2b: multiplier is always 1 (bktIdx X' ≠ bktIdx X)
          have hleaf_bound : ∀ ℓ ∈ Ttree.leaves,
              (match stepLeafMap P t₀ st A ℓ X with
                | none => (0 : ℝ)
                | some X' =>
                  if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                    ℓ.prob *
                      (if bktIdx P X'.card = bktIdx P X.card then Real.exp (w (bktIdx P X.card)) else 1) *
                      stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
                  else 0) ≤
              ℓ.prob * Real.exp (ε_step * (r : ℝ)) := by
            intro ℓ hℓ
            have hp0 : 0 ≤ ℓ.prob := (Ttree.prob_pos ℓ hℓ).le
            have hexp_r : 0 ≤ Real.exp (ε_step * (r : ℝ)) := (Real.exp_pos _).le
            cases hleaf : stepLeafMap P t₀ st A ℓ X with
            | none => exact mul_nonneg hp0 hexp_r
            | some X' =>
              dsimp only
              split_ifs with hlg hsame
              · exfalso
                have hℓ' : ℓ ∈ stepOuterLeaves P t₀ st A := by
                  rw [stepOuterLeaves_eq P t₀ st A hvalid]; exact hℓ
                have hst' := stepNextState_valid P ht₀_lt hst hA hℓ'
                have hX'le0 : X'.card ≤ P.k 0 := hst'.2.2.2.1 X' (Finset.mem_filter.1 hlg).1
                have hX'gtks : P.k P.s < X'.card := (Finset.mem_filter.1 hlg).2
                have hX'lt : bktIdx P X'.card < P.s := (bktIdx_lt_iff P hX'le0).2 hX'gtks
                have hi : bktIdx P X.card < P.s := hsame ▸ hX'lt
                rcases stepLeafMap_spec P t₀ st A ℓ X X' hleaf with ⟨F₁, hmid₁, _, _, hX'sub⟩
                have hFeq : F₁ = F := Option.some.inj (hmid₁.symm.trans hmid)
                rw [hFeq] at hX'sub
                have hFle : F.card ≤ P.k (bktIdx P X.card + 1) := by
                  by_contra hgt; exact hcase ⟨hi, by omega⟩
                have hX'le : X'.card ≤ P.k (bktIdx P X.card + 1) :=
                  (Finset.card_le_card (hX'sub.trans Finset.sdiff_subset)).trans hFle
                have hgt := bktIdx_gt_of_le_next P hi hX'le
                omega
              · have hℓ' : ℓ ∈ stepOuterLeaves P t₀ st A := by
                  rw [stepOuterLeaves_eq P t₀ st A hvalid]; exact hℓ
                have hst' := stepNextState_valid P ht₀_lt hst hA hℓ'
                have hih := ih hr_le (stepNextState P t₀ st A ℓ) hst' X'
                rw [mul_one]
                exact mul_le_mul_of_nonneg_left hih hp0
              · exact mul_nonneg hp0 hexp_r
          have hsum_le := list_map_sum_le_sum Ttree.leaves _ _ hleaf_bound
          rw [list_map_sum_const_mul, Ttree.sum_prob, one_mul] at hsum_le
          exact hsum_le.trans hexp_mono
    calc stepSurvivalPotAux P w (r + 1) st X
        ≤ ∑ A ∈ indepSets st.V st.ℋ,
            thinLaw st.V st.ℋ ρ_t γ_tp1 A * Real.exp (ε_step * ((r + 1 : ℕ) : ℝ)) := by
          refine Finset.sum_le_sum fun A hA => ?_
          exact mul_le_mul_of_nonneg_left (hperA A hA)
            (thinLaw_nonneg hst.2.1.1 hρt0 hρt1 hγ0 hγ1 A)
      _ = (∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A) *
            Real.exp (ε_step * ((r + 1 : ℕ) : ℝ)) := (Finset.sum_mul _ _ _).symm
      _ = Real.exp (ε_step * ((r + 1 : ℕ) : ℝ)) := by rw [hsum_law, one_mul]

private lemma stepSurvivalPotAux_nonneg (P : PassSpec α) (w : ℕ → ℝ) :
    ∀ r ≤ P.T, ∀ st : TreeState α, st.Valid P → ∀ X : Finset α,
      0 ≤ stepSurvivalPotAux P w r st X := by
  intro r
  induction r with
  | zero =>
    intro _ st _ X
    simp only [stepSurvivalPotAux]
    split_ifs <;> norm_num
  | succ r ih =>
    intro hr st hst X
    set t₀ := P.T - (r + 1)
    have ht₀_lt : t₀ < P.T := by omega
    have hr_le : r ≤ P.T := by omega
    set ρ_t := linDensity P.ρ₀ P.σ P.T t₀
    set γ_tp1 := linGamma P.σ P.T (t₀ + 1)
    have hρt0 : 0 < ρ_t := linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht₀_lt)
    have hρt1 : ρ_t < 1 := linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht₀_lt)
    have hγ0 : 0 < γ_tp1 :=
      linGamma_pos P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t₀) (Nat.succ_le_of_lt ht₀_lt)
    have hγ1 : γ_tp1 < 1 :=
      linGamma_lt_one P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t₀) (Nat.succ_le_of_lt ht₀_lt)
    refine Finset.sum_nonneg fun A hA => mul_nonneg (thinLaw_nonneg hst.2.1.1 hρt0 hρt1 hγ0 hγ1 A) ?_
    have hvalid : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t₀ < P.T :=
      ⟨hst.2.1, hA, ht₀_lt⟩
    rw [stepOuterLeaves_eq P t₀ st A hvalid]
    refine List.sum_nonneg fun x hx => ?_
    rcases List.mem_map.1 hx with ⟨ℓ, hℓ, rfl⟩
    cases hleaf : stepLeafMap P t₀ st A ℓ X with
    | none => exact le_rfl
    | some X' =>
      dsimp only
      by_cases hlg : X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢
      · rw [if_pos hlg]
        have hp0 : 0 ≤ ℓ.prob := ((stepOuterTree P t₀ st A hvalid).prob_pos ℓ hℓ).le
        have hℓ' : ℓ ∈ stepOuterLeaves P t₀ st A := by
          rw [stepOuterLeaves_eq P t₀ st A hvalid]; exact hℓ
        have hst' := stepNextState_valid P ht₀_lt hst hA hℓ'
        have hih := ih hr_le (stepNextState P t₀ st A ℓ) hst' X'
        have hmult : 0 ≤ (if bktIdx P X'.card = bktIdx P X.card
            then Real.exp (w (bktIdx P X.card)) else 1) := by
          split_ifs
          · exact (Real.exp_pos _).le
          · norm_num
        exact mul_nonneg (mul_nonneg hp0 hmult) hih
      · rw [if_neg hlg]

private lemma list_map_sum_finset_sum {β ι : Type*} (L : List β) (s : Finset ι) (f : β → ι → ℝ) :
    (L.map fun x => ∑ i ∈ s, f x i).sum = ∑ i ∈ s, (L.map fun x => f x i).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih, Finset.sum_add_distrib]

/-- Generic Step 4b (Local-degree regime closing): every surviving large edge at $t = T$
stalls at least $T - (s - 1)$ times along $0 \to T$. -/
theorem unresolved_le_of_min_stalls
    (P : PassSpec α) (w_c ε_step : ℝ)
    (hw0 : 0 ≤ w_c) (hε0 : 0 ≤ ε_step) (hsT : P.s ≤ P.T)
    (hstall : ∀ r < P.s,
      Real.exp w_c *
        ((binomLe (P.k r) (P.k r - P.k (r + 1)) : ℝ) * (P.c / P.β) ^ P.k (r + 1)) ≤ ε_step)
    {st₀ : TreeState α} (hst₀ : st₀.Valid P) :
    stepUnresolved P 0 st₀ ≤
      ((largeEdges P st₀.𝒢).card : ℝ) *
        Real.exp (-(((P.T - (P.s - 1) : ℕ) : ℝ) * w_c)) *
        Real.exp (ε_step * (P.T : ℝ)) := by
  have _ := hsT
  let w : ℕ → ℝ := fun _ => w_c
  let minSt : ℕ → ℕ → ℕ := fun r b => r - (P.s - 1 - b)
  have hind : ∀ r ≤ P.T, ∀ st : TreeState α, st.Valid P →
      stepUnresolvedAux P r st ≤
        ∑ E ∈ largeEdges P st.𝒢,
          Real.exp (-((minSt r (bktIdx P E.card) : ℕ) : ℝ) * w_c) *
            stepSurvivalPotAux P w r st E := by
    intro r
    induction r with
    | zero =>
      intro _ st _
      simp only [stepUnresolvedAux, stepSurvivalPotAux, minSt, Nat.zero_sub, Nat.cast_zero,
        neg_zero, zero_mul, Real.exp_zero, one_mul]
      have hsum : ∑ E ∈ largeEdges P st.𝒢, (if E ∈ largeEdges P st.𝒢 then (1 : ℝ) else 0) =
          ((largeEdges P st.𝒢).card : ℝ) := by
        rw [Finset.sum_congr rfl fun E hE => if_pos hE]
        simp
      rw [hsum]
    | succ r ih =>
      intro hr st hst
      set t₀ := P.T - (r + 1)
      have ht₀_lt : t₀ < P.T := by omega
      have hr_le : r ≤ P.T := by omega
      set ρ_t := linDensity P.ρ₀ P.σ P.T t₀
      set γ_tp1 := linGamma P.σ P.T (t₀ + 1)
      have hρt0 : 0 < ρ_t := linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht₀_lt)
      have hρt1 : ρ_t < 1 := linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht₀_lt)
      have hγ0 : 0 < γ_tp1 :=
        linGamma_pos P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t₀) (Nat.succ_le_of_lt ht₀_lt)
      have hγ1 : γ_tp1 < 1 :=
        linGamma_lt_one P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t₀) (Nat.succ_le_of_lt ht₀_lt)
      have hleaf_step : ∀ A ∈ indepSets st.V st.ℋ, ∀ ℓ ∈ stepOuterLeaves P t₀ st A,
          ℓ.prob * stepUnresolvedAux P r (stepNextState P t₀ st A ℓ) ≤
            ∑ E ∈ largeEdges P st.𝒢,
              Real.exp (-((minSt (r + 1) (bktIdx P E.card) : ℕ) : ℝ) * w_c) *
                (match stepLeafMap P t₀ st A ℓ E with
                  | none => 0
                  | some X' =>
                    if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                      ℓ.prob *
                        (if bktIdx P X'.card = bktIdx P E.card then Real.exp w_c else 1) *
                        stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
                    else 0) := by
        intro A hA ℓ hℓ
        have hvalid : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t₀ < P.T :=
          ⟨hst.2.1, hA, ht₀_lt⟩
        have hℓT : ℓ ∈ (stepOuterTree P t₀ st A hvalid).leaves := by
          rwa [stepOuterLeaves_eq P t₀ st A hvalid] at hℓ
        have hp0 : 0 ≤ ℓ.prob := ((stepOuterTree P t₀ st A hvalid).prob_pos ℓ hℓT).le
        set st' := stepNextState P t₀ st A ℓ
        have hst' := stepNextState_valid P ht₀_lt hst hA hℓ
        have hih := ih hr_le st' hst'
        -- Map each F' ∈ largeEdges P st'.𝒢 to a preimage E ∈ largeEdges P st.𝒢
        classical
        have hpre_ex : ∀ F' ∈ largeEdges P st'.𝒢,
            ∃ E ∈ largeEdges P st.𝒢, stepLeafMap P t₀ st A ℓ E = some F' := by
          intro F' hF'
          rcases Finset.mem_filter.1 hF' with ⟨hF'𝒢, hF'gt⟩
          rcases Finset.mem_biUnion.1 hF'𝒢 with ⟨E, hE, hmem⟩
          cases hmap : stepLeafMap P t₀ st A ℓ E with
          | none => simp [hmap] at hmem
          | some G =>
            simp only [hmap, Finset.mem_singleton] at hmem
            rw [← hmem] at hmap
            have hsub := stepLeafMap_subset P t₀ st A ℓ E F' hmap
            have hEgt : P.k P.s < E.card := lt_of_lt_of_le hF'gt (Finset.card_le_card hsub)
            exact ⟨E, Finset.mem_filter.2 ⟨hE, hEgt⟩, hmap⟩
        let pre : Finset α → Finset α := fun F' =>
          if h : F' ∈ largeEdges P st'.𝒢 then (hpre_ex F' h).choose else ∅
        have hpre_mem : ∀ F' ∈ largeEdges P st'.𝒢, pre F' ∈ largeEdges P st.𝒢 := by
          intro F' hF'
          simpa [pre, hF'] using (hpre_ex F' hF').choose_spec.1
        have hpre_map : ∀ F' ∈ largeEdges P st'.𝒢, stepLeafMap P t₀ st A ℓ (pre F') = some F' := by
          intro F' hF'
          simpa [pre, hF'] using (hpre_ex F' hF').choose_spec.2
        have hpre_inj : Set.InjOn pre (largeEdges P st'.𝒢) := by
          intro F₁ hF₁ F₂ hF₂ heq
          have h1 := hpre_map F₁ hF₁
          have h2 := hpre_map F₂ hF₂
          rw [heq] at h1
          exact Option.some.inj (h1.symm.trans h2)
        let gE : Finset α → ℝ := fun E =>
          Real.exp (-((minSt (r + 1) (bktIdx P E.card) : ℕ) : ℝ) * w_c) *
            (match stepLeafMap P t₀ st A ℓ E with
              | none => 0
              | some X' =>
                if X' ∈ largeEdges P st'.𝒢 then
                  ℓ.prob *
                    (if bktIdx P X'.card = bktIdx P E.card then Real.exp w_c else 1) *
                    stepSurvivalPotAux P w r st' X'
                else 0)
        have hgE_nn : ∀ E ∈ largeEdges P st.𝒢, 0 ≤ gE E := by
          intro E _
          dsimp only [gE]
          refine mul_nonneg (Real.exp_pos _).le ?_
          cases stepLeafMap P t₀ st A ℓ E with
          | none => exact le_rfl
          | some X' =>
            dsimp only
            split_ifs
            · exact mul_nonneg (mul_nonneg hp0 (Real.exp_pos _).le)
                (stepSurvivalPotAux_nonneg P w r hr_le st' hst' X')
            · exact mul_nonneg (mul_nonneg hp0 zero_le_one)
                (stepSurvivalPotAux_nonneg P w r hr_le st' hst' X')
            · exact le_rfl
        have hsum_img :
            ∑ F' ∈ largeEdges P st'.𝒢,
              ℓ.prob * (Real.exp (-((minSt r (bktIdx P F'.card) : ℕ) : ℝ) * w_c) *
                stepSurvivalPotAux P w r st' F') ≤
            ∑ E ∈ largeEdges P st.𝒢, gE E := by
          calc ∑ F' ∈ largeEdges P st'.𝒢,
                ℓ.prob * (Real.exp (-((minSt r (bktIdx P F'.card) : ℕ) : ℝ) * w_c) *
                  stepSurvivalPotAux P w r st' F')
              ≤ ∑ F' ∈ largeEdges P st'.𝒢, gE (pre F') := by
                refine Finset.sum_le_sum fun F' hF' => ?_
                have hE_mem := hpre_mem F' hF'
                have hmap := hpre_map F' hF'
                have hsub := stepLeafMap_subset P t₀ st A ℓ (pre F') F' hmap
                have hEle0 : (pre F').card ≤ P.k 0 :=
                  hst.2.2.2.1 (pre F') (Finset.mem_filter.1 hE_mem).1
                have hF'le0 : F'.card ≤ P.k 0 := (Finset.card_le_card hsub).trans hEle0
                have hb_lt : bktIdx P (pre F').card < P.s :=
                  (bktIdx_lt_iff P hEle0).2 (Finset.mem_filter.1 hE_mem).2
                have hb'_lt : bktIdx P F'.card < P.s :=
                  (bktIdx_lt_iff P hF'le0).2 (Finset.mem_filter.1 hF').2
                have hble : bktIdx P (pre F').card ≤ bktIdx P F'.card :=
                  bktIdx_anti P (Finset.card_le_card hsub) hEle0
                have hpot_nn := stepSurvivalPotAux_nonneg P w r hr_le st' hst' F'
                dsimp only [gE]
                simp only [hmap, hF', ↓reduceIte]
                by_cases hsame : bktIdx P F'.card = bktIdx P (pre F').card
                · rw [if_pos hsame]
                  have hst_le : minSt (r + 1) (bktIdx P (pre F').card) ≤
                      minSt r (bktIdx P F'.card) + 1 := by
                    dsimp only [minSt]; rw [hsame]; omega
                  have hexp_le : Real.exp (-((minSt r (bktIdx P F'.card) : ℕ) : ℝ) * w_c) ≤
                      Real.exp (-((minSt (r + 1) (bktIdx P (pre F').card) : ℕ) : ℝ) * w_c) *
                        Real.exp w_c := by
                    rw [← Real.exp_add]
                    apply Real.exp_le_exp.2
                    have hcast : ((minSt (r + 1) (bktIdx P (pre F').card) : ℕ) : ℝ) ≤
                        ((minSt r (bktIdx P F'.card) : ℕ) : ℝ) + 1 := by exact_mod_cast hst_le
                    nlinarith
                  have hmul := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hexp_le hp0) hpot_nn
                  linarith
                · rw [if_neg hsame, mul_one]
                  have hblt : bktIdx P (pre F').card < bktIdx P F'.card :=
                    lt_of_le_of_ne hble (Ne.symm hsame)
                  have hst_le : minSt (r + 1) (bktIdx P (pre F').card) ≤
                      minSt r (bktIdx P F'.card) := by
                    dsimp only [minSt]; omega
                  have hexp_le : Real.exp (-((minSt r (bktIdx P F'.card) : ℕ) : ℝ) * w_c) ≤
                      Real.exp (-((minSt (r + 1) (bktIdx P (pre F').card) : ℕ) : ℝ) * w_c) := by
                    apply Real.exp_le_exp.2
                    have hcast : ((minSt (r + 1) (bktIdx P (pre F').card) : ℕ) : ℝ) ≤
                        ((minSt r (bktIdx P F'.card) : ℕ) : ℝ) := by exact_mod_cast hst_le
                    nlinarith
                  have hmul := mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hexp_le hp0) hpot_nn
                  linarith
            _ = ∑ E ∈ (largeEdges P st'.𝒢).image pre, gE E :=
                (Finset.sum_image hpre_inj).symm
            _ ≤ ∑ E ∈ largeEdges P st.𝒢, gE E :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hpre_mem)
                  (fun E hE _ => hgE_nn E hE)
        calc ℓ.prob * stepUnresolvedAux P r st'
            ≤ ℓ.prob * ∑ F' ∈ largeEdges P st'.𝒢,
                Real.exp (-((minSt r (bktIdx P F'.card) : ℕ) : ℝ) * w_c) *
                  stepSurvivalPotAux P w r st' F' := mul_le_mul_of_nonneg_left hih hp0
          _ = ∑ F' ∈ largeEdges P st'.𝒢,
                ℓ.prob * (Real.exp (-((minSt r (bktIdx P F'.card) : ℕ) : ℝ) * w_c) *
                  stepSurvivalPotAux P w r st' F') := Finset.mul_sum _ _ _
          _ ≤ _ := hsum_img
      -- Average hleaf_step over ℓ and A
      have havgA : ∀ A ∈ indepSets st.V st.ℋ,
          ((stepOuterLeaves P t₀ st A).map fun ℓ =>
            ℓ.prob * stepUnresolvedAux P r (stepNextState P t₀ st A ℓ)).sum ≤
          ∑ E ∈ largeEdges P st.𝒢,
            Real.exp (-((minSt (r + 1) (bktIdx P E.card) : ℕ) : ℝ) * w_c) *
              ((stepOuterLeaves P t₀ st A).map fun ℓ =>
                match stepLeafMap P t₀ st A ℓ E with
                | none => 0
                | some X' =>
                  if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                    ℓ.prob *
                      (if bktIdx P X'.card = bktIdx P E.card then Real.exp w_c else 1) *
                      stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
                  else 0).sum := by
        intro A hA
        calc ((stepOuterLeaves P t₀ st A).map fun ℓ =>
              ℓ.prob * stepUnresolvedAux P r (stepNextState P t₀ st A ℓ)).sum
            ≤ ((stepOuterLeaves P t₀ st A).map fun ℓ =>
                ∑ E ∈ largeEdges P st.𝒢,
                  Real.exp (-((minSt (r + 1) (bktIdx P E.card) : ℕ) : ℝ) * w_c) *
                    (match stepLeafMap P t₀ st A ℓ E with
                      | none => 0
                      | some X' =>
                        if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                          ℓ.prob *
                            (if bktIdx P X'.card = bktIdx P E.card then Real.exp w_c else 1) *
                            stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
                        else 0)).sum :=
              list_map_sum_le_sum _ _ _ fun ℓ hℓ => hleaf_step A hA ℓ hℓ
          _ = ∑ E ∈ largeEdges P st.𝒢,
                ((stepOuterLeaves P t₀ st A).map fun ℓ =>
                  Real.exp (-((minSt (r + 1) (bktIdx P E.card) : ℕ) : ℝ) * w_c) *
                    (match stepLeafMap P t₀ st A ℓ E with
                      | none => 0
                      | some X' =>
                        if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                          ℓ.prob *
                            (if bktIdx P X'.card = bktIdx P E.card then Real.exp w_c else 1) *
                            stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
                        else 0)).sum := list_map_sum_finset_sum _ _ _
          _ = _ := Finset.sum_congr rfl fun E _ => list_map_mul_left_sum _ _ _
      calc stepUnresolvedAux P (r + 1) st
          ≤ ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
              ∑ E ∈ largeEdges P st.𝒢,
                Real.exp (-((minSt (r + 1) (bktIdx P E.card) : ℕ) : ℝ) * w_c) *
                  ((stepOuterLeaves P t₀ st A).map fun ℓ =>
                    match stepLeafMap P t₀ st A ℓ E with
                    | none => 0
                    | some X' =>
                      if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                        ℓ.prob *
                          (if bktIdx P X'.card = bktIdx P E.card then Real.exp w_c else 1) *
                          stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
                      else 0).sum := by
            refine Finset.sum_le_sum fun A hA =>
              mul_le_mul_of_nonneg_left (havgA A hA)
                (thinLaw_nonneg hst.2.1.1 hρt0 hρt1 hγ0 hγ1 A)
        _ = ∑ E ∈ largeEdges P st.𝒢,
              Real.exp (-((minSt (r + 1) (bktIdx P E.card) : ℕ) : ℝ) * w_c) *
                stepSurvivalPotAux P w (r + 1) st E := by
            trans (∑ A ∈ indepSets st.V st.ℋ, ∑ E ∈ largeEdges P st.𝒢,
              thinLaw st.V st.ℋ ρ_t γ_tp1 A *
                (Real.exp (-((minSt (r + 1) (bktIdx P E.card) : ℕ) : ℝ) * w_c) *
                  ((stepOuterLeaves P t₀ st A).map fun ℓ =>
                    match stepLeafMap P t₀ st A ℓ E with
                    | none => 0
                    | some X' =>
                      if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                        ℓ.prob *
                          (if bktIdx P X'.card = bktIdx P E.card then Real.exp w_c else 1) *
                          stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
                      else 0).sum))
            · refine Finset.sum_congr rfl fun A _ => Finset.mul_sum _ _ _
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun E _ => ?_
              rw [show stepSurvivalPotAux P w (r + 1) st E =
                  ∑ A ∈ indepSets st.V st.ℋ, thinLaw st.V st.ℋ ρ_t γ_tp1 A *
                    ((stepOuterLeaves P t₀ st A).map fun ℓ =>
                      match stepLeafMap P t₀ st A ℓ E with
                      | none => 0
                      | some X' =>
                        if X' ∈ largeEdges P (stepNextState P t₀ st A ℓ).𝒢 then
                          ℓ.prob *
                            (if bktIdx P X'.card = bktIdx P E.card then Real.exp w_c else 1) *
                            stepSurvivalPotAux P w r (stepNextState P t₀ st A ℓ) X'
                        else 0).sum from rfl]
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun A _ => by ring
  have h0 := hind P.T le_rfl st₀ hst₀
  have hU0 : stepUnresolved P 0 st₀ = stepUnresolvedAux P P.T st₀ := by simp [stepUnresolved]
  rw [hU0]
  calc stepUnresolvedAux P P.T st₀
      ≤ ∑ E ∈ largeEdges P st₀.𝒢,
          Real.exp (-((minSt P.T (bktIdx P E.card) : ℕ) : ℝ) * w_c) *
            stepSurvivalPotAux P w P.T st₀ E := h0
    _ ≤ ∑ _E ∈ largeEdges P st₀.𝒢,
          Real.exp (-(((P.T - (P.s - 1) : ℕ) : ℝ) * w_c)) *
            Real.exp (ε_step * (P.T : ℝ)) := by
        refine Finset.sum_le_sum fun E _ => ?_
        have hmin_ge : P.T - (P.s - 1) ≤ minSt P.T (bktIdx P E.card) := by
          dsimp only [minSt]; omega
        have hexp1 : Real.exp (-((minSt P.T (bktIdx P E.card) : ℕ) : ℝ) * w_c) ≤
            Real.exp (-(((P.T - (P.s - 1) : ℕ) : ℝ) * w_c)) := by
          apply Real.exp_le_exp.2
          have hcast : ((P.T - (P.s - 1) : ℕ) : ℝ) ≤ ((minSt P.T (bktIdx P E.card) : ℕ) : ℝ) :=
            Nat.cast_le.2 hmin_ge
          nlinarith
        have hpot : stepSurvivalPotAux P w P.T st₀ E ≤ Real.exp (ε_step * (P.T : ℝ)) := by
          simpa [stepSurvivalPot] using survival_pot_le_exp P w ε_step hε0 hstall (t := 0)
            (Nat.zero_le P.T) hst₀ (X := E)
        exact mul_le_mul hexp1 hpot (stepSurvivalPotAux_nonneg P w P.T le_rfl st₀ hst₀ E)
          (Real.exp_pos _).le
    _ = ((largeEdges P st₀.𝒢).card : ℝ) *
          Real.exp (-(((P.T - (P.s - 1) : ℕ) : ℝ) * w_c)) *
          Real.exp (ε_step * (P.T : ℝ)) := by
        simp only [Finset.sum_const, nsmul_eq_mul, mul_assoc]

/-! ## Private Finite-Tree Trajectory Unfolding for Step 4c (Abel Stall) -/

private noncomputable def traceState (P : PassSpec α) :
    ℕ → TreeState α → List (Finset α × OuterLeaf α) → TreeState α
  | _, st, [] => st
  | t, st, (A, ℓ) :: rest => traceState P (t + 1) (stepNextState P t st A ℓ) rest

private lemma traceState_append (P : PassSpec α) (t : ℕ) (st : TreeState α)
    (ω₁ ω₂ : List (Finset α × OuterLeaf α)) :
    traceState P t st (ω₁ ++ ω₂) = traceState P (t + ω₁.length) (traceState P t st ω₁) ω₂ := by
  induction ω₁ generalizing t st with
  | nil => simp [traceState]
  | cons a rest ih =>
    rcases a with ⟨A, ℓ⟩
    simp only [List.cons_append, traceState, List.length_cons]
    rw [ih (t + 1) (stepNextState P t st A ℓ)]
    congr 1
    omega

private noncomputable def traceStallWeight (P : PassSpec α) (w : ℕ → ℝ) :
    ℕ → TreeState α → Finset α → List (Finset α × OuterLeaf α) → ℝ
  | _, st, X, [] => if X ∈ largeEdges P st.𝒢 then 1 else 0
  | t, st, X, (A, ℓ) :: rest =>
    match stepLeafMap P t st A ℓ X with
    | none => 0
    | some X' =>
      if X' ∈ largeEdges P (stepNextState P t st A ℓ).𝒢 then
        (if bktIdx P X'.card = bktIdx P X.card then Real.exp (w (bktIdx P X.card)) else 1) *
          traceStallWeight P w (t + 1) (stepNextState P t st A ℓ) X' rest
      else 0

private lemma traceStallWeight_nonneg (P : PassSpec α) (w : ℕ → ℝ) :
    ∀ (t : ℕ) (st : TreeState α) (X : Finset α) (ω : List (Finset α × OuterLeaf α)),
      0 ≤ traceStallWeight P w t st X ω := by
  intro t st X ω
  induction ω generalizing t st X with
  | nil =>
    simp only [traceStallWeight]
    split_ifs <;> norm_num
  | cons a rest ih =>
    rcases a with ⟨A, ℓ⟩
    simp only [traceStallWeight]
    cases stepLeafMap P t st A ℓ X with
    | none => exact le_rfl
    | some X' =>
      dsimp only
      split_ifs
      · exact mul_nonneg (Real.exp_pos _).le (ih _ _ _)
      · exact mul_nonneg zero_le_one (ih _ _ _)
      · exact le_rfl

private noncomputable def traceEdge (P : PassSpec α) :
    ℕ → TreeState α → Finset α → List (Finset α × OuterLeaf α) → Option (Finset α)
  | _, _, X, [] => some X
  | t, st, X, (A, ℓ) :: rest =>
    match stepLeafMap P t st A ℓ X with
    | none => none
    | some X' => traceEdge P (t + 1) (stepNextState P t st A ℓ) X' rest

private noncomputable def trajListAt (P : PassSpec α) :
    ℕ → ℕ → TreeState α → List (ℝ × List (Finset α × OuterLeaf α))
  | 0, _, _ => [(1, [])]
  | k + 1, t, st =>
    let ρ_t := linDensity P.ρ₀ P.σ P.T t
    let γ_tp1 := linGamma P.σ P.T (t + 1)
    (indepSets st.V st.ℋ).toList.flatMap fun A =>
      (stepOuterLeaves P t st A).flatMap fun ℓ =>
        (trajListAt P k (t + 1) (stepNextState P t st A ℓ)).map fun pω =>
          (thinLaw st.V st.ℋ ρ_t γ_tp1 A * ℓ.prob * pω.1, (A, ℓ) :: pω.2)

private lemma list_flatMap_map_sum {β γ : Type*} (L : List β) (f : β → List γ) (g : γ → ℝ) :
    ((L.flatMap f).map g).sum = (L.map fun x => ((f x).map g).sum).sum := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ih]

private lemma finset_toList_map_sum {β : Type*} (s : Finset β) (f : β → ℝ) :
    (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
  rfl

private lemma trajListAt_inv (P : PassSpec α) :
    ∀ (k t : ℕ) (st : TreeState α), t + k ≤ P.T → st.Valid P →
      ∀ pω ∈ trajListAt P k t st,
        0 ≤ pω.1 ∧ pω.2.length = k ∧ ∀ m ≤ k, (traceState P t st (pω.2.take m)).Valid P := by
  intro k
  induction k with
  | zero =>
    intro t st _ hst pω hpω
    simp only [trajListAt, List.mem_singleton] at hpω
    subst hpω
    refine ⟨zero_le_one, rfl, fun m hm => ?_⟩
    have hm0 : m = 0 := by omega
    subst hm0
    simpa [traceState] using hst
  | succ k ih =>
    intro t st htk hst pω hpω
    have ht_lt : t < P.T := by omega
    set ρ_t := linDensity P.ρ₀ P.σ P.T t
    set γ_tp1 := linGamma P.σ P.T (t + 1)
    have hρt0 : 0 < ρ_t := linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht_lt)
    have hρt1 : ρ_t < 1 := linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht_lt)
    have hγ0 : 0 < γ_tp1 :=
      linGamma_pos P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t) (Nat.succ_le_of_lt ht_lt)
    have hγ1 : γ_tp1 < 1 :=
      linGamma_lt_one P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t) (Nat.succ_le_of_lt ht_lt)
    simp only [trajListAt, List.mem_flatMap, List.mem_map] at hpω
    rcases hpω with ⟨A, hA_list, ℓ, hℓ, pω', hpω', rfl⟩
    have hA : A ∈ indepSets st.V st.ℋ := Finset.mem_toList.1 hA_list
    have hst' := stepNextState_valid P ht_lt hst hA hℓ
    rcases ih (t + 1) (stepNextState P t st A ℓ) (by omega) hst' pω' hpω' with ⟨hp', hlen', hval'⟩
    have hvalid : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t < P.T :=
      ⟨hst.2.1, hA, ht_lt⟩
    have hℓT : ℓ ∈ (stepOuterTree P t st A hvalid).leaves := by
      rwa [stepOuterLeaves_eq P t st A hvalid] at hℓ
    have hlaw_nn := thinLaw_nonneg hst.2.1.1 hρt0 hρt1 hγ0 hγ1 A
    have hℓp_nn : 0 ≤ ℓ.prob := ((stepOuterTree P t st A hvalid).prob_pos ℓ hℓT).le
    refine ⟨mul_nonneg (mul_nonneg hlaw_nn hℓp_nn) hp', by simp [hlen'], fun m hm => ?_⟩
    cases m with
    | zero => simpa [traceState] using hst
    | succ m' =>
      simp only [List.take_succ_cons, traceState]
      exact hval' m' (by omega)

private lemma trajListAt_sum_prob (P : PassSpec α) :
    ∀ (k t : ℕ) (st : TreeState α), t + k ≤ P.T → st.Valid P →
      ((trajListAt P k t st).map Prod.fst).sum = 1 := by
  intro k
  induction k with
  | zero =>
    intro t st _ _
    simp [trajListAt]
  | succ k ih =>
    intro t st htk hst
    have ht_lt : t < P.T := by omega
    set ρ_t := linDensity P.ρ₀ P.σ P.T t
    set γ_tp1 := linGamma P.σ P.T (t + 1)
    have hρt0 : 0 < ρ_t := linDensity_pos P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht_lt)
    have hρt1 : ρ_t < 1 := linDensity_lt_one P.hρ0 P.hρ1 P.hσ0 P.hσ1 P.hT1 (le_of_lt ht_lt)
    have hγ0 : 0 < γ_tp1 :=
      linGamma_pos P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t) (Nat.succ_le_of_lt ht_lt)
    have hγ1 : γ_tp1 < 1 :=
      linGamma_lt_one P.hσ0 P.hσ1 P.hT1 (Nat.succ_pos t) (Nat.succ_le_of_lt ht_lt)
    simp only [trajListAt]
    rw [list_flatMap_map_sum, finset_toList_map_sum]
    have hinner : ∀ A ∈ indepSets st.V st.ℋ,
        (((stepOuterLeaves P t st A).flatMap fun ℓ =>
          (trajListAt P k (t + 1) (stepNextState P t st A ℓ)).map fun pω =>
            (thinLaw st.V st.ℋ ρ_t γ_tp1 A * ℓ.prob * pω.1, (A, ℓ) :: pω.2)).map Prod.fst).sum =
        thinLaw st.V st.ℋ ρ_t γ_tp1 A := by
      intro A hA
      rw [list_flatMap_map_sum]
      have hvalid : IsAntichainOn st.V st.ℋ ∧ A ∈ indepSets st.V st.ℋ ∧ t < P.T :=
        ⟨hst.2.1, hA, ht_lt⟩
      have hleaf : ∀ ℓ ∈ stepOuterLeaves P t st A,
          (((trajListAt P k (t + 1) (stepNextState P t st A ℓ)).map fun pω =>
            (thinLaw st.V st.ℋ ρ_t γ_tp1 A * ℓ.prob * pω.1, (A, ℓ) :: pω.2)).map Prod.fst).sum =
          thinLaw st.V st.ℋ ρ_t γ_tp1 A * ℓ.prob := by
        intro ℓ hℓ
        rw [List.map_map]
        have heq : (Prod.fst ∘ fun pω : ℝ × List (Finset α × OuterLeaf α) =>
              (thinLaw st.V st.ℋ ρ_t γ_tp1 A * ℓ.prob * pω.1, (A, ℓ) :: pω.2)) =
            (fun pω => (thinLaw st.V st.ℋ ρ_t γ_tp1 A * ℓ.prob) * pω.1) := rfl
        rw [heq, list_map_mul_left_sum, ih (t + 1) (stepNextState P t st A ℓ) (by omega)
          (stepNextState_valid P ht_lt hst hA hℓ), mul_one]
      rw [List.map_congr_left hleaf, list_map_mul_left_sum,
        stepOuterLeaves_eq P t st A hvalid, (stepOuterTree P t st A hvalid).sum_prob, mul_one]
    rw [Finset.sum_congr rfl hinner]
    exact sum_thinLaw hst.2.1.1 hρt0 hρt1 hγ0 hγ1

private lemma stepUnresolvedAux_eq_trajListAt (P : PassSpec α) :
    ∀ (r : ℕ), r ≤ P.T → ∀ (st : TreeState α),
      stepUnresolvedAux P r st =
        ((trajListAt P r (P.T - r) st).map fun pω =>
          pω.1 * ((largeEdges P (traceState P (P.T - r) st pω.2).𝒢).card : ℝ)).sum := by
  intro r
  induction r with
  | zero =>
    intro _ st
    simp [stepUnresolvedAux, trajListAt, traceState]
  | succ r ih =>
    intro hr st
    set t := P.T - (r + 1)
    have htp1 : t + 1 = P.T - r := by omega
    simp only [trajListAt]
    rw [list_flatMap_map_sum, finset_toList_map_sum]
    rw [show stepUnresolvedAux P (r + 1) st =
        ∑ A ∈ indepSets st.V st.ℋ,
          thinLaw st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) A *
            ((stepOuterLeaves P t st A).map fun ℓ =>
              ℓ.prob * stepUnresolvedAux P r (stepNextState P t st A ℓ)).sum from rfl]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [list_flatMap_map_sum, ← list_map_mul_left_sum]
    congr 1
    refine List.map_congr_left fun ℓ _ => ?_
    rw [List.map_map, ih (by omega) (stepNextState P t st A ℓ)]
    rw [← htp1, ← list_map_mul_left_sum, ← list_map_mul_left_sum]
    congr 1
    refine List.map_congr_left fun pω _ => ?_
    dsimp only [Function.comp_def, traceState]
    ring

private lemma stepSurvivalPotAux_eq_trajListAt (P : PassSpec α) (w : ℕ → ℝ) :
    ∀ (r : ℕ), r ≤ P.T → ∀ (st : TreeState α) (X : Finset α),
      stepSurvivalPotAux P w r st X =
        ((trajListAt P r (P.T - r) st).map fun pω =>
          pω.1 * traceStallWeight P w (P.T - r) st X pω.2).sum := by
  intro r
  induction r with
  | zero =>
    intro _ st X
    simp [stepSurvivalPotAux, trajListAt, traceStallWeight]
  | succ r ih =>
    intro hr st X
    set t := P.T - (r + 1)
    have htp1 : t + 1 = P.T - r := by omega
    simp only [trajListAt]
    rw [list_flatMap_map_sum, finset_toList_map_sum]
    rw [show stepSurvivalPotAux P w (r + 1) st X =
        ∑ A ∈ indepSets st.V st.ℋ,
          thinLaw st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) A *
            ((stepOuterLeaves P t st A).map fun ℓ =>
              match stepLeafMap P t st A ℓ X with
              | none => 0
              | some X' =>
                if X' ∈ largeEdges P (stepNextState P t st A ℓ).𝒢 then
                  ℓ.prob *
                    (if bktIdx P X'.card = bktIdx P X.card then Real.exp (w (bktIdx P X.card)) else 1) *
                    stepSurvivalPotAux P w r (stepNextState P t st A ℓ) X'
                else 0).sum from rfl]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [list_flatMap_map_sum, ← list_map_mul_left_sum]
    congr 1
    refine List.map_congr_left fun ℓ _ => ?_
    rw [List.map_map]
    cases hleaf : stepLeafMap P t st A ℓ X with
    | none =>
      have h0 : List.map ((fun pω : ℝ × List (Finset α × OuterLeaf α) =>
            pω.1 * traceStallWeight P w t st X pω.2) ∘
          fun pω => (thinLaw st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) A *
            ℓ.prob * pω.1, (A, ℓ) :: pω.2))
          (trajListAt P r (t + 1) (stepNextState P t st A ℓ)) =
          List.map (fun _ => (0 : ℝ)) (trajListAt P r (t + 1) (stepNextState P t st A ℓ)) := by
        refine List.map_congr_left fun pω _ => ?_
        simp [Function.comp_def, traceStallWeight, hleaf]
      rw [h0]
      simp
    | some X' =>
      dsimp only
      by_cases hlg : X' ∈ largeEdges P (stepNextState P t st A ℓ).𝒢
      · rw [if_pos hlg, ih (by omega) (stepNextState P t st A ℓ) X', ← htp1]
        rw [← list_map_mul_left_sum, ← list_map_mul_left_sum]
        congr 1
        refine List.map_congr_left fun pω _ => ?_
        simp only [Function.comp_def, traceStallWeight, hleaf, hlg, ↓reduceIte]
        ring
      · rw [if_neg hlg]
        have h0 : List.map ((fun pω : ℝ × List (Finset α × OuterLeaf α) =>
              pω.1 * traceStallWeight P w t st X pω.2) ∘
            fun pω => (thinLaw st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) A *
              ℓ.prob * pω.1, (A, ℓ) :: pω.2))
            (trajListAt P r (t + 1) (stepNextState P t st A ℓ)) =
            List.map (fun _ => (0 : ℝ)) (trajListAt P r (t + 1) (stepNextState P t st A ℓ)) := by
          refine List.map_congr_left fun pω _ => ?_
          simp [Function.comp_def, traceStallWeight, hleaf, hlg]
        rw [h0]
        simp

private lemma trajListAt_split (P : PassSpec α) :
    ∀ (k₁ k₂ t : ℕ) (st : TreeState α) (f : List (Finset α × OuterLeaf α) → ℝ),
      ((trajListAt P (k₁ + k₂) t st).map fun pω => pω.1 * f pω.2).sum =
        ((trajListAt P k₁ t st).map fun pω₁ =>
          pω₁.1 * ((trajListAt P k₂ (t + k₁) (traceState P t st pω₁.2)).map fun pω₂ =>
            pω₂.1 * f (pω₁.2 ++ pω₂.2)).sum).sum := by
  intro k₁
  induction k₁ with
  | zero =>
    intro k₂ t st f
    simp [trajListAt, traceState]
  | succ k₁ ih =>
    intro k₂ t st f
    have hadd : k₁ + 1 + k₂ = (k₁ + k₂) + 1 := by omega
    rw [hadd]
    simp only [trajListAt]
    rw [list_flatMap_map_sum, list_flatMap_map_sum]
    congr 1
    refine List.map_congr_left fun A _ => ?_
    rw [list_flatMap_map_sum, list_flatMap_map_sum]
    congr 1
    refine List.map_congr_left fun ℓ _ => ?_
    rw [List.map_map, List.map_map]
    set c := thinLaw st.V st.ℋ (linDensity P.ρ₀ P.σ P.T t) (linGamma P.σ P.T (t + 1)) A * ℓ.prob
    have hL :
        (List.map ((fun pω : ℝ × List (Finset α × OuterLeaf α) => pω.1 * f pω.2) ∘
          fun pω => (c * pω.1, (A, ℓ) :: pω.2))
          (trajListAt P (k₁ + k₂) (t + 1) (stepNextState P t st A ℓ))).sum =
        c * ((trajListAt P (k₁ + k₂) (t + 1) (stepNextState P t st A ℓ)).map
          fun pω => pω.1 * f ((A, ℓ) :: pω.2)).sum := by
      rw [← list_map_mul_left_sum]
      congr 1
      refine List.map_congr_left fun pω _ => by dsimp only [Function.comp_def]; ring
    have hR :
        (List.map ((fun pω₁ : ℝ × List (Finset α × OuterLeaf α) =>
          pω₁.1 * ((trajListAt P k₂ (t + (k₁ + 1)) (traceState P t st pω₁.2)).map fun pω₂ =>
            pω₂.1 * f (pω₁.2 ++ pω₂.2)).sum) ∘
          fun pω₁ => (c * pω₁.1, (A, ℓ) :: pω₁.2))
          (trajListAt P k₁ (t + 1) (stepNextState P t st A ℓ))).sum =
        c * ((trajListAt P k₁ (t + 1) (stepNextState P t st A ℓ)).map fun pω₁ =>
          pω₁.1 * ((trajListAt P k₂ (t + 1 + k₁)
            (traceState P (t + 1) (stepNextState P t st A ℓ) pω₁.2)).map fun pω₂ =>
            pω₂.1 * f ((A, ℓ) :: (pω₁.2 ++ pω₂.2))).sum).sum := by
      rw [← list_map_mul_left_sum]
      congr 1
      refine List.map_congr_left fun pω₁ _ => ?_
      have hidx : t + (k₁ + 1) = t + 1 + k₁ := by omega
      simp only [Function.comp_def, traceState, List.cons_append, hidx]
      ring
    rw [hL, hR, ih k₂ (t + 1) (stepNextState P t st A ℓ) (fun ω => f ((A, ℓ) :: ω))]

private lemma exists_ancestor_chain (P : PassSpec α) (st₀ : TreeState α)
    (ω : List (Finset α × OuterLeaf α)) :
    ∀ (m : ℕ) (hm : m ≤ ω.length),
      ∀ F ∈ largeEdges P (traceState P 0 st₀ (ω.take m)).𝒢,
        ∃ E : ℕ → Finset α,
          E m = F ∧
          (∀ t ≤ m, E t ∈ largeEdges P (traceState P 0 st₀ (ω.take t)).𝒢) ∧
          (∀ t (ht : t < m),
            stepLeafMap P t (traceState P 0 st₀ (ω.take t))
              (ω[t]'(lt_of_lt_of_le ht hm)).1
              (ω[t]'(lt_of_lt_of_le ht hm)).2 (E t) = some (E (t + 1))) := by
  intro m
  induction m with
  | zero =>
    intro _ F hF
    refine ⟨fun _ => F, rfl, fun t ht => ?_, fun t ht => absurd ht (Nat.not_lt_zero t)⟩
    have ht0 : t = 0 := by omega
    subst ht0
    exact hF
  | succ m ih =>
    intro hm F hF
    have hm_lt : m < ω.length := by omega
    have htake : ω.take (m + 1) = ω.take m ++ [ω[m]] := List.take_succ_eq_append_getElem hm_lt
    have hst_succ : traceState P 0 st₀ (ω.take (m + 1)) =
        stepNextState P m (traceState P 0 st₀ (ω.take m)) (ω[m]).1 (ω[m]).2 := by
      rw [htake, traceState_append]
      have hlen : (ω.take m).length = m := List.length_take_of_le (le_of_lt hm_lt)
      simp only [Nat.zero_add, hlen, traceState]
    rw [hst_succ] at hF
    rcases Finset.mem_filter.1 hF with ⟨hF𝒢, hFgt⟩
    rcases Finset.mem_biUnion.1 hF𝒢 with ⟨E_m, hEm𝒢, hmem⟩
    cases hmap : stepLeafMap P m (traceState P 0 st₀ (ω.take m)) (ω[m]).1 (ω[m]).2 E_m with
    | none => simp [hmap] at hmem
    | some G =>
      simp only [hmap, Finset.mem_singleton] at hmem
      rw [← hmem] at hmap
      have hsub := stepLeafMap_subset P m (traceState P 0 st₀ (ω.take m)) (ω[m]).1 (ω[m]).2 E_m F hmap
      have hEm_lg : E_m ∈ largeEdges P (traceState P 0 st₀ (ω.take m)).𝒢 :=
        Finset.mem_filter.2 ⟨hEm𝒢, lt_of_lt_of_le hFgt (Finset.card_le_card hsub)⟩
      rcases ih (le_of_lt hm_lt) E_m hEm_lg with ⟨E, hEm_eq, hE_lg, hE_step⟩
      let E' : ℕ → Finset α := fun t => if t ≤ m then E t else F
      refine ⟨E', by simp [E'], fun t ht => ?_, fun t ht => ?_⟩
      · by_cases htm : t ≤ m
        · simp only [E', htm, ↓reduceIte]
          exact hE_lg t htm
        · have ht_eq : t = m + 1 := by omega
          subst ht_eq
          simp only [E', Nat.not_succ_le_self, ↓reduceIte]
          rw [hst_succ]
          exact Finset.mem_filter.2 ⟨hF𝒢, hFgt⟩
      · by_cases htm : t < m
        · have ht1 : t + 1 ≤ m := by omega
          simp only [E', le_of_lt htm, ht1, ↓reduceIte]
          exact hE_step t htm
        · have ht_eq : t = m := by omega
          subst ht_eq
          simp only [E', le_rfl, ↓reduceIte, Nat.not_succ_le_self]
          rwa [hEm_eq]

private lemma traceEdge_of_chain (P : PassSpec α) (st₀ : TreeState α)
    (ω : List (Finset α × OuterLeaf α)) (E : ℕ → Finset α)
    (hstep : ∀ t (ht : t < ω.length),
      stepLeafMap P t (traceState P 0 st₀ (ω.take t)) (ω[t]).1 (ω[t]).2 (E t) = some (E (t + 1))) :
    ∀ k ≤ ω.length,
      traceEdge P (ω.length - k) (traceState P 0 st₀ (ω.take (ω.length - k)))
        (E (ω.length - k)) (ω.drop (ω.length - k)) = some (E ω.length) := by
  intro k
  induction k with
  | zero =>
    intro _
    simp [traceEdge]
  | succ k ih =>
    intro hk
    set t := ω.length - (k + 1)
    have ht_lt : t < ω.length := by omega
    have htp1 : t + 1 = ω.length - k := by omega
    have hdrop : ω.drop t = ω[t] :: ω.drop (t + 1) := List.drop_eq_getElem_cons ht_lt
    have htake : ω.take (t + 1) = ω.take t ++ [ω[t]] := List.take_succ_eq_append_getElem ht_lt
    have hst_succ : traceState P 0 st₀ (ω.take (t + 1)) =
        stepNextState P t (traceState P 0 st₀ (ω.take t)) (ω[t]).1 (ω[t]).2 := by
      rw [htake, traceState_append]
      have hlen : (ω.take t).length = t := List.length_take_of_le (le_of_lt ht_lt)
      simp only [Nat.zero_add, hlen, traceState]
    rw [hdrop]
    simp only [traceEdge]
    rw [hstep t ht_lt, ← hst_succ, htp1]
    exact ih (by omega)

private lemma traceStallWeight_of_chain (P : PassSpec α) (w : ℕ → ℝ) (st₀ : TreeState α)
    (ω : List (Finset α × OuterLeaf α)) (E : ℕ → Finset α)
    (hlg : ∀ t ≤ ω.length, E t ∈ largeEdges P (traceState P 0 st₀ (ω.take t)).𝒢)
    (hstep : ∀ t (ht : t < ω.length),
      stepLeafMap P t (traceState P 0 st₀ (ω.take t)) (ω[t]).1 (ω[t]).2 (E t) = some (E (t + 1))) :
    ∀ k ≤ ω.length,
      traceStallWeight P w (ω.length - k) (traceState P 0 st₀ (ω.take (ω.length - k)))
        (E (ω.length - k)) (ω.drop (ω.length - k)) =
      Real.exp (∑ t ∈ (Finset.Ico (ω.length - k) ω.length).filter
        (fun t => bktIdx P (E t).card = bktIdx P (E (t + 1)).card), w (bktIdx P (E t).card)) := by
  intro k
  induction k with
  | zero =>
    intro _
    have hmem : E ω.length ∈ largeEdges P (traceState P 0 st₀ ω).𝒢 := by
      simpa [List.take_length] using hlg ω.length le_rfl
    simp [traceStallWeight, hmem]
  | succ k ih =>
    intro hk
    set t := ω.length - (k + 1)
    have ht_lt : t < ω.length := by omega
    have htp1 : t + 1 = ω.length - k := by omega
    have hdrop : ω.drop t = ω[t] :: ω.drop (t + 1) := List.drop_eq_getElem_cons ht_lt
    have htake : ω.take (t + 1) = ω.take t ++ [ω[t]] := List.take_succ_eq_append_getElem ht_lt
    have hst_succ : traceState P 0 st₀ (ω.take (t + 1)) =
        stepNextState P t (traceState P 0 st₀ (ω.take t)) (ω[t]).1 (ω[t]).2 := by
      rw [htake, traceState_append]
      have hlen : (ω.take t).length = t := List.length_take_of_le (le_of_lt ht_lt)
      simp only [Nat.zero_add, hlen, traceState]
    have hIco : Finset.Ico t ω.length = insert t (Finset.Ico (t + 1) ω.length) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hdrop]
    simp only [traceStallWeight, hstep t ht_lt, ← hst_succ, hlg (t + 1) (Nat.succ_le_of_lt ht_lt),
      ↓reduceIte]
    rw [htp1, ih (by omega), ← htp1, hIco, Finset.filter_insert]
    by_cases hsame : bktIdx P (E (t + 1)).card = bktIdx P (E t).card
    · rw [if_pos hsame, if_pos hsame.symm, Finset.sum_insert (by simp), Real.exp_add]
    · rw [if_neg hsame, if_neg (Ne.symm hsame), one_mul]

/-- Generic Step 4c (Global regime closing via Lemma 4.2 Abel stall):
splitting every surviving trajectory at the first entry into its Abel-stall level $j'$. -/
theorem unresolved_le_of_abel_stall
    (P : PassSpec α) (w_fac Λ A ε_step : ℝ)
    (hw0 : 0 < w_fac) (hΛ : 0 < Λ) (hA : 0 < A) (hε0 : 0 ≤ ε_step)
    (hT_abel : ((P.s - 1 : ℕ) : ℝ) +
      A * Λ * Real.log (Real.exp 1 * (P.k 0 : ℝ) / (P.k (P.s - 1) : ℝ)) < (P.T : ℝ))
    (hstall : ∀ r < P.s,
      Real.exp (w_fac * (P.k r : ℝ)) *
        ((binomLe (P.k r) (P.k r - P.k (r + 1)) : ℝ) * (P.c / P.β) ^ P.k (r + 1)) ≤ ε_step)
    {st₀ : TreeState α} (hst₀ : st₀.Valid P) :
    stepUnresolved P 0 st₀ ≤
      ∑ t₀ ∈ Finset.range P.T, ∑ j' ∈ Finset.range P.s,
        (binomLe P.V₀.card (P.k j') : ℝ) *
          Real.exp (-(w_fac * A * (P.k j' : ℝ) * Λ)) *
          Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ)) := by
  classical
  let w : ℕ → ℝ := fun r => w_fac * (P.k r : ℝ)
  have hU0 : stepUnresolved P 0 st₀ =
      ((trajListAt P P.T 0 st₀).map fun pω =>
        pω.1 * ((largeEdges P (traceState P 0 st₀ pω.2).𝒢).card : ℝ)).sum := by
    simpa [stepUnresolved] using stepUnresolvedAux_eq_trajListAt P P.T le_rfl st₀
  -- Step 1: Pointwise bound on every valid length-T trajectory ω.
  have hpointwise : ∀ ω : List (Finset α × OuterLeaf α),
      ω.length = P.T →
      (∀ m ≤ P.T, (traceState P 0 st₀ (ω.take m)).Valid P) →
      ((largeEdges P (traceState P 0 st₀ ω).𝒢).card : ℝ) ≤
        ∑ t₀ ∈ Finset.range P.T, ∑ j' ∈ Finset.range P.s,
          ∑ E_star ∈ P.V₀.powerset.filter (fun S => S.card ≤ P.k j'),
            Real.exp (-(w_fac * A * (P.k j' : ℝ) * Λ)) *
              traceStallWeight P w t₀ (traceState P 0 st₀ (ω.take t₀)) E_star (ω.drop t₀) := by
    intro ω hlen hval
    have htakeT : ω.take P.T = ω := List.take_of_length_le hlen.le
    -- For each F_T ∈ largeEdges P (traceState P 0 st₀ ω).𝒢, extract (t₀, j', E_star).
    have hwit : ∀ F_T ∈ largeEdges P (traceState P 0 st₀ ω).𝒢,
        ∃ trip : ℕ × ℕ × Finset α,
          trip.1 ∈ Finset.range P.T ∧
          trip.2.1 ∈ Finset.range P.s ∧
          trip.2.2 ∈ P.V₀.powerset.filter (fun S => S.card ≤ P.k trip.2.1) ∧
          traceEdge P trip.1 (traceState P 0 st₀ (ω.take trip.1)) trip.2.2 (ω.drop trip.1) = some F_T ∧
          (1 : ℝ) ≤ Real.exp (-(w_fac * A * (P.k trip.2.1 : ℝ) * Λ)) *
            traceStallWeight P w trip.1 (traceState P 0 st₀ (ω.take trip.1)) trip.2.2 (ω.drop trip.1) := by
      intro F_T hFT
      have hFT' : F_T ∈ largeEdges P (traceState P 0 st₀ (ω.take P.T)).𝒢 := htakeT.symm ▸ hFT
      rcases exists_ancestor_chain P st₀ ω P.T hlen.symm.le F_T hFT' with ⟨E, hET, hElg, hEstep⟩
      let seq : ℕ → ℕ := fun t => bktIdx P (E t).card
      have hseq_le : ∀ t ≤ P.T, seq t < P.s := by
        intro t ht
        have hst_t := hval t ht
        have hEt := hElg t ht
        exact (bktIdx_lt_iff P (hst_t.2.2.2.1 (E t) (Finset.mem_filter.1 hEt).1)).2
          (Finset.mem_filter.1 hEt).2
      have hseq_mono : ∀ t < P.T, seq t ≤ seq (t + 1) := by
        intro t ht
        have hst_t := hval t (le_of_lt ht)
        have hEt_le0 := hst_t.2.2.2.1 (E t) (Finset.mem_filter.1 (hElg t (le_of_lt ht))).1
        have hsub := stepLeafMap_subset P t (traceState P 0 st₀ (ω.take t))
          (ω[t]'(by omega)).1 (ω[t]'(by omega)).2 (E t) (E (t + 1)) (hEstep t ht)
        exact bktIdx_anti P (Finset.card_le_card hsub) hEt_le0
      have hk_pos : ∀ r < P.s, (0 : ℝ) < (P.k r : ℝ) := fun r hr =>
        Nat.cast_pos.2 (Nat.lt_of_lt_of_le (Nat.lt_of_lt_of_le Nat.zero_lt_one P.hk_pos)
          (k_anti_of_le P (le_of_lt hr) le_rfl))
      have hk_dec : ∀ r, r + 1 < P.s → (P.k (r + 1) : ℝ) < (P.k r : ℝ) := fun r hr =>
        Nat.cast_lt.2 (P.hk_dec r (by omega))
      rcases abel_stall_lemma P.hs1 (fun r => (P.k r : ℝ)) hk_pos hk_dec hΛ hA seq
          hseq_le hseq_mono hT_abel with ⟨j', hj', hmj', htail⟩
      have hex_j' : ∃ t < P.T, seq t = j' := by
        rcases Finset.card_pos.1 (Nat.lt_of_lt_of_le Nat.zero_lt_one hmj') with ⟨t, ht⟩
        rcases Finset.mem_filter.1 ht with ⟨htr, hst1, _⟩
        exact ⟨t, Finset.mem_range.1 htr, hst1⟩
      let t₀ := Nat.find hex_j'
      have ht₀_spec := Nat.find_spec hex_j'
      have ht₀_lt : t₀ < P.T := ht₀_spec.1
      have hseq_t₀ : seq t₀ = j' := ht₀_spec.2
      have hEt₀_mem : E t₀ ∈ P.V₀.powerset.filter (fun S => S.card ≤ P.k j') := by
        have hst_t₀ := hval t₀ (le_of_lt ht₀_lt)
        have hEt₀_𝒢 : E t₀ ∈ (traceState P 0 st₀ (ω.take t₀)).𝒢 :=
          (Finset.mem_filter.1 (hElg t₀ (le_of_lt ht₀_lt))).1
        have hEt₀_V : E t₀ ⊆ P.V₀ :=
          (hst_t₀.2.1.1 (E t₀) (hst_t₀.2.2.1 hEt₀_𝒢)).2.trans hst_t₀.1
        have hEt₀_card : (E t₀).card ≤ P.k j' := by
          have hsp := bktIdx_spec P (hseq_le t₀ (le_of_lt ht₀_lt))
          simpa [seq, hseq_t₀] using hsp.2
        exact Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hEt₀_V, hEt₀_card⟩
      have htrace_eq : traceEdge P t₀ (traceState P 0 st₀ (ω.take t₀)) (E t₀) (ω.drop t₀) = some F_T := by
        have h1 := traceEdge_of_chain P st₀ ω E (fun t ht => hEstep t (hlen ▸ ht)) (P.T - t₀) (by omega)
        have hsub : ω.length - (P.T - t₀) = t₀ := by omega
        rw [hsub, hlen, hET] at h1
        exact h1
      have hwt_eq : traceStallWeight P w t₀ (traceState P 0 st₀ (ω.take t₀)) (E t₀) (ω.drop t₀) =
          Real.exp (∑ t ∈ (Finset.Ico t₀ P.T).filter (fun t => seq t = seq (t + 1)), w (seq t)) := by
        have h1 := traceStallWeight_of_chain P w st₀ ω E
          (fun t ht => hElg t (hlen ▸ ht)) (fun t ht => hEstep t (hlen ▸ ht)) (P.T - t₀) (by omega)
        have hsub : ω.length - (P.T - t₀) = t₀ := by omega
        rw [hsub, hlen] at h1
        exact h1
      -- Show every stall at level r ≥ j' has t ≥ t₀
      have hsum_ge : w_fac * A * (P.k j' : ℝ) * Λ ≤
          ∑ t ∈ (Finset.Ico t₀ P.T).filter (fun t => seq t = seq (t + 1)), w (seq t) := by
        let bigStalls := (Finset.Ico j' P.s).biUnion fun r =>
          (Finset.range P.T).filter fun t => seq t = r ∧ seq (t + 1) = r
        have hbig_sub : bigStalls ⊆ (Finset.Ico t₀ P.T).filter (fun t => seq t = seq (t + 1)) := by
          intro t ht
          rcases Finset.mem_biUnion.1 ht with ⟨r, hr, htf⟩
          rcases Finset.mem_filter.1 htf with ⟨htr, h1, h2⟩
          have htT : t < P.T := Finset.mem_range.1 htr
          have hge_t₀ : t₀ ≤ t := by
            by_contra hlt
            push Not at hlt
            have hne : seq t ≠ j' := fun heq => Nat.find_min hex_j' hlt ⟨htT, heq⟩
            have hle_j' : seq t ≤ seq t₀ := by
              -- monotonicity from t to t₀
              have hmono_sub : ∀ u < t₀ - t, seq (t + u) ≤ seq (t + (u + 1)) := fun u hu => by
                have := hseq_mono (t + u) (by omega)
                have heq : t + (u + 1) = t + u + 1 := by omega
                rwa [heq]
              have := seq_le_of_mono (fun u => seq (t + u)) hmono_sub
              simp only [Nat.add_zero] at this
              rwa [Nat.add_sub_of_le (le_of_lt hlt)] at this
            have hr_ge : j' ≤ r := (Finset.mem_Ico.1 hr).1
            omega
          exact Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨hge_t₀, htT⟩, h1.trans h2.symm⟩
        have hbig_sum : ∑ t ∈ bigStalls, w (seq t) =
            w_fac * ∑ r ∈ Finset.Ico j' P.s,
              (((Finset.range P.T).filter fun t => seq t = r ∧ seq (t + 1) = r).card : ℝ) * (P.k r : ℝ) := by
          rw [Finset.sum_biUnion]
          · rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hcongr : ∑ t ∈ (Finset.range P.T).filter (fun t => seq t = r ∧ seq (t + 1) = r),
                w (seq t) =
                ∑ _t ∈ (Finset.range P.T).filter (fun t => seq t = r ∧ seq (t + 1) = r), w r :=
              Finset.sum_congr rfl fun t ht => by rw [(Finset.mem_filter.1 ht).2.1]
            rw [hcongr, Finset.sum_const, nsmul_eq_mul]
            dsimp only [w]; ring
          · intro r₁ _ r₂ _ hne
            dsimp only [Function.onFun]
            rw [Finset.disjoint_left]
            intro t h1 h2
            exact hne ((Finset.mem_filter.1 h1).2.1.symm.trans (Finset.mem_filter.1 h2).2.1)
        have hnn : ∀ t ∈ (Finset.Ico t₀ P.T).filter (fun t => seq t = seq (t + 1)), 0 ≤ w (seq t) :=
          fun t _ => mul_nonneg hw0.le (Nat.cast_nonneg _)
        have hle1 : ∑ t ∈ bigStalls, w (seq t) ≤
            ∑ t ∈ (Finset.Ico t₀ P.T).filter (fun t => seq t = seq (t + 1)), w (seq t) :=
          Finset.sum_le_sum_of_subset_of_nonneg hbig_sub (fun t ht _ => hnn t ht)
        have hmul_tail : w_fac * (A * (P.k j' : ℝ) * Λ) ≤
            w_fac * ∑ r ∈ Finset.Ico j' P.s,
              (((Finset.range P.T).filter fun t => seq t = r ∧ seq (t + 1) = r).card : ℝ) * (P.k r : ℝ) :=
          mul_le_mul_of_nonneg_left htail.le hw0.le
        linarith
      have hone_le : (1 : ℝ) ≤ Real.exp (-(w_fac * A * (P.k j' : ℝ) * Λ)) *
          traceStallWeight P w t₀ (traceState P 0 st₀ (ω.take t₀)) (E t₀) (ω.drop t₀) := by
        rw [hwt_eq, ← Real.exp_add]
        calc (1 : ℝ) = Real.exp 0 := Real.exp_zero.symm
          _ ≤ Real.exp (-(w_fac * A * (P.k j' : ℝ) * Λ) +
                ∑ t ∈ (Finset.Ico t₀ P.T).filter (fun t => seq t = seq (t + 1)), w (seq t)) :=
              Real.exp_le_exp.2 (by linarith)
      exact ⟨(t₀, j', E t₀), Finset.mem_range.2 ht₀_lt, Finset.mem_range.2 hj',
        hEt₀_mem, htrace_eq, hone_le⟩
    -- Build the injective map from largeEdges to triples
    let emb : Finset α → ℕ × ℕ × Finset α := fun F_T =>
      if h : F_T ∈ largeEdges P (traceState P 0 st₀ ω).𝒢 then (hwit F_T h).choose else (0, 0, ∅)
    let S_all : Finset (ℕ × ℕ × Finset α) :=
      (Finset.range P.T).biUnion fun t₀ =>
        (Finset.range P.s).biUnion fun j' =>
          (P.V₀.powerset.filter fun S => S.card ≤ P.k j').image fun E_star => (t₀, j', E_star)
    let valTrip : ℕ × ℕ × Finset α → ℝ := fun trip =>
      Real.exp (-(w_fac * A * (P.k trip.2.1 : ℝ) * Λ)) *
        traceStallWeight P w trip.1 (traceState P 0 st₀ (ω.take trip.1)) trip.2.2 (ω.drop trip.1)
    have hemb_mem : ∀ F_T ∈ largeEdges P (traceState P 0 st₀ ω).𝒢, emb F_T ∈ S_all := by
      intro F_T hFT
      have hsp := (hwit F_T hFT).choose_spec
      simp only [emb, hFT, ↓reduceDIte, S_all, Finset.mem_biUnion, Finset.mem_image]
      exact ⟨(hwit F_T hFT).choose.1, hsp.1, (hwit F_T hFT).choose.2.1, hsp.2.1,
        (hwit F_T hFT).choose.2.2, hsp.2.2.1, rfl⟩
    have hemb_inj : Set.InjOn emb (largeEdges P (traceState P 0 st₀ ω).𝒢) := by
      intro F₁ hF₁ F₂ hF₂ heq
      have hF₁' : F₁ ∈ largeEdges P (traceState P 0 st₀ ω).𝒢 := hF₁
      have hF₂' : F₂ ∈ largeEdges P (traceState P 0 st₀ ω).𝒢 := hF₂
      have h1 := (hwit F₁ hF₁').choose_spec.2.2.2.1
      have h2 := (hwit F₂ hF₂').choose_spec.2.2.2.1
      simp only [emb, hF₁', hF₂', ↓reduceDIte] at heq
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    have hS_all_sum : ∑ trip ∈ S_all, valTrip trip =
        ∑ t₀ ∈ Finset.range P.T, ∑ j' ∈ Finset.range P.s,
          ∑ E_star ∈ P.V₀.powerset.filter (fun S => S.card ≤ P.k j'),
            Real.exp (-(w_fac * A * (P.k j' : ℝ) * Λ)) *
              traceStallWeight P w t₀ (traceState P 0 st₀ (ω.take t₀)) E_star (ω.drop t₀) := by
      dsimp only [S_all]
      rw [Finset.sum_biUnion]
      · refine Finset.sum_congr rfl fun t₀ _ => ?_
        rw [Finset.sum_biUnion]
        · refine Finset.sum_congr rfl fun j' _ => ?_
          rw [Finset.sum_image]
          intro E₁ _ E₂ _ h
          exact (Prod.mk.inj (Prod.mk.inj h).2).2
        · intro j₁ _ j₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro x h1 h2
          rcases Finset.mem_image.1 h1 with ⟨_, _, rfl⟩
          rcases Finset.mem_image.1 h2 with ⟨_, _, h⟩
          exact hne (Prod.mk.inj (Prod.mk.inj h).2).1.symm
      · intro t₁ _ t₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro x h1 h2
        rcases Finset.mem_biUnion.1 h1 with ⟨_, _, h1'⟩
        rcases Finset.mem_biUnion.1 h2 with ⟨_, _, h2'⟩
        rcases Finset.mem_image.1 h1' with ⟨_, _, rfl⟩
        rcases Finset.mem_image.1 h2' with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
    rw [← hS_all_sum]
    calc ((largeEdges P (traceState P 0 st₀ ω).𝒢).card : ℝ)
        = ∑ _F_T ∈ largeEdges P (traceState P 0 st₀ ω).𝒢, (1 : ℝ) := by simp
      _ ≤ ∑ F_T ∈ largeEdges P (traceState P 0 st₀ ω).𝒢, valTrip (emb F_T) := by
          refine Finset.sum_le_sum fun F_T hFT => ?_
          simpa [emb, hFT, valTrip] using (hwit F_T hFT).choose_spec.2.2.2.2
      _ = ∑ trip ∈ (largeEdges P (traceState P 0 st₀ ω).𝒢).image emb, valTrip trip :=
          (Finset.sum_image hemb_inj).symm
      _ ≤ ∑ trip ∈ S_all, valTrip trip :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.image_subset_iff.2 hemb_mem)
            (fun trip _ _ => mul_nonneg (Real.exp_pos _).le (traceStallWeight_nonneg P w _ _ _ _))
  -- Step 2: Average pointwise bound over trajListAt P P.T 0 st₀, swap sums, split at t₀.
  have havg_term : ∀ t₀ ∈ Finset.range P.T, ∀ j' ∈ Finset.range P.s,
      ∀ E_star ∈ P.V₀.powerset.filter (fun S => S.card ≤ P.k j'),
        ((trajListAt P P.T 0 st₀).map fun pω =>
          pω.1 * traceStallWeight P w t₀ (traceState P 0 st₀ (pω.2.take t₀)) E_star (pω.2.drop t₀)).sum ≤
        Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ)) := by
    intro t₀ ht₀ _ _ E_star _
    have ht₀_lt : t₀ < P.T := Finset.mem_range.1 ht₀
    have hsplit_len : P.T = t₀ + (P.T - t₀) := by omega
    have hsplit := trajListAt_split P t₀ (P.T - t₀) 0 st₀ (fun ω =>
      traceStallWeight P w t₀ (traceState P 0 st₀ (ω.take t₀)) E_star (ω.drop t₀))
    rw [← hsplit_len] at hsplit
    rw [hsplit]
    have hinner : ∀ pω₁ ∈ trajListAt P t₀ 0 st₀,
        pω₁.1 * ((trajListAt P (P.T - t₀) (0 + t₀) (traceState P 0 st₀ pω₁.2)).map fun pω₂ =>
          pω₂.1 * traceStallWeight P w t₀ (traceState P 0 st₀ ((pω₁.2 ++ pω₂.2).take t₀)) E_star
            ((pω₁.2 ++ pω₂.2).drop t₀)).sum ≤
        pω₁.1 * Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ)) := by
      intro pω₁ hpω₁
      rcases trajListAt_inv P t₀ 0 st₀ (by omega) hst₀ pω₁ hpω₁ with ⟨hp₁, hlen₁, hval₁⟩
      have hst₁ : (traceState P 0 st₀ pω₁.2).Valid P := by
        have := hval₁ t₀ le_rfl
        rwa [List.take_of_length_le hlen₁.le] at this
      have htake_eq : ∀ pω₂ : ℝ × List (Finset α × OuterLeaf α),
          (pω₁.2 ++ pω₂.2).take t₀ = pω₁.2 := fun pω₂ => by
        rw [List.take_append_of_le_length hlen₁.ge, List.take_of_length_le hlen₁.le]
      have hdrop_eq : ∀ pω₂ : ℝ × List (Finset α × OuterLeaf α),
          (pω₁.2 ++ pω₂.2).drop t₀ = pω₂.2 := fun pω₂ => by
        rw [← hlen₁, List.drop_left]
      have hcongr :
          ((trajListAt P (P.T - t₀) (0 + t₀) (traceState P 0 st₀ pω₁.2)).map fun pω₂ =>
            pω₂.1 * traceStallWeight P w t₀ (traceState P 0 st₀ ((pω₁.2 ++ pω₂.2).take t₀)) E_star
              ((pω₁.2 ++ pω₂.2).drop t₀)).sum =
          stepSurvivalPot P w t₀ (traceState P 0 st₀ pω₁.2) E_star := by
        have hpot := stepSurvivalPotAux_eq_trajListAt P w (P.T - t₀) (Nat.sub_le P.T t₀)
          (traceState P 0 st₀ pω₁.2) E_star
        have hsub : P.T - (P.T - t₀) = t₀ := by omega
        rw [hsub] at hpot
        rw [stepSurvivalPot, hpot]
        simp only [Nat.zero_add]
        congr 1
        refine List.map_congr_left fun pω₂ _ => ?_
        rw [htake_eq pω₂, hdrop_eq pω₂]
      rw [hcongr]
      exact mul_le_mul_of_nonneg_left
        (survival_pot_le_exp P w ε_step hε0 hstall (le_of_lt ht₀_lt) hst₁) hp₁
    calc ((trajListAt P t₀ 0 st₀).map fun pω₁ =>
            pω₁.1 * ((trajListAt P (P.T - t₀) (0 + t₀) (traceState P 0 st₀ pω₁.2)).map fun pω₂ =>
              pω₂.1 * traceStallWeight P w t₀ (traceState P 0 st₀ ((pω₁.2 ++ pω₂.2).take t₀)) E_star
                ((pω₁.2 ++ pω₂.2).drop t₀)).sum).sum
        ≤ ((trajListAt P t₀ 0 st₀).map fun pω₁ =>
            pω₁.1 * Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ))).sum :=
          list_map_sum_le_sum _ _ _ hinner
      _ = ((trajListAt P t₀ 0 st₀).map Prod.fst).sum * Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ)) :=
          list_map_sum_const_mul _ _ _
      _ = Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ)) := by
          rw [trajListAt_sum_prob P t₀ 0 st₀ (by omega) hst₀, one_mul]
  rw [hU0]
  calc ((trajListAt P P.T 0 st₀).map fun pω =>
          pω.1 * ((largeEdges P (traceState P 0 st₀ pω.2).𝒢).card : ℝ)).sum
      ≤ ((trajListAt P P.T 0 st₀).map fun pω =>
          ∑ t₀ ∈ Finset.range P.T, ∑ j' ∈ Finset.range P.s,
            ∑ E_star ∈ P.V₀.powerset.filter (fun S => S.card ≤ P.k j'),
              Real.exp (-(w_fac * A * (P.k j' : ℝ) * Λ)) *
                (pω.1 * traceStallWeight P w t₀ (traceState P 0 st₀ (pω.2.take t₀)) E_star (pω.2.drop t₀))).sum := by
        refine list_map_sum_le_sum _ _ _ fun pω hpω => ?_
        rcases trajListAt_inv P P.T 0 st₀ (by omega) hst₀ pω hpω with ⟨hp, hlen, hval⟩
        have hpw := mul_le_mul_of_nonneg_left (hpointwise pω.2 hlen hval) hp
        refine hpw.trans_eq ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun t₀ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun E_star _ => by ring
    _ = ∑ t₀ ∈ Finset.range P.T, ∑ j' ∈ Finset.range P.s,
          ∑ E_star ∈ P.V₀.powerset.filter (fun S => S.card ≤ P.k j'),
            Real.exp (-(w_fac * A * (P.k j' : ℝ) * Λ)) *
              ((trajListAt P P.T 0 st₀).map fun pω =>
                pω.1 * traceStallWeight P w t₀ (traceState P 0 st₀ (pω.2.take t₀)) E_star (pω.2.drop t₀)).sum := by
        rw [list_map_sum_finset_sum]
        refine Finset.sum_congr rfl fun t₀ _ => ?_
        rw [list_map_sum_finset_sum]
        refine Finset.sum_congr rfl fun j' _ => ?_
        rw [list_map_sum_finset_sum]
        refine Finset.sum_congr rfl fun E_star _ => ?_
        exact list_map_mul_left_sum _ _ _
    _ ≤ ∑ t₀ ∈ Finset.range P.T, ∑ j' ∈ Finset.range P.s,
          ∑ _E_star ∈ P.V₀.powerset.filter (fun S => S.card ≤ P.k j'),
            Real.exp (-(w_fac * A * (P.k j' : ℝ) * Λ)) *
              Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ)) := by
        refine Finset.sum_le_sum fun t₀ ht₀ => Finset.sum_le_sum fun j' hj' =>
          Finset.sum_le_sum fun E_star hE_star =>
            mul_le_mul_of_nonneg_left (havg_term t₀ ht₀ j' hj' E_star hE_star) (Real.exp_pos _).le
    _ = ∑ t₀ ∈ Finset.range P.T, ∑ j' ∈ Finset.range P.s,
          (binomLe P.V₀.card (P.k j') : ℝ) *
            Real.exp (-(w_fac * A * (P.k j' : ℝ) * Λ)) *
            Real.exp (ε_step * ((P.T - t₀ : ℕ) : ℝ)) := by
        refine Finset.sum_congr rfl fun t₀ _ => Finset.sum_congr rfl fun j' _ => ?_
        rw [Finset.sum_const, nsmul_eq_mul, card_powerset_filter_le]
        ring

end BackwardCoreSection

end OneDensityUniversality
