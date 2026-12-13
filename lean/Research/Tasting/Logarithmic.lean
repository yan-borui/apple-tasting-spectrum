import Research.Tasting.Spectrum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open Real
namespace Tasting

/-- Clipping the block parameter at log N / 64 preserves the target scale
up to a constant, even when the original growth reaches the log endpoint. -/
private theorem clipped_blocks (g : ℕ → ℝ)
    (ge : ∃ N, ∀ t ≥ N, 1 ≤ g t)
    (bound : ∃ A : ℝ, 0 < A ∧ ∃ N, ∀ t ≥ N, g t ≤ A * log t) :
    HasBlocks g := by
  obtain ⟨A, _, k, hk⟩ := bound
  obtain ⟨n, hn⟩ := ge
  obtain ⟨p, hp⟩ := exists_nat_gt (exp 64)
  let u := fun t : ℕ => min (g t) ((1/64) * log t)
  have low : ∀ t ≥ max n p, 1 ≤ u t := by
    intro t ht
    obtain ⟨h₁,h₂⟩ := max_le_iff.mp ht
    have e : exp 64 ≤ (t:ℝ) := hp.le.trans (Nat.cast_le.mpr h₂)
    have l := log_le_log (exp_pos 64) e
    rw [log_exp] at l
    exact le_min (hn t h₁) (by linarith)
  obtain ⟨C,hC,N,hN⟩ := params_at finiteBlocks u ⟨_, low⟩
    ⟨0, fun _ _ => min_le_right _ _⟩
  let K := max 1 (64*A)
  have k1 : 1 ≤ K := le_max_left _ _
  have kp : 0 < K := zero_lt_one.trans_le k1
  refine ⟨K*C, mul_pos kp hC, max N (max k (max n p)), ?_⟩
  intro t ht
  obtain ⟨hN', ht'⟩ := max_le_iff.mp ht
  obtain ⟨hk', ht''⟩ := max_le_iff.mp ht'
  obtain ⟨L,m,w,P,hP,hL,hw,hm,hlog⟩ := hN t hN'
  have hu := low t ht''
  have up : 0 < u t := zero_lt_one.trans_le hu
  have ug : u t ≤ g t := min_le_left _ _
  have gu : g t ≤ K * u t := by
    rcases min_choice (g t) ((1/64)*log t) with e | e
    · exact (show g t = u t from e.symm).le.trans (le_mul_of_one_le_left up.le k1)
    · have h : 64*A ≤ K := le_max_right _ _
      have eq : u t = (1/64)*log t := e
      have a := mul_le_mul_of_nonneg_right h up.le
      rw [eq] at a ⊢
      linarith [hk t hk']
  refine ⟨L,m,w,P,hP,hL,hw,?_,?_⟩
  · have scale : sqrt (t*g t) ≤ K * sqrt (t*u t) := by
      have hh : g t ≤ K^2 * u t :=
        gu.trans (mul_le_mul_of_nonneg_right (by nlinarith) up.le)
      apply (sqrt_le_iff).mpr
      refine ⟨by positivity, ?_⟩
      rw [mul_pow, sq_sqrt (by positivity)]
      linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg (α := ℝ) t)]
    rw [mul_assoc]
    exact scale.trans (mul_le_mul_of_nonneg_left hm kp.le)
  · rw [mul_assoc]
    exact hlog.trans ((mul_le_mul_of_nonneg_left ug hC.le).trans
      (le_mul_of_one_le_left (mul_nonneg hC.le (up.le.trans ug)) k1))

/-- The same fixed-class conclusion holds up to and including logarithmic
growth. Monotonicity is only required beyond a finite initial segment. -/
theorem logarithmic_spectrum (g : ℕ → ℝ)
    (mon : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ i, g i ≤ g j)
    (ge : ∃ N, ∀ t ≥ N, 1 ≤ g t)
    (bound : ∃ A : ℝ, 0 < A ∧ ∃ N, ∀ t ≥ N, g t ≤ A * log t)
    (growth : ∃ b : ℝ, 0 < b ∧ ∃ N, ∀ t ≥ N, g (t^10) ≤ b * g t) :
    Realizes g := by
  obtain ⟨N,hN⟩ := mon
  let f := fun t => g (max N t)
  have mono : Monotone f := fun i j hij => hN _ (le_max_left N i) _ (max_le_max_left _ hij)
  have eq (t : ℕ) (ht : N ≤ t) : f t = g t := by simp [f, max_eq_right ht]
  obtain ⟨n,hn⟩ := ge
  have low : ∃ n, ∀ t ≥ n, 1 ≤ f t := by
    refine ⟨max N n, fun t ht => ?_⟩
    rw [eq t (max_le_iff.mp ht).1]
    exact hn t (max_le_iff.mp ht).2
  have blocks : HasBlocks f := by
    apply clipped_blocks f low
    obtain ⟨A,ha,k,hk⟩ := bound
    refine ⟨A,ha,max N k, fun t ht => ?_⟩
    rw [eq t (max_le_iff.mp ht).1]
    exact hk t (max_le_iff.mp ht).2
  obtain ⟨b,hb,k,hk⟩ := growth
  have rate : Realizes f := by
    apply realize_of_blocks f mono low _ blocks
    refine ⟨b,hb,max N (max 1 k), fun t ht => ?_⟩
    obtain ⟨htN,ht'⟩ := max_le_iff.mp ht
    obtain ⟨ht1,htk⟩ := max_le_iff.mp ht'
    have hp : t ≤ t^10 := by
      simpa only [pow_one] using Nat.pow_le_pow_right ht1 (by decide : 1 ≤ 10)
    rw [eq t htN, eq _ (htN.trans hp)]
    exact hk t htk
  obtain ⟨P,a,d,n',ha,hd,h⟩ := rate
  refine ⟨P,a,d,max N n',ha,hd, fun t ht => ?_⟩
  have v := h t (max_le_iff.mp ht).2
  rw [eq t (max_le_iff.mp ht).1] at v
  exact v

/-- A single countable class achieves Θ(√(T log log T)). -/
theorem loglog_rate : Realizes (fun t => log (log t)) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp (exp 1))
  have lower (t : ℕ) (ht : N ≤ t) : 0 < (t:ℝ) ∧ exp 1 ≤ log t ∧ 1 ≤ log (log t) := by
    have e : exp (exp 1) ≤ (t:ℝ) := hN.le.trans (Nat.cast_le.mpr ht)
    have h := log_le_log (exp_pos _) e
    rw [log_exp] at h
    have h' := log_le_log (exp_pos _) h
    rw [log_exp] at h'
    exact ⟨(exp_pos _).trans_le e,h,h'⟩
  apply logarithmic_spectrum
  · refine ⟨N, fun i hi j hij => ?_⟩
    have h := lower i hi
    exact log_le_log ((exp_pos _).trans_le h.2.1) (log_le_log h.1 (Nat.cast_le.mpr hij))
  · exact ⟨N, fun t ht => (lower t ht).2.2⟩
  · refine ⟨1,zero_lt_one,N, fun t ht => ?_⟩
    have hp := (exp_pos _).trans_le (lower t ht).2.1
    linarith [log_le_sub_one_of_pos hp]
  · refine ⟨10,by norm_num,N, fun t ht => ?_⟩
    have h := lower t ht
    have hp := (exp_pos _).trans_le h.2.1
    rw [Nat.cast_pow, log_pow, log_mul (by norm_num : ((10:ℕ):ℝ) ≠ 0) hp.ne']
    push_cast
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 10), h.2.2]

/-- One statement for the full continuum, including both endpoints. -/
theorem log_power_rate (α : ℝ) (ha : 0 ≤ α) (hb : α ≤ 1) :
    Realizes (fun t => (log t)^α) := by
  obtain ⟨N,hN⟩ := exists_nat_gt (exp 1)
  have low (t : ℕ) (ht : N ≤ t) : 1 ≤ log t := by
    simpa only [log_exp] using log_le_log (exp_pos 1) (hN.le.trans (Nat.cast_le.mpr ht))
  apply logarithmic_spectrum
  · refine ⟨N, fun i hi j hij => rpow_le_rpow (zero_le_one.trans (low i hi)) ?_ ha⟩
    exact log_le_log ((exp_pos _).trans (hN.trans_le (Nat.cast_le.mpr hi))) (Nat.cast_le.mpr hij)
  · exact ⟨N, fun t ht => one_le_rpow (low t ht) ha⟩
  · refine ⟨1,zero_lt_one,N, fun t ht => ?_⟩
    simpa only [one_mul, rpow_one] using rpow_le_rpow_of_exponent_le (low t ht) hb
  · refine ⟨(10:ℝ)^α, rpow_pos_of_pos (by norm_num) α, N, fun t ht => ?_⟩
    rw [Nat.cast_pow, log_pow]
    push_cast
    exact (mul_rpow (by norm_num : (0:ℝ) ≤ 10) (zero_le_one.trans (low t ht))).le

theorem log_rate : Realizes (fun t => log t) := by
  simpa only [rpow_one] using log_power_rate 1 zero_le_one le_rfl

end Tasting

#print axioms Tasting.logarithmic_spectrum
#print axioms Tasting.loglog_rate
#print axioms Tasting.log_power_rate
#print axioms Tasting.log_rate
