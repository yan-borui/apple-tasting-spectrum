import Research.Tasting.Logarithmic

open Real
namespace Tasting

/-- Four applications of the square bound reach the sixteenth power.
Eventual monotonicity lets us compare this with the tenth power. -/
theorem square_iff_tenth (g : ℕ → ℝ)
    (mon : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ i, g i ≤ g j) :
    (∃ b : ℝ, 0 < b ∧ ∃ N, ∀ t ≥ N, g (t^2) ≤ b * g t) ↔
    (∃ b : ℝ, 0 < b ∧ ∃ N, ∀ t ≥ N, g (t^10) ≤ b * g t) := by
  obtain ⟨N,hN⟩ := mon
  constructor
  · rintro ⟨b,hb,n,hn⟩
    refine ⟨b^4, pow_pos hb _, max N (max 1 n), fun t ht => ?_⟩
    obtain ⟨htN,ht'⟩ := max_le_iff.mp ht
    obtain ⟨ht1,htn⟩ := max_le_iff.mp ht'
    have le_pow (m : ℕ) (hm : 1 ≤ m) : t ≤ t^m := by
      simpa only [pow_one] using Nat.pow_le_pow_right ht1 hm
    have iter (k : ℕ) : g (t^(2^k)) ≤ b^k * g t := by
      induction k with
      | zero => simp
      | succ k ih =>
        have hk : 1 ≤ (2 : ℕ)^k := Nat.succ_le_of_lt (by positivity : 0 < (2 : ℕ)^k)
        rw [pow_succ (2 : ℕ) k, pow_mul, pow_succ' b k, mul_assoc]
        exact (hn _ (htn.trans (le_pow _ hk))).trans (mul_le_mul_of_nonneg_left ih hb.le)
    exact (hN _ (htN.trans (le_pow 10 (by decide))) _
      (Nat.pow_le_pow_right ht1 (by decide : 10 ≤ 2^4))).trans (iter 4)
  · rintro ⟨b,hb,n,hn⟩
    refine ⟨b,hb,max N (max 1 n), fun t ht => ?_⟩
    obtain ⟨htN,ht'⟩ := max_le_iff.mp ht
    obtain ⟨ht1,htn⟩ := max_le_iff.mp ht'
    have hp : t ≤ t^2 := by
      simpa only [pow_one] using Nat.pow_le_pow_right ht1 (by decide : 1 ≤ 2)
    exact (hN _ (htN.trans hp) _
      (Nat.pow_le_pow_right ht1 (by decide : 2 ≤ 10))).trans (hn t htn)

/-- The fixed-class spectrum with regularity stated at the square scale. -/
theorem square_spectrum (g : ℕ → ℝ)
    (mon : ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ i, g i ≤ g j)
    (ge : ∃ N, ∀ t ≥ N, 1 ≤ g t)
    (bound : ∃ A : ℝ, 0 < A ∧ ∃ N, ∀ t ≥ N, g t ≤ A * log t)
    (growth : ∃ b : ℝ, 0 < b ∧ ∃ N, ∀ t ≥ N, g (t^2) ≤ b * g t) :
    Realizes g :=
  logarithmic_spectrum g mon ge bound ((square_iff_tenth g mon).mp growth)

end Tasting

#print axioms Tasting.square_iff_tenth
#print axioms Tasting.square_spectrum
