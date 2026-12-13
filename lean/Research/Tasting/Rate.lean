import Research.Tasting.Arbitrary

open Finset
namespace Tasting

private theorem split_count (p y : ℕ → Bool) (T : ℕ) :
    mistakes y p T =
      ((range T).filter (fun t => p t = true ∧ y t = false)).card +
      ((range T).filter (fun t => p t = false ∧ y t = true)).card := by
  rw [← card_union_of_disjoint]
  · apply congrArg Finset.card
    ext t
    cases hp : p t <;> cases hy : y t <;> simp [hp, hy]
  · exact disjoint_left.mpr fun t ht hu =>
      Bool.noConfusion ((mem_filter.mp ht).2.1.symm.trans (mem_filter.mp hu).2.1)

/-- Pick K before the input is given. The constant covers small T as well. -/
private theorem rate_of_bounds {X H : Type} (labels : H → X → Bool)
    (T r D : ℕ) (hd : 1 ≤ D)
    (bounds : ∀ K : ℕ, 1 ≤ K → ∃ A : Strategy X, ∀ (x : ℕ → X) (h : H),
      let y := fun t => labels h (x t)
      (∃ p, Plays A x y p T) ∧ ∀ p, Plays A x y p T →
        K * ((range T).filter (fun t => p t = true ∧ y t = false)).card ≤ 4*T ∧
        ((range T).filter (fun t => p t = false ∧ y t = true)).card ≤
          (r+1)*K + ⌈4*(r:ℝ)*K*Real.log (1+D:ℝ)⌉₊) :
    ∃ A : Strategy X, ∀ (x : ℕ → X) (h : H),
      let y := fun t => labels h (x t)
      (∃ p, Plays A x y p T) ∧ ∀ p, Plays A x y p T →
        (mistakes y p T : ℝ) ≤ (12 * (r:ℝ) + 10) * Real.sqrt (T * Real.log (1 + D : ℝ)) := by
  let L := Real.log (1 + D : ℝ)
  let u := Real.sqrt (T * L)
  have hL : 1/2 ≤ L := by
    have d1 : (1:ℝ) ≤ D := by exact_mod_cast hd
    have h₂ := Real.one_sub_inv_le_log_of_pos (show (0:ℝ) < 2 by norm_num)
    exact le_trans (by norm_num at h₂ ⊢; linarith : (1:ℝ)/2 ≤ Real.log 2)
      (Real.log_le_log (by norm_num) (by linarith : (2:ℝ) ≤ 1 + D))
  have lp : 0 < L := by linarith
  have u0 : 0 ≤ u := Real.sqrt_nonneg _
  by_cases tiny : (T:ℝ) ≤ L
  · obtain ⟨A, hA⟩ := bounds 1 le_rfl
    refine ⟨A, fun x h => ⟨(hA x h).1, ?_⟩⟩
    intro p _
    have tu : (T:ℝ) ≤ u := Real.le_sqrt_of_sq_le (by
      rw [sq]
      exact mul_le_mul_of_nonneg_left tiny (Nat.cast_nonneg _))
    have ct : ∀ y, mistakes y p T ≤ T := fun y =>
      (card_filter_le _ _).trans (card_range T).le
    exact le_trans (Nat.cast_le.mpr (ct _)) (tu.trans
      (le_mul_of_one_le_left u0 (by linarith [Nat.cast_nonneg (α := ℝ) r])))
  have lu : L ≤ u := Real.le_sqrt_of_sq_le (by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (le_of_not_ge tiny) lp.le)
  let K := ⌈u/L⌉₊
  have kp : 0 < K := Nat.ceil_pos.mpr (div_pos (lp.trans_le lu) lp)
  have kl : u ≤ K * L := (div_le_iff₀ lp).mp (Nat.le_ceil _)
  have ku : (K : ℝ) * L ≤ 2*u := by
    have h := mul_lt_mul_of_pos_right
      (Nat.ceil_lt_add_one (div_nonneg u0 lp.le)) lp
    rw [add_mul, div_mul_cancel₀ _ lp.ne'] at h
    change (⌈u/L⌉₊ : ℝ) * L ≤ 2*u
    linarith
  have k0 : (0:ℝ) < K := by exact_mod_cast kp
  have k4 : (K:ℝ) ≤ 4*u := by nlinarith [mul_le_mul_of_nonneg_left hL k0.le]
  have tk : (T:ℝ) ≤ K * u := by
    apply le_of_mul_le_mul_right _ lp
    rw [mul_right_comm]
    exact (Real.mul_self_sqrt (show (0:ℝ) ≤ T * L by positivity)).symm.le.trans
      (mul_le_mul_of_nonneg_right kl u0)
  obtain ⟨A, hA⟩ := bounds K kp
  refine ⟨A, ?_⟩
  intro x h
  let y := fun t => labels h (x t)
  refine ⟨(hA x h).1, ?_⟩
  intro p hp
  let a := ((range T).filter (fun t => p t = true ∧ y t = false)).card
  let b := ((range T).filter (fun t => p t = false ∧ y t = true)).card
  obtain ⟨ha, hb⟩ := (hA x h).2 p hp
  have ac : (K:ℝ) * a ≤ 4*T := by exact_mod_cast ha
  have bc : (b:ℝ) ≤ (r + 1:ℝ)*K + (⌈4*(r:ℝ)*K*L⌉₊ : ℝ) := by
    have bound : b ≤ (r+1)*K + ⌈4*(r:ℝ)*K*L⌉₊ := hb
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_one] using
      (Nat.cast_le (α := ℝ)).mpr bound
  have aa : (a:ℝ) ≤ 4*u := by
    apply le_of_mul_le_mul_left _ k0
    linarith
  have hceil := Nat.ceil_lt_add_one (show (0:ℝ) ≤ 4*(r:ℝ)*K*L by positivity)
  change (mistakes y p T : ℝ) ≤ (12 * (r:ℝ) + 10) * u
  rw [split_count, Nat.cast_add]
  change (a:ℝ) + b ≤ _
  linarith [mul_le_mul_of_nonneg_left k4 (Nat.cast_nonneg (α := ℝ) r),
    mul_le_mul_of_nonneg_left ku (Nat.cast_nonneg (α := ℝ) r)]

theorem rate {X H : Type} [DecidableEq H] [DecidableEq X]
    (P : X → Finset H) (T r D : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ D) (hs : Sparse P T r D) :
    ∃ A : Strategy X, ∀ (x : ℕ → X) (h : H),
      let y := fun t => label P h (x t)
      (∃ p, Plays A x y p T) ∧ ∀ p, Plays A x y p T →
        (mistakes y p T : ℝ) ≤ (12 * (r:ℝ) + 10) * Real.sqrt (T * Real.log (1 + D : ℝ)) :=
  rate_of_bounds (label P) T r D hd (fun K hk => potential_bound P T r D K hr hd hk hs)

/-- The total mistake bound also holds with unrestricted positive sets. -/
theorem arbitrary_rate {X H : Type}
    (P : X → Set H) (T r D : ℕ) (hr : 1 ≤ r) (hd : 1 ≤ D) (hs : Arbitrary.Sparse P T r D) :
    ∃ A : Strategy X, ∀ (x : ℕ → X) (h : H),
      let y := fun t => Arbitrary.label P h (x t)
      (∃ p, Plays A x y p T) ∧ ∀ p, Plays A x y p T →
        (mistakes y p T : ℝ) ≤ (12 * (r:ℝ) + 10) * Real.sqrt (T * Real.log (1 + D : ℝ)) :=
  rate_of_bounds (Arbitrary.label P) T r D hd
    (fun K hk => arbitrary_potential_bound P T r D K hr hd hk hs)

end Tasting

#print axioms Tasting.rate
#print axioms Tasting.arbitrary_rate
