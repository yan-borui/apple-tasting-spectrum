import Research.Tasting.UpperStrategy

open Finset
open scoped Classical
noncomputable section

namespace Tasting.Upper

variable {X H : Type} [DecidableEq H] [DecidableEq X]

/-- This assignment is fixed only after the entire input has been chosen. -/
structure Assignment (P : X → Finset H) (S : Finset X) (r D : ℕ)
    (col : X → Finset H) : Prop where
  columns : ∀ z ∈ S, col z ⊆ P z ∧ (col z).card ≤ D
  rows : ∀ h, (S.filter (fun z => h ∈ P z ∧ h ∉ col z)).card ≤ r

variable {P col : X → Finset H} {S : Finset X} {s : Memory X} {z : X}
    {truth h : H} {r D K : ℕ}

private theorem decompose (a : Assignment P S r D col)
    (l : List X) (inside : ∀ w ∈ l, w ∈ S) (h : H) :
    hits P l h = hits col l h +
      ∑ w ∈ S.filter (fun w => h ∈ P w ∧ h ∉ col w), visits l w := by
  induction l with
  | nil => simp [hits, visits]
  | cons z l ih =>
    have hz := inside z (by simp)
    have he := ih fun w hw => inside w (by simp [hw])
    simp only [hits, visits, sum_add_distrib, sum_ite_eq, mem_filter, he]
    by_cases hc : h ∈ col z
    · simp [hc, (a.columns z hz).1 hc, add_right_comm]
    · by_cases hp : h ∈ P z <;> simp [hc, hp, hz, add_assoc]

/-- Along a valid history, row-assigned edges account for at most rK hits. -/
theorem Assignment.sandwich (a : Assignment P S r D col)
    (v : Valid P S r D K truth s) (h : H) :
    hits col s.skips h ≤ hits P s.skips h ∧
    hits P s.skips h ≤ hits col s.skips h + r*K := by
  rw [decompose a s.skips v.inside h]
  refine ⟨Nat.le_add_right _ _, Nat.add_le_add_left ?_ _⟩
  calc
    _ ≤ ∑ _w ∈ S.filter (fun w => h ∈ P w ∧ h ∉ col w), K :=
      sum_le_sum fun w _ => v.bounded w
    _ = (S.filter (fun w => h ∈ P w ∧ h ∉ col w)).card * K := by
      rw [sum_const, smul_eq_mul]
    _ ≤ r*K := Nat.mul_le_mul_right K (a.rows h)

private theorem delay_bound (hr : 1 ≤ r) (hK : 1 ≤ K) :
    rate r K * ↑((r+1)*K) ≤ (1 : ℝ)/2 := by
  have hp : 0 < 4 * (r : ℝ) * K := by positivity
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  rw [rate, one_div, inv_mul_eq_div, div_le_iff₀ hp]
  push_cast
  linarith only [mul_le_mul_of_nonneg_right hr' (Nat.cast_nonneg (α := ℝ) K)]

private theorem exp_delay (hr : 1 ≤ r) (hK : 1 ≤ K) :
    Real.exp (rate r K * ↑((r+1)*K)) ≤ 2 := by
  apply (Real.exp_le_exp.mpr (delay_bound hr hK)).trans
  apply (Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)).trans
  norm_num

private theorem exp_step (hr : 1 ≤ r) (hK : 1 ≤ K) :
    (K : ℝ) * (Real.exp (rate r K) - 1) ≤ 1/2 := by
  have hp : 0 ≤ rate r K := by unfold rate; positivity
  have hx : 1 ≤ ((r+1)*K : ℕ) := Nat.mul_pos (Nat.succ_pos _) hK
  have hl : rate r K ≤ 1/2 := by
    have hx' : 1 ≤ (↑((r+1)*K) : ℝ) := by exact_mod_cast hx
    exact (le_mul_of_one_le_right hp hx').trans (delay_bound hr hK)
  have he : Real.exp (rate r K) ≤ 1 + 2 * rate r K := by
    apply (Real.exp_bound_div_one_sub_of_interval hp (by linarith)).trans
    rw [div_le_iff₀ (by linarith : 0 < 1 - rate r K)]
    nlinarith only [hp, hl]
  have hk : 2 * (K : ℝ) ≤ ↑((r+1)*K) := by
    exact_mod_cast Nat.mul_le_mul_right K (show 2 ≤ r+1 by omega)
  calc
    _ ≤ (K : ℝ) * (2 * rate r K) :=
      mul_le_mul_of_nonneg_left (by linarith only [he]) (by positivity)
    _ = rate r K * (2*K) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left hk hp).trans (delay_bound hr hK)

/-- The proof uses a second weight, counting only edges assigned to columns.
    Its increments have at most D possible recipients per round. -/
def reserve (col : X → Finset H) (r K : ℕ) (s : Memory X) (h : H) : ℝ :=
  Real.exp (rate r K * (hits col s.skips h : ℝ)) - 1

omit [DecidableEq X] in
theorem reserve_nonneg : 0 ≤ reserve col r K s h := by
  apply sub_nonneg.mpr
  apply Real.one_le_exp
  unfold rate
  positivity

theorem Assignment.dominates (a : Assignment P S r D col) (v : Valid P S r D K truth s)
    (h : H) : weight P r K s h ≤ reserve col r K s h := by
  refine max_le reserve_nonneg (sub_le_sub_right ?_ 1)
  apply Real.exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ (by unfold rate; positivity)
  rw [sub_le_iff_le_add]
  exact_mod_cast (a.sandwich v h).2.trans (Nat.add_le_add_left
    (Nat.mul_le_mul_right K (Nat.le_succ r)) _)

private theorem Assignment.compare (a : Assignment P S r D col)
    (v : Valid P S r D K truth s) (hr : 1 ≤ r) (hK : 1 ≤ K) (h : H) :
    Real.exp (rate r K * (hits col s.skips h : ℝ)) ≤ 2 * (weight P r K s h + 1) := by
  have lt : (hits col s.skips h : ℝ) ≤ hits P s.skips h := by
    exact_mod_cast (a.sandwich v h).1
  have hp : 0 ≤ rate r K := by unfold rate; positivity
  calc
    _ ≤ Real.exp (rate r K * (hits P s.skips h : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left lt hp)
    _ = Real.exp (rate r K * ↑((r+1)*K)) *
        Real.exp (rate r K * ((hits P s.skips h : ℝ) - ↑((r+1)*K))) := by
      rw [← Real.exp_add]
      congr 1
      ring
    _ ≤ _ := by
      refine mul_le_mul (exp_delay hr hK) ?_ (Real.exp_pos _).le (by norm_num)
      rw [← sub_le_iff_le_add]
      exact le_max_right _ _

theorem Assignment.single_growth (a : Assignment P S r D col)
    (v : Valid P S r D K truth s) (hr : 1 ≤ r) (hK : 1 ≤ K)
    (hc : h ∈ col z) :
    (K : ℝ) * (reserve col r K (pass s z) h - reserve col r K s h) ≤
      weight P r K s h + 1 := by
  calc
    _ = Real.exp (rate r K * (hits col s.skips h : ℝ)) *
        ((K : ℝ) * (Real.exp (rate r K) - 1)) := by
      simp only [reserve, pass, hits, ite_eq_left hc, Nat.cast_add, Nat.cast_one, mul_add,
        mul_one, Real.exp_add]
      ring
    _ ≤ Real.exp (rate r K * (hits col s.skips h : ℝ)) * (1/2) :=
      mul_le_mul_of_nonneg_left (exp_step hr hK) (Real.exp_pos _).le
    _ ≤ _ := by linarith only [a.compare v hr hK h]

end Tasting.Upper
