import Research.Tasting.UpperWeights

open Finset
open scoped Classical
noncomputable section

namespace Tasting.Upper

variable {X H : Type} [DecidableEq H] [DecidableEq X]

def rows (P col : X → Finset H) (S : Finset X) (r K : ℕ) (s : Memory X) : ℝ :=
  ∑ h ∈ S.biUnion P, if Alive P s h then reserve col r K s h else 0

def columns (S : Finset X) (s : Memory X) : ℝ :=
  ∑ w ∈ S, if s.known w = none then (visits s.skips w : ℝ) else 0

/-- Both types of false positive cost at least D K in this common unit. -/
def account (P col : X → Finset H) (S : Finset X) (r D K : ℕ) (s : Memory X) : ℝ :=
  D * columns S s + K * rows P col S r K s

variable {P col : X → Finset H} {S : Finset X} {s : Memory X} {z : X}
    {truth : H} {r D K : ℕ}

theorem account_nonneg : 0 ≤ account P col S r D K s := by
  unfold account
  refine add_nonneg (mul_nonneg (by positivity) ?_) (mul_nonneg (by positivity) ?_)
  · exact sum_nonneg fun _ _ => ite_nonneg (by positivity) le_rfl
  · exact sum_nonneg fun _ _ => ite_nonneg reserve_nonneg le_rfl

theorem account_start : account P col S r D K start = 0 := by
  simp [account, columns, rows, reserve, start, hits, visits]

private theorem columns_pass (hz : z ∈ S) (fresh : s.known z = none) :
    columns S (pass s z) = columns S s + 1 := by
  unfold columns
  have one : (∑ w ∈ S, if z = w then (1 : ℝ) else 0) = 1 := by simp [hz]
  rw [← one, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases hw : z = w
  · subst w
    simp [pass, visits, fresh]
  · simp [pass, visits, hw]

private theorem columns_reveal (hz : z ∈ S) (fresh : s.known z = none) (b : Bool) :
    columns S (reveal s z b) + visits s.skips z = columns S s := by
  have one : (∑ w ∈ S, if z = w then (visits s.skips z : ℝ) else 0) =
      visits s.skips z := by simp [hz]
  unfold columns
  rw [← one, ← sum_add_distrib]
  apply sum_congr rfl
  intro w _
  by_cases hw : z = w
  · subst w
    simp [reveal, fresh]
  · simp [reveal, hw, Ne.symm hw]

private theorem rows_pass (a : Assignment P S r D col) (v : Valid P S r D K truth s)
    (hr : 1 ≤ r) (hK : 1 ≤ K) (hz : z ∈ S) (light : ¬Heavy P r D K s z) :
    (K : ℝ) * (rows P col S r K (pass s z) - rows P col S r K s) ≤ 2*D := by
  let B := (col z).filter (Alive P s)
  have ok : ∀ h ∈ B, h ∈ P z ∧ Alive P s h := by
    intro h hh
    exact ⟨(a.columns z hz).1 (mem_filter.mp hh).1, (mem_filter.mp hh).2⟩
  have card : B.card ≤ D := (card_filter_le _ _).trans (a.columns z hz).2
  have sub : B ⊆ S.biUnion P := by
    intro h hh
    exact mem_biUnion.mpr ⟨z, hz, (ok h hh).1⟩
  have small : (∑ h ∈ B, weight P r K s h) < (D : ℝ) :=
    lt_of_not_ge fun high => light ⟨B, ok, card, high⟩
  let gain := fun h =>
    (K : ℝ) * ((if Alive P s h then reserve col r K (pass s z) h else 0) -
      (if Alive P s h then reserve col r K s h else 0))
  have restrict : (∑ h ∈ B, gain h) = ∑ h ∈ S.biUnion P, gain h := by
    apply sum_subset sub
    intro h _ hout
    by_cases alive : Alive P s h
    · have hc : h ∉ col z := fun hm => hout (mem_filter.mpr ⟨hm, alive⟩)
      simp [gain, alive, reserve, pass, hits, hc]
    · simp [gain, alive]
  unfold rows
  rw [← sum_sub_distrib, mul_sum]
  change (∑ h ∈ S.biUnion P, gain h) ≤ _
  rw [← restrict]
  calc
    _ ≤ ∑ h ∈ B, (weight P r K s h + 1) := by
      apply sum_le_sum
      intro h hh
      obtain ⟨hc, alive⟩ := mem_filter.mp hh
      simpa only [gain, ite_eq_left alive] using a.single_growth v hr hK hc
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one]
      have hcard : (B.card : ℝ) ≤ D := by exact_mod_cast card
      linarith only [small, hcard]

theorem account_pass (a : Assignment P S r D col) (v : Valid P S r D K truth s)
    (hr : 1 ≤ r) (hK : 1 ≤ K) (hz : z ∈ S) (fresh : s.known z = none)
    (light : ¬Heavy P r D K s z) :
    account P col S r D K (pass s z) ≤ account P col S r D K s + 4*D := by
  unfold account
  rw [columns_pass hz fresh]
  linarith only [rows_pass a v hr hK hz light, Nat.cast_nonneg (α := ℝ) D]

/-- All rows predicting one in a heavy witness are deleted on a false positive. -/
private theorem rows_reveal (a : Assignment P S r D col) (v : Valid P S r D K truth s)
    (hz : z ∈ S) (fresh : s.known z = none) (b : Bool) :
    rows P col S r K (reveal s z b) ≤ rows P col S r K s ∧
    (b = false → Heavy P r D K s z →
      (D : ℝ) ≤ rows P col S r K s - rows P col S r K (reveal s z b)) := by
  let loss := fun h =>
    (if Alive P s h then reserve col r K s h else 0) -
      (if Alive P (reveal s z b) h then reserve col r K (reveal s z b) h else 0)
  have nonneg : ∀ h, 0 ≤ loss h := by
    intro h
    by_cases live : Alive P (reveal s z b) h
    · have old := ((alive_reveal fresh b).mp live).1
      simp only [loss, ite_eq_left live, ite_eq_left old]
      exact sub_nonneg.mpr le_rfl
    · simp only [loss, ite_eq_right live, sub_zero]
      exact ite_nonneg reserve_nonneg le_rfl
  have eq : rows P col S r K s - rows P col S r K (reveal s z b) =
      ∑ h ∈ S.biUnion P, loss h := by
    rw [rows, rows, ← sum_sub_distrib]
  constructor
  · apply sub_nonneg.mp
    rw [eq]
    exact sum_nonneg fun h _ => nonneg h
  · rintro hb ⟨B, ok, _, high⟩
    rw [eq]
    have sub : B ⊆ S.biUnion P := by
      intro h hh
      exact mem_biUnion.mpr ⟨z, hz, (ok h hh).1⟩
    refine high.trans ((sum_le_sum ?_).trans
      (sum_le_sum_of_subset_of_nonneg sub (fun h _ _ => nonneg h)))
    intro h hh
    obtain ⟨hm, old⟩ := ok h hh
    have dead : ¬Alive P (reveal s z b) h := by
      intro alive
      have he := ((alive_reveal fresh b).mp alive).2
      simp [hb, label, hm] at he
    simp only [loss, ite_eq_left old, ite_eq_right dead, sub_zero]
    exact a.dominates v h

theorem account_reveal (a : Assignment P S r D col) (v : Valid P S r D K truth s)
    (hz : z ∈ S) (fresh : s.known z = none) (b : Bool)
    (trigger : K ≤ visits s.skips z ∨ Heavy P r D K s z) :
    account P col S r D K (reveal s z b) + (if b = false then (K : ℝ)*D else 0) ≤
      account P col S r D K s := by
  have hc := congrArg (fun u : ℝ => (D : ℝ) * u) (columns_reveal hz fresh b)
  have hv : 0 ≤ (D : ℝ) * visits s.skips z := by positivity
  obtain ⟨monoRows, pay⟩ := rows_reveal a v hz fresh b
  have hr := mul_le_mul_of_nonneg_left monoRows (Nat.cast_nonneg (α := ℝ) K)
  unfold account
  by_cases hb : b = false
  · rw [ite_eq_left hb]
    rcases trigger with force | heavy
    · have hf : (K : ℝ) ≤ visits s.skips z := by exact_mod_cast force
      linarith only [hc, hr, mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg (α := ℝ) D)]
    · linarith only [hc, hv, mul_le_mul_of_nonneg_left (pay hb heavy)
        (Nat.cast_nonneg (α := ℝ) K)]
  · rw [ite_eq_right hb]
    linarith only [hc, hr, hv]

end Tasting.Upper
