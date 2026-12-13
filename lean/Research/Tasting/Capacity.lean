import Research.Tasting.Defs

open Finset
namespace Tasting

variable {X H : Type} [DecidableEq H]

private lemma count_by_rows (P : X → Finset H) (A : Finset H) (S : Finset X) :
    (∑ x ∈ S, (A ∩ P x).card) = ∑ h ∈ A, (S.filter fun x => h ∈ P x).card := by
  calc
    _ = ∑ x ∈ S, ∑ h ∈ A, if h ∈ P x then 1 else 0 := by simp
    _ = _ := by rw [sum_comm]; simp

variable {P : X → Finset H} {T r D w : ℕ}

/-- A rectangle can use only the row and column slots within it. -/
theorem Sparse.rectangle_capacity (sparse : Sparse P T r D) (A : Finset H) (S : Finset X)
    (hs : S.card ≤ T) : (∑ x ∈ S, (A ∩ P x).card) ≤ r * A.card + D * S.card := by
  obtain ⟨col, columns, rows⟩ := sparse S hs
  have row (h : H) : (S.filter fun x => h ∈ P x).card ≤
      r + (S.filter fun x => h ∈ col x).card := by
    rw [← card_filter_add_card_filter_not (fun x => h ∈ col x), filter_filter,
      filter_filter, add_comm]
    refine Nat.add_le_add (rows h) (card_le_card ?_)
    intro x hx
    obtain ⟨hxS, _, hxC⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hxS, hxC⟩
  calc
    _ = ∑ h ∈ A, (S.filter fun x => h ∈ P x).card := count_by_rows P A S
    _ ≤ ∑ h ∈ A, (r + (S.filter fun x => h ∈ col x).card) := sum_le_sum fun h _ => row h
    _ = (∑ _ ∈ A, r) + ∑ x ∈ S, (A ∩ col x).card := by
      rw [sum_add_distrib, count_by_rows col A S]
    _ ≤ (∑ _ ∈ A, r) + ∑ _ ∈ S, D := Nat.add_le_add_left (sum_le_sum fun x hx =>
      (card_le_card inter_subset_right).trans (columns x hx).2) _
    _ = _ := by simp [mul_comm]

/-- A nonempty square block with at least w positives in every row needs r + D ≥ w. -/
theorem Sparse.square_capacity (sparse : Sparse P T r D) (A : Finset H) (S : Finset X)
    (hs : S.card ≤ T) (square : A.card = S.card) (pos : 0 < A.card)
    (weight : ∀ h ∈ A, w ≤ (S.filter fun x => h ∈ P x).card) : w ≤ r + D := by
  apply Nat.le_of_mul_le_mul_left _ pos
  calc
    A.card * w = ∑ _ ∈ A, w := by simp
    _ ≤ ∑ h ∈ A, (S.filter fun x => h ∈ P x).card := sum_le_sum weight
    _ = ∑ x ∈ S, (A ∩ P x).card := (count_by_rows P A S).symm
    _ ≤ r * A.card + D * S.card := sparse.rectangle_capacity A S hs
    _ = A.card * (r + D) := by rw [← square, ← add_mul, mul_comm]

end Tasting
