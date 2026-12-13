import Research.Tasting.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Finset
namespace Tasting

/-- Extend a consistent finite history one turn, preserving every earlier answer. -/
theorem plays_exists {X : Type} (A : Strategy X) (x : ℕ → X) (y : ℕ → Bool)
    (T : ℕ) : ∃ p, Plays A x y p T := by
  induction T with
  | zero => exact ⟨fun _ => false, fun t ht => (Nat.not_lt_zero t ht).elim⟩
  | succ T ih =>
    obtain ⟨p, hp⟩ := ih
    let action := A T (fun i => (x i, if p i then some (y i) else none)) (x T)
    let q : ℕ → Bool := fun i => if i = T then action else p i
    refine ⟨q, ?_⟩
    intro t ht
    have hist : (fun i : Fin t => (x i, if q i then some (y i) else none)) =
        (fun i : Fin t => (x i, if p i then some (y i) else none)) := by
      funext i
      have hi : i.val ≠ T := by omega
      simp [q, hi]
    rw [hist]
    by_cases he : t = T
    · subst t
      simp [q, action]
    · simpa only [q, ite_eq_right he] using hp t (by omega)

/-- No unobserved label can change the decisions in a realized history. -/
theorem same_feedback {X : Type} {A : Strategy X} {x : ℕ → X} {y z p : ℕ → Bool}
    {T : ℕ} (hp : Plays A x y p T) (hz : ∀ i < T, p i = true → y i = z i) :
    Plays A x z p T := by
  intro t ht
  rw [hp t ht]
  apply congrArg (fun u => A t u (x t))
  funext i
  by_cases h : p i = true
  · simp only [h, ↓reduceIte, hz i (lt_trans i.isLt ht) h]
  · simp only [ite_eq_right h]

theorem block_lower : BlockLower := by
  intro X H _ _ P x T m L w C hzero hcounts hav hsize A
  obtain ⟨h₀, h₀zero⟩ := hzero
  let y₀ : ℕ → Bool := fun t => label P h₀ (x t)
  have zer : ∀ t < T, y₀ t = false := by
    intro t ht
    simp [y₀, label, h₀zero t ht]
  obtain ⟨p, hp⟩ := plays_exists A x y₀ T
  let asks := (range T).filter (fun t => p t = true)
  by_cases many : m ≤ asks.card
  · refine ⟨h₀, p, hp, many.trans (card_le_card ?_)⟩
    intro i hi
    obtain ⟨hi', hey⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi', by change p i ≠ y₀ i; rw [hey, zer i (mem_range.mp hi')]; decide⟩
  have small : (asks.image x).card ≤ m :=
    card_image_le.trans (Nat.le_of_lt (Nat.lt_of_not_ge many))
  obtain ⟨h, avoid, heavy⟩ := hav _ small
  let y : ℕ → Bool := fun t => label P h (x t)
  have miss : ∀ t < T, p t = true → h ∉ P (x t) := by
    intro t ht hpt
    exact avoid _ (mem_image_of_mem x (mem_filter.mpr ⟨mem_range.mpr ht, hpt⟩))
  refine ⟨h, p, same_feedback hp ?_, ?_⟩
  · intro t ht hpt
    change y₀ t = y t
    simp [zer t ht, y, label, miss t ht hpt]
  · let pos := C.filter (fun z => h ∈ P z)
    change m ≤ mistakes y p T
    calc
      m ≤ L*w := hsize
      _ ≤ L*pos.card := Nat.mul_le_mul_left L heavy
      _ = ∑ _z ∈ pos, L := by simp [Nat.mul_comm]
      _ ≤ ∑ z ∈ pos, ((range T).filter (fun t => x t = z)).card := by
        exact sum_le_sum fun z hz => hcounts z (mem_filter.mp hz).1
      _ = ((range T).filter (fun t => x t ∈ pos)).card :=
        sum_card_fiberwise_eq_card_filter _ _ _
      _ ≤ mistakes y p T := by
        apply card_le_card
        intro t ht
        obtain ⟨ht', hp'⟩ := mem_filter.mp ht
        have hy : h ∈ P (x t) := (mem_filter.mp hp').2
        refine mem_filter.mpr ⟨ht', ?_⟩
        have hyt : y t = true := by simp [y, label, hy]
        rw [hyt]
        exact fun he => miss t (mem_range.mp ht') he hy

#print axioms Tasting.block_lower
end Tasting
