import Research.Tasting.Blocks
import Research.Tasting.Lower
import Mathlib.Basic.Denumerable
import Mathlib.Data.Finset.Preimage

open Finset
noncomputable section
namespace Tasting.DisjointBlocks

variable {L : ℕ → ℕ}

/-- Nonempty finite blocks indexed by the naturals have a common numbering. -/
theorem numbering (hL : ∀ n, 0 < L n) : Nonempty ((Σ n, Fin (L n)) ≃ ℕ) := by
  let _ : Infinite (Σ n, Fin (L n)) :=
    Infinite.of_injective (fun n => (⟨n, ⟨0, hL n⟩⟩ : Σ n, Fin (L n)))
      (fun _ _ h => congrArg Sigma.fst h)
  infer_instance

variable (e : (Σ n, Fin (L n)) ≃ ℕ)
variable (P : ∀ n, Fin (L n) → Finset (Fin (L n)))

def tag (n : ℕ) : Fin (L n) ↪ ℕ where
  toFun i := e ⟨n, i⟩
  inj' := fun _ _ h => by simpa using e.injective h

theorem covers (x : ℕ) : ∃ n i, tag e n i = x := by
  obtain ⟨⟨n,i⟩, rfl⟩ := e.surjective x
  exact ⟨n,i,rfl⟩

def assemble (x : ℕ) : Finset ℕ :=
  (P (e.symm x).1 (e.symm x).2).map (tag e (e.symm x).1)

@[simp] theorem assemble_tag (n : ℕ) (i : Fin (L n)) :
    assemble e P (tag e n i) = (P n i).map (tag e n) := by
  change assemble e P (e ⟨n,i⟩) = _
  unfold assemble
  rw [e.symm_apply_apply]

@[simp] theorem mem_same (n : ℕ) (h i : Fin (L n)) :
    tag e n h ∈ assemble e P (tag e n i) ↔ h ∈ P n i := by
  rw [assemble_tag, mem_map']

theorem same_block {n k : ℕ} {h : Fin (L n)} {i : Fin (L k)}
    (hh : tag e n h ∈ assemble e P (tag e k i)) : n = k := by
  rw [assemble_tag] at hh
  obtain ⟨j, _, hj⟩ := mem_map.mp hh
  exact congrArg Sigma.fst (e.injective (show e ⟨n,h⟩ = e ⟨k,j⟩ from hj.symm))

private theorem restrict_card (S : Finset ℕ) (n : ℕ) :
    (S.preimage (tag e n) (tag e n).injective.injOn).card ≤ S.card :=
  card_le_card_of_injOn (tag e n) (fun _ hi => mem_preimage.mp hi) (tag e n).injective.injOn

/-- Restrict the input set separately to each block. Every row belongs to just
one block, so the row bound is unchanged by the union. -/
theorem sparse {T r D : ℕ} (hs : ∀ n, Sparse (P n) T r D) :
    Sparse (assemble e P) T r D := by
  intro S hS
  let B := fun n => S.preimage (tag e n) (tag e n).injective.injOn
  choose c hc using fun n => hs n (B n) ((restrict_card e S n).trans hS)
  refine ⟨assemble e c, ?_, ?_⟩
  · intro x hx
    obtain ⟨n, i, rfl⟩ := covers e x
    obtain ⟨hsub, hcard⟩ := (hc n).1 i (mem_preimage.mpr hx)
    rw [assemble_tag, assemble_tag, card_map]
    exact ⟨map_subset_map.mpr hsub, hcard⟩
  · intro y
    obtain ⟨n, h, rfl⟩ := covers e y
    let bad := (B n).filter fun i => h ∈ P n i ∧ h ∉ c n i
    refine le_trans (card_le_card ?_) ((card_map (f := tag e n) (s := bad)).le.trans
      ((hc n).2 h))
    intro x hx
    obtain ⟨k, i, rfl⟩ := covers e x
    obtain ⟨hi, h₁, h₂⟩ := mem_filter.mp hx
    have hnk := same_block e P h₁
    subst k
    exact mem_map.mpr ⟨i, mem_filter.mpr
      ⟨mem_preimage.mpr hi, (mem_same e P n h i).mp h₁,
        fun h' => h₂ ((mem_same e c n h i).mpr h')⟩, rfl⟩

/-- Complete traversals of a block give each column at least ⌊T/L⌋ visits. -/
private theorem visits (n T : ℕ) (hp : 0 < L n) (i : Fin (L n)) :
    T / L n ≤ ((range T).filter (fun t =>
      tag e n ⟨t % L n, Nat.mod_lt _ hp⟩ = tag e n i)).card := by
  rw [← card_range (T / L n)]
  refine card_le_card_of_injOn (fun j => j * L n + i.val) ?_ ?_
  · intro j hj
    refine mem_filter.mpr ⟨mem_range.mpr ?_, ?_⟩
    · calc
        j * L n + i.val < j * L n + L n := Nat.add_lt_add_left i.isLt _
        _ = (j + 1) * L n := (Nat.succ_mul _ _).symm
        _ ≤ T / L n * L n := Nat.mul_le_mul_right _ (mem_range.mp hj)
        _ ≤ T := Nat.div_mul_le_self _ _
    · apply congrArg (tag e n)
      apply Fin.ext
      change (j * L n + i.val) % L n = i.val
      rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt i.isLt]
  · intro j _ k _ hjk
    exact Nat.eq_of_mul_eq_mul_right hp (Nat.add_right_cancel hjk)

/-- In a play confined to one block a row from the next block supplies the
all-zero reference. Queries elsewhere cannot eliminate a row in this block. -/
theorem lower (hL : ∀ n, 0 < L n) (n T m w : ℕ)
    (good : GoodBlock T (L n) m w (P n)) (size : m ≤ T / L n * w)
    (A : Strategy ℕ) :
    ∃ x : ℕ → ℕ, ∃ h p, Plays A x (fun t => label (assemble e P) h (x t)) p T ∧
      m ≤ mistakes (fun t => label (assemble e P) h (x t)) p T := by
  let x := fun t => tag e n ⟨t % L n, Nat.mod_lt _ (hL n)⟩
  let C := univ.map (tag e n)
  refine ⟨x, block_lower _ x T m (T / L n) w C ?_ ?_ ?_ size A⟩
  · refine ⟨tag e (n+1) ⟨0, hL _⟩, fun t _ ht => ?_⟩
    exact Nat.succ_ne_self n (same_block e P ht)
  · intro z hz
    obtain ⟨i, _, rfl⟩ := mem_map.mp hz
    exact visits e n T (hL n) i
  · intro Q hQ
    obtain ⟨h, avoid, heavy⟩ := good.2.1 _ ((restrict_card e Q n).trans hQ)
    refine ⟨tag e n h, ?_, heavy.trans ?_⟩
    · intro z hz hmem
      obtain ⟨k, i, rfl⟩ := covers e z
      have hnk := same_block e P hmem
      subst k
      exact avoid i (mem_preimage.mpr hz) ((mem_same e P n h i).mp hmem)
    · refine card_le_card_of_injOn (tag e n) ?_ (tag e n).injective.injOn
      intro i hi
      exact mem_filter.mpr ⟨mem_map.mpr ⟨i, mem_univ _, rfl⟩,
        (mem_same e P n h i).mpr (mem_filter.mp hi).2⟩

end Tasting.DisjointBlocks
