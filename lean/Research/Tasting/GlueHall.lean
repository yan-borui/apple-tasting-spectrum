import Research.Tasting.Blocks
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Finset.Sum

open Finset
namespace Tasting

variable {N L m w : ℕ} {P : Fin L → Finset (Fin L)}

/-- Each edge can use any one of eight slots on either of its endpoints. -/
private theorem match_edges (good : GoodBlock N L m w P)
    (S : Finset (Fin L)) (hs : S.card ^ 10 ≤ N) :
    ∃ f : S.sigma P → (Fin L ⊕ Fin L) × Fin 8, Function.Injective f ∧
      ∀ e, (f e).1 = .inl e.1.1 ∨ (f e).1 = .inr e.1.2 := by
  let E := S.sigma P
  let slots : E → Finset ((Fin L ⊕ Fin L) × Fin 8) := fun e =>
    ({e.1.1} : Finset _).disjSum {e.1.2} ×ˢ univ
  have hall : ∀ U : Finset E, U.card ≤ (U.biUnion slots).card := by
    intro U
    let B := U.image (fun e => e.1.1)
    let A := U.image (fun e => e.1.2)
    have hB : B ⊆ S := by
      intro i hi
      obtain ⟨e, _, rfl⟩ := mem_image.mp hi
      exact (mem_sigma.mp e.property).1
    have sub : U.image Subtype.val ⊆ B.sigma (fun i => A ∩ P i) := by
      intro z hz
      obtain ⟨e, he, rfl⟩ := mem_image.mp hz
      exact mem_sigma.mpr ⟨mem_image_of_mem _ he, mem_inter.mpr
        ⟨mem_image_of_mem _ he, (mem_sigma.mp e.property).2⟩⟩
    have nbr : B.disjSum A ×ˢ (univ : Finset (Fin 8)) ⊆ U.biUnion slots := by
      rintro ⟨v, j⟩ hv
      have hv' : v ∈ B.disjSum A := (mem_product.mp hv).1
      cases v with
      | inl i =>
        obtain ⟨e, he, rfl⟩ := mem_image.mp (inl_mem_disjSum.mp hv')
        exact mem_biUnion.mpr ⟨e, he, by simp [slots]⟩
      | inr h =>
        obtain ⟨e, he, rfl⟩ := mem_image.mp (inr_mem_disjSum.mp hv')
        exact mem_biUnion.mpr ⟨e, he, by simp [slots]⟩
    calc
      U.card = (U.image Subtype.val).card :=
        (card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ (B.sigma fun i => A ∩ P i).card := card_le_card sub
      _ = ∑ i ∈ B, (A ∩ P i).card := card_sigma _ _
      _ ≤ 8 * (A.card + B.card) :=
        good.2.2 A B ((Nat.pow_le_pow_left (card_le_card hB) _).trans hs)
      _ = (B.disjSum A ×ˢ (univ : Finset (Fin 8))).card := by
        rw [card_product, card_disjSum, card_univ, Fintype.card_fin, Nat.mul_comm,
          Nat.add_comm]
      _ ≤ (U.biUnion slots).card := card_le_card nbr
  obtain ⟨f, hf, hslots⟩ :=
    (all_card_le_biUnion_card_iff_existsInjective' slots).mp hall
  refine ⟨f, hf, fun e => ?_⟩
  have ht := (mem_product.mp (hslots e)).1
  cases hv : (f e).1 with
  | inl i => exact Or.inl (by rw [hv] at ht; simp at ht; rw [ht])
  | inr h => exact Or.inr (by rw [hv] at ht; simp at ht; rw [ht])

/-- Assign matched column edges to the column. The remaining edges use row slots. -/
theorem sparse_of_goodBlock (good : GoodBlock N L m w P) (T : ℕ) (ht : T ^ 10 ≤ N) :
    Sparse P T 8 8 := by
  intro S hs
  obtain ⟨f, hf, he⟩ := match_edges good S ((Nat.pow_le_pow_left hs _).trans ht)
  let E := S.sigma P
  let load := fun v => E.attach.filter (fun e => (f e).1 = v)
  have cap : ∀ v, (load v).card ≤ 8 := by
    intro v
    rw [← Fintype.card_fin 8, ← card_univ]
    refine card_le_card_of_injOn (fun e => (f e).2) (fun _ _ => mem_univ _) ?_
    intro e he e' he' eq
    exact hf (Prod.ext ((mem_filter.mp he).2.trans (mem_filter.mp he').2.symm) eq)
  let col := fun i => (load (.inl i)).image (fun e => e.1.2)
  refine ⟨col, fun i _ => ⟨?_, card_image_le.trans (cap _)⟩, fun h => ?_⟩
  · intro h hh
    obtain ⟨e, hv, rfl⟩ := mem_image.mp hh
    have hi : (f e).1 = .inl i := (mem_filter.mp hv).2
    rcases he e with e₁ | e₂
    · rw [Sum.inl.inj (hi.symm.trans e₁)]
      exact (mem_sigma.mp e.property).2
    · simp [hi] at e₂
  · refine le_trans (card_le_card ?_) (card_image_le.trans (cap (.inr h)) :
      ((load (.inr h)).image fun e => e.1.1).card ≤ 8)
    intro i hi
    obtain ⟨hiS, h₁, h₂⟩ := mem_filter.mp hi
    let e : E := ⟨⟨i,h⟩, mem_sigma.mpr ⟨hiS, h₁⟩⟩
    rcases he e with e₁ | e₂
    · exact (h₂ (mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_attach _ _, e₁⟩, rfl⟩)).elim
    · exact mem_image.mpr ⟨e, mem_filter.mpr ⟨mem_attach _ _, e₂⟩, rfl⟩

end Tasting
