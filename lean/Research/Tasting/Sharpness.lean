import Research.Tasting.Parameters
import Research.Tasting.Matrix
import Research.Tasting.GlueUnion

open Real
namespace Tasting

/-- The large-capacity block regime of the sharpness corollary.
The class may depend on T and D. Every column has at most D positive rows,
so all its incidences can be assigned to the column. -/
theorem bounded_columns_lower (T D : ℕ) (wide : 128 ≤ log D) (le : D ≤ T)
    (large : 8*24^8 ≤ T) :
    ∃ P : ℕ → Finset ℕ, (∀ z, (P z).card ≤ D) ∧ (∀ r, Sparse P T r D) ∧
      ∀ A : Strategy ℕ, ∃ x : ℕ → ℕ, ∃ h p,
        Plays A x (fun t => label P h (x t)) p T ∧
        sqrt (T * (log D / 128)) ≤ 20 * (mistakes (fun t => label P h (x t)) p T : ℝ) := by
  have pos : 0 < (D : ℝ) := by
    by_contra! h
    have hz := le_antisymm h (Nat.cast_nonneg (α := ℝ) D)
    rw [hz, log_zero] at wide
    norm_num at wide
  obtain ⟨L,m,w,Q,good,hL,size,mass,cap⟩ :=
    block_at finiteBlocks T (log D / 128) large (by linarith)
      (by linarith [log_le_log pos (Nat.cast_le.mpr le)])
  have hw : 2 * w ≤ D := by
    have bound : log (1 + 2 * (w : ℝ)) ≤ log D := by linarith
    have h := (log_le_log_iff (by positivity) pos).mp bound
    exact_mod_cast (show 2 * (w : ℝ) ≤ D by linarith)
  let lengths := fun _ : ℕ => L
  let blocks : ∀ n, Fin (lengths n) → Finset (Fin (lengths n)) := fun _ => Q
  have hl : ∀ n, 0 < lengths n := fun _ => hL
  obtain ⟨e⟩ := DisjointBlocks.numbering hl
  let P := DisjointBlocks.assemble e blocks
  have degree (z : ℕ) : (P z).card ≤ D := by
    obtain ⟨n,i,rfl⟩ := DisjointBlocks.covers e z
    rw [show P = DisjointBlocks.assemble e blocks from rfl,
      DisjointBlocks.assemble_tag, Finset.card_map]
    exact (good.1 i).trans hw
  refine ⟨P, degree, ?_, ?_⟩
  · intro r S _
    exact ⟨P, fun z _ => ⟨Finset.Subset.rfl, degree z⟩, by simp⟩
  · intro A
    obtain ⟨x,h,p,play,count⟩ := DisjointBlocks.lower e blocks hl 0 T m w good size A
    exact ⟨x,h,p,play,mass.trans (mul_le_mul_of_nonneg_left
      (Nat.cast_le.mpr count) (by norm_num))⟩

end Tasting

#print axioms Tasting.bounded_columns_lower
