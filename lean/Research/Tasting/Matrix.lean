import Research.Tasting.MatrixEdge
import Research.Tasting.Blocks

/-! Finite block construction by conditional averages over admissible rows. -/

open Finset
namespace Tasting
open Rows

theorem finiteBlocks : FiniteBlocks := by
  intro N L m w hm hw hmL hwL hq he
  have h := (bound_queries hm hw hmL hwL hq).add (bound_edges hw hwL he)
  obtain ⟨f, ok, hg⟩ := h.avoid (by norm_num) hw hwL
  refine ⟨col univ f, ok.2, ?_, ?_⟩
  · intro Q hQ
    have hex : ∃ j, Disjoint (f j) Q := by
      by_contra! hbad
      exact hg (Or.inl ⟨Q, hQ, hbad⟩)
    obtain ⟨j, hj⟩ := hex
    refine ⟨j, ?_, ?_⟩
    · intro i hi hi'
      exact disjoint_left.mp hj (mem_filter.mp hi').2 hi
    · have heq : (univ.filter (fun i => j ∈ col univ f i)) = f j := by
        ext i
        simp [col]
      rw [heq, ok.1 j (mem_univ _)]
  · intro A B hB
    exact le_of_not_gt fun hbad => hg (Or.inr ⟨A, B, hB, hbad⟩)

#print axioms finiteBlocks

end Tasting
