import Research.Tasting.MatrixPotential

/-! A finite union over queries of exactly the threshold size suffices. -/

open Finset Real
noncomputable section
namespace Tasting.Rows

variable {L m w : ℕ}

lemma choose_le_three (n k : ℕ) : (n.choose k : ℝ) ≤ (3 * n / (k : ℝ)) ^ k := by
  by_cases h : k ≤ n
  · calc
      _ ≤ ∑ i ∈ range (k + 1), (n.choose i : ℝ) :=
        single_le_sum (f := fun i => (n.choose i : ℝ)) (fun _ _ => by positivity)
          (mem_range.mpr (Nat.lt_succ_self _))
      _ ≤ _ := sum_choose_le_exp_pow h
      _ = (exp 1 * n / (k:ℝ)) ^ k := by ring
      _ ≤ _ := by gcongr; exact exp_one_lt_three.le
  · rw [Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]
    positivity

private lemma query_cost (hL : 0 < L) (hm : 0 < m)
    (hq : (m:ℝ) * log (3 * L / (m:ℝ)) + 2 ≤ L * exp (-(8 * (m:ℝ) * w / L))) :
    (L.choose m : ℝ) * (1 - exp (-(8 * (m:ℝ) * w / L))) ^ L ≤ 1/2 := by
  let z := exp (-(8 * (m:ℝ) * w / L))
  have hz : 0 ≤ 1 - z :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  have hstep : 1 - z ≤ exp (-z) := by linarith [add_one_le_exp (-z)]
  have hpos : 0 < (3 * L / (m:ℝ)) := by positivity
  calc
    _ ≤ (3 * L / (m:ℝ)) ^ m * exp (-z) ^ L :=
      mul_le_mul (choose_le_three _ _) (pow_le_pow_left₀ hz hstep L)
        (pow_nonneg hz _) (by positivity)
    _ = exp ((m:ℝ) * log (3 * L / (m:ℝ)) + L * (-z)) := by
      rw [exp_add, exp_nat_mul, exp_log hpos, exp_nat_mul]
    _ ≤ exp (-2) := exp_le_exp.mpr (by unfold z; linarith)
    _ ≤ 1/2 := by
      rw [exp_neg, inv_eq_one_div]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith [add_one_le_exp 2])

def miss (m : ℕ) (f : Chart L) : Prop :=
  ∃ Q : Finset (Fin L), Q.card ≤ m ∧ ∀ i, ¬ Disjoint (f i) Q

lemma bound_queries (hm : 0 < m) (hw : 0 < w) (hmL : 8*m ≤ L) (hwL : 8*w ≤ L)
    (hq : (m:ℝ) * log (3 * L / (m:ℝ)) + 2 ≤ L * exp (-(8 * (m:ℝ) * w / L))) :
    Bound (L := L) w (miss m) (1/2) := by
  let q := 1 - exp (-(8 * (m:ℝ) * w / L))
  have hq0 : 0 ≤ q := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity)))
  let S := (univ : Finset (Fin L)).powersetCard m
  let hit (Q : Finset (Fin L)) (f : Chart L) := ∀ i, ¬ Disjoint (f i) Q
  have hL : 0 < L := by omega
  have each (Q) (hQ : Q ∈ S) : Bound w (hit Q) (q ^ L) := by
    have step (i : Fin L) (A : Finset (Fin L)) (hA : L ≤ 2 * A.card) :=
      row_hits hL hA hwL hmL (mem_powersetCard.mp hQ).2
    have aux := bound_product hw (fun _ U => ¬ Disjoint U Q) (fun _ => q)
      (fun _ => hq0) step
    simpa only [prod_const, card_univ, Fintype.card_fin, hit] using aux
  refine (bound_union S hit (fun _ => q ^ L) each).mono ?_ ?_
  · rintro f ⟨Q, hQ, he⟩
    obtain ⟨U, hQU, hU, hcard⟩ := exists_subsuperset_card_eq (subset_univ Q) hQ
      (show m ≤ (univ : Finset (Fin L)).card by simp; omega)
    exact ⟨U, mem_powersetCard.mpr ⟨hU, hcard⟩, fun i hd => he i
      (disjoint_of_subset_right hQU hd)⟩
  · simp only [S, sum_const, nsmul_eq_mul, card_powersetCard, card_univ, Fintype.card_fin]
    exact query_cost hL hm hq

end Tasting.Rows
