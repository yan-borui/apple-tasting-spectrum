import Research.Tasting.Defs
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds

/-! Single-row bounds for a uniform choice from the available columns. -/

open Finset Real
noncomputable section
namespace Tasting.Rows

variable {L m w : ℕ}

/-- Compare two binomial coefficients by comparing the factors of their
descending factorials. -/
private lemma choose_ratio {a b k : ℕ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i < k, ((a-i : ℕ) : ℝ) ≤ c * ((b-i : ℕ) : ℝ)) :
    (a.choose k : ℝ) ≤ c ^ k * b.choose k := by
  have hprod : (a.descFactorial k : ℝ) ≤ c ^ k * b.descFactorial k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.descFactorial_succ, Nat.descFactorial_succ, Nat.cast_mul, Nat.cast_mul, pow_succ]
      calc
        _ ≤ (c * ((b-k : ℕ) : ℝ)) * (c ^ k * b.descFactorial k) :=
          mul_le_mul (h k (by omega)) (ih fun i hi => h i (by omega))
            (by positivity) (by positivity)
        _ = _ := by ring
  rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_factorial_mul_choose,
      Nat.cast_mul, Nat.cast_mul, mul_left_comm (c ^ k)] at hprod
  exact (mul_le_mul_iff_right₀ (show (0 : ℝ) < k.factorial by
    exact_mod_cast Nat.factorial_pos k)).mp hprod

lemma row_contains {A : Finset (Fin L)} (hL : 0 < L)
    (hA : L ≤ 2 * A.card) (hw : 8*w ≤ L) (T : Finset (Fin L)) :
    (((A.powersetCard w).filter (T ⊆ ·)).card : ℝ) ≤
      ((A.powersetCard w).card : ℝ) * (4 * (w:ℝ) / L) ^ T.card := by
  by_cases ok : T ⊆ A ∧ T.card ≤ w
  · rcases ok with ⟨hT, ht⟩
    have hL' : (0:ℝ) < L := by exact_mod_cast hL
    have rel : (w.choose T.card : ℝ) ≤ (4 * (w:ℝ) / L) ^ T.card * A.card.choose T.card := by
      apply choose_ratio (by positivity)
      intro i hi
      have hb : (L:ℝ) ≤ 4 * ((A.card-i : ℕ) : ℝ) := by
        exact_mod_cast (show L ≤ 4 * (A.card-i) by omega)
      calc
        _ ≤ (w:ℝ) := by exact_mod_cast Nat.sub_le w i
        _ = 4 * (w:ℝ) / L * (L / 4 : ℝ) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [card_filter_powersetCard_subset T A w hT ht, card_powersetCard]
    apply (mul_le_mul_iff_right₀ (show (0:ℝ) < A.card.choose T.card by
      exact_mod_cast Nat.choose_pos (card_le_card hT))).mp
    calc
      _ = (A.card.choose w : ℝ) * w.choose T.card := by
        exact_mod_cast (Nat.choose_mul (n := A.card) ht).symm
      _ ≤ (A.card.choose w : ℝ) * ((4 * (w:ℝ) / L) ^ T.card * A.card.choose T.card) :=
        mul_le_mul_of_nonneg_left rel (by positivity)
      _ = _ := by ring
  · have he : (A.powersetCard w).filter (T ⊆ ·) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro U hu
      obtain ⟨hU, hTU⟩ := mem_filter.mp hu
      obtain ⟨hUA, hUw⟩ := mem_powersetCard.mp hU
      exact ok ⟨Subset.trans hTU hUA, (card_le_card hTU).trans_eq hUw⟩
    rw [he, card_empty, Nat.cast_zero]
    positivity

lemma row_hits {A Q : Finset (Fin L)} (hL : 0 < L)
    (hA : L ≤ 2 * A.card) (hw : 8*w ≤ L) (hm : 8*m ≤ L) (hq : Q.card = m) :
    (((A.powersetCard w).filter (fun U => ¬Disjoint U Q)).card : ℝ) ≤
      ((A.powersetCard w).card : ℝ) * (1 - exp (-(8 * (m:ℝ) * w / L))) := by
  have hL' : (0:ℝ) < L := by exact_mod_cast hL
  have good : (A.powersetCard w).filter (fun U => Disjoint U Q) =
      (A \ Q).powersetCard w := by
    ext U
    simp only [mem_filter, mem_powersetCard, subset_sdiff]
    tauto
  have ratio : (A.card.choose w : ℝ) ≤ exp (8 * (m:ℝ) / L) ^ w * (A \ Q).card.choose w := by
    apply choose_ratio (exp_pos _).le
    intro i hi
    have hj : A.card ≤ (A \ Q).card + Q.card := card_le_card_sdiff_add_card
    have hd : (L:ℝ) ≤ 8 * (((A \ Q).card-i : ℕ) : ℝ) := by
      exact_mod_cast (show L ≤ 8 * ((A \ Q).card-i) by omega)
    have hdiff : ((A.card-i : ℕ) : ℝ) ≤ (((A \ Q).card-i : ℕ) : ℝ) + m := by
      exact_mod_cast (show A.card-i ≤ (A \ Q).card-i + m by omega)
    calc
      _ ≤ (((A \ Q).card-i : ℕ) : ℝ) + m := hdiff
      _ = (((A \ Q).card-i : ℕ) : ℝ) + 8 * (m:ℝ) / L * (L / 8 : ℝ) := by field_simp
      _ ≤ (((A \ Q).card-i : ℕ) : ℝ) + 8 * (m:ℝ) / L * (((A \ Q).card-i : ℕ) : ℝ) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (by linarith) (by positivity)) _
      _ = (8 * (m:ℝ) / L + 1) * (((A \ Q).card-i : ℕ) : ℝ) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (add_one_le_exp _) (by positivity)
  rw [← exp_nat_mul, show (w:ℝ) * (8 * (m:ℝ) / L) = 8 * m * w / L by ring] at ratio
  have low : ((A.powersetCard w).card : ℝ) * exp (-(8 * (m:ℝ) * w / L)) ≤
      (((A.powersetCard w).filter (fun U => Disjoint U Q)).card : ℝ) := by
    rw [good, card_powersetCard, card_powersetCard, exp_neg, ← div_eq_mul_inv,
        div_le_iff₀ (exp_pos _), mul_comm]
    exact ratio
  have split := card_filter_add_card_filter_not (s := A.powersetCard w)
    (fun U => Disjoint U Q)
  have split' := congrArg Nat.cast (α := ℕ) (β := ℝ) split
  rw [Nat.cast_add] at split'
  linarith

end Tasting.Rows
