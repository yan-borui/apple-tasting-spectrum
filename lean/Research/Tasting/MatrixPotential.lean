import Research.Tasting.MatrixRow

/-! Conditional averages on the unfinished matrix. A certificate gives an upper
bound for a bad event and remains valid under an arbitrary finite union. -/

open Finset
noncomputable section
namespace Tasting.Rows

abbrev Chart (L : ℕ) := Fin L → Finset (Fin L)

variable {L w : ℕ}

/-- Rows in the set R are already filled in. -/
def col (R : Finset (Fin L)) (f : Chart L) (i : Fin L) : Finset (Fin L) :=
  R.filter (fun j => i ∈ f j)

def valid (w : ℕ) (R : Finset (Fin L)) (f : Chart L) : Prop :=
  (∀ j ∈ R, (f j).card = w) ∧ (∀ i, (col R f i).card ≤ 2 * w)

def free (w : ℕ) (R : Finset (Fin L)) (f : Chart L) : Finset (Fin L) :=
  univ.filter fun i => (col R f i).card < 2 * w

private lemma enough {R : Finset (Fin L)} {f : Chart L}
    (hw : 0 < w) (ok : valid w R f) : L ≤ 2 * (free w R f).card := by
  let full := univ.filter (fun i => ¬ (col R f i).card < 2*w)
  have total : ∑ i, (col R f i).card = R.card * w := by
    calc
      _ = ∑ i : Fin L, ∑ j ∈ R, if i ∈ f j then 1 else 0 := by simp [col]
      _ = ∑ j ∈ R, (f j).card := by rw [sum_comm]; simp
      _ = ∑ _ ∈ R, w := sum_congr rfl ok.1
      _ = _ := by simp
  have hfull : full.card * 2 * w ≤ L * w := by
    calc
      _ = ∑ _ ∈ full, 2*w := by rw [sum_const, smul_eq_mul, mul_assoc]
      _ ≤ ∑ i ∈ full, (col R f i).card := sum_le_sum fun i hi =>
        le_of_not_gt (mem_filter.mp hi).2
      _ ≤ ∑ i, (col R f i).card := sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
      _ = R.card * w := total
      _ ≤ L*w := Nat.mul_le_mul_right _ (by simpa using card_le_univ R)
  have hf := Nat.le_of_mul_le_mul_right hfull hw
  have he : (free w R f).card + full.card = L := by
    simpa only [free, full, card_univ, Fintype.card_fin] using
      card_filter_add_card_filter_not (s := univ) (fun i => (col R f i).card < 2*w)
  omega

private lemma extend {R : Finset (Fin L)} {f : Chart L} {j : Fin L} {U : Finset (Fin L)}
    (ok : valid w R f) (hj : j ∉ R) (hu : U ∈ (free w R f).powersetCard w) :
    valid w (insert j R) (Function.update f j U) := by
  obtain ⟨hU, hcard⟩ := mem_powersetCard.mp hu
  constructor
  · intro k hk
    rcases mem_insert.mp hk with rfl | hk
    · simpa
    · have hkj : k ≠ j := by rintro rfl; contradiction
      simpa [hkj] using ok.1 k hk
  · intro i
    have cold : R.filter (fun k => i ∈ Function.update f j U k) = col R f i := by
      apply filter_congr
      intro k hk
      have hkj : k ≠ j := by rintro rfl; contradiction
      simp [hkj]
    unfold col
    rw [filter_insert, cold, Function.update_self]
    split
    · next hi =>
      exact (card_insert_le _ _).trans (mem_filter.mp (hU hi)).2
    · exact ok.2 i

/-- A potential starts below the budget, is nonnegative, majorizes the
indicator on completed matrices, and decreases on average at each row. -/
def Bound (w : ℕ) (E : Chart L → Prop) (p : ℝ) : Prop :=
  ∃ V : Finset (Fin L) → Chart L → ℝ,
    (∀ f, V ∅ f ≤ p) ∧ (∀ R f, 0 ≤ V R f) ∧ (∀ f, E f → 1 ≤ V univ f) ∧
    ∀ R f (j : Fin L), j ∉ R → valid w R f →
      (∑ U ∈ (free w R f).powersetCard w, V (insert j R) (Function.update f j U)) ≤
        ((free w R f).powersetCard w).card * V R f

variable {E F : Chart L → Prop} {p q : ℝ}

lemma Bound.mono (h : Bound w E p) (he : ∀ f, F f → E f) (hp : p ≤ q) : Bound w F q := by
  obtain ⟨V, h0, hn, h1, hs⟩ := h
  exact ⟨V, fun f => (h0 f).trans hp, hn, fun f hf => h1 f (he f hf), hs⟩

lemma Bound.add (h : Bound w E p) (g : Bound w F q) :
    Bound w (fun f => E f ∨ F f) (p + q) := by
  obtain ⟨V, h0, hn, h1, hs⟩ := h
  obtain ⟨W, g0, gn, g1, gs⟩ := g
  refine ⟨fun R f => V R f + W R f, fun f => add_le_add (h0 f) (g0 f),
    fun R f => add_nonneg (hn R f) (gn R f), ?_, ?_⟩
  · rintro f (he | he)
    · exact (h1 f he).trans (le_add_of_nonneg_right (gn _ _))
    · exact (g1 f he).trans (le_add_of_nonneg_left (hn _ _))
  · intro R f j hj ok
    rw [sum_add_distrib, mul_add]
    exact add_le_add (hs R f j hj ok) (gs R f j hj ok)

lemma bound_union {ι : Type} (s : Finset ι) (event : ι → Chart L → Prop)
    (cost : ι → ℝ) (h : ∀ x ∈ s, Bound w (event x) (cost x)) :
    Bound w (fun f => ∃ x ∈ s, event x f) (∑ x ∈ s, cost x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ _ => 0, by simp⟩
  | @insert x s hx ih =>
    rw [sum_insert hx]
    refine ((h x (mem_insert_self ..)).add
      (ih (fun y hy => h y (mem_insert_of_mem hy)))).mono ?_ le_rfl
    rintro f ⟨y, hy, hey⟩
    rcases mem_insert.mp hy with rfl | hy
    · exact Or.inl hey
    · exact Or.inr ⟨y, hy, hey⟩

lemma Bound.avoid (h : Bound w E p) (h1 : p < 1) (hw : 0 < w) (hL : 8*w ≤ L) :
    ∃ f, valid w univ f ∧ ¬E f := by
  obtain ⟨V, h0, _, hbad, hs⟩ := h
  have fill (R : Finset (Fin L)) : ∃ f, valid w R f ∧ V R f < 1 := by
    induction R using Finset.induction_on with
    | empty => exact ⟨fun _ => ∅, by simp [valid, col], (h0 _).trans_lt h1⟩
    | @insert j R hj ih =>
      obtain ⟨f, ok, hv⟩ := ih
      let s := (free w R f).powersetCard w
      have hf := enough hw ok
      have hp : 0 < (s.card:ℝ) := by
        unfold s
        rw [card_powersetCard]
        exact_mod_cast Nat.choose_pos (show w ≤ (free w R f).card by omega)
      by_contra! fail
      have hle : (s.card:ℝ) ≤ s.card * V R f := by
        calc
          _ = ∑ _ ∈ s, (1:ℝ) := by simp
          _ ≤ ∑ U ∈ s, V (insert j R) (Function.update f j U) :=
            sum_le_sum fun U hu => fail _ (extend ok hj hu)
          _ ≤ _ := hs _ _ j hj ok
      exact (not_le.mpr (mul_lt_of_lt_one_right hp hv)) hle
  obtain ⟨f, ok, hv⟩ := fill univ
  exact ⟨f, ok, fun he => (not_le.mpr hv) (hbad _ he)⟩

/-- A conjunction of single-row predicates costs the product of the
corresponding one-step bounds, even though available sets depend on the past. -/
lemma bound_product (hw : 0 < w) (event : Fin L → Finset (Fin L) → Prop)
    [∀ i, DecidablePred (event i)] (p : Fin L → ℝ) (hp : ∀ i, 0 ≤ p i)
    (step : ∀ (i : Fin L) (A : Finset (Fin L)), L ≤ 2 * A.card →
      (((A.powersetCard w).filter (event i)).card : ℝ) ≤
        (A.powersetCard w).card * p i) :
    Bound w (fun f => ∀ i, event i (f i)) (∏ i, p i) := by
  let factor := fun (R : Finset (Fin L)) (f : Chart L) (i : Fin L) =>
    if i ∈ R then (if event i (f i) then (1:ℝ) else 0) else p i
  have fnn (R) (f) (i) : 0 ≤ factor R f i := by
    unfold factor
    split
    · split <;> norm_num
    · exact hp _
  refine ⟨fun R f => ∏ i, factor R f i, by simp [factor],
    fun R f => prod_nonneg fun i _ => fnn R f i, ?_, ?_⟩
  · intro f he
    simp [factor, he]
  · intro R f j hj ok
    let u := (univ : Finset (Fin L)).erase j
    let s := (free w R f).powersetCard w
    let C := ∏ i ∈ u, factor R f i
    have hpC : 0 ≤ C := prod_nonneg fun i _ => fnn R f i
    have update (U : Finset (Fin L)) :
        (∏ i, factor (insert j R) (Function.update f j U) i) =
          C * (if event j U then 1 else 0) := by
      rw [← prod_erase_mul _ _ (mem_univ j)]
      congr 1
      · apply prod_congr rfl
        intro i hi
        have hne := (mem_erase.mp hi).1
        simp [factor, hne]
      · simp [factor]
    simp_rw [update]
    rw [← mul_sum, sum_boole, ← prod_erase_mul _ (factor R f) (mem_univ j)]
    have hjp : factor R f j = p j := by simp [factor, hj]
    rw [hjp, mul_left_comm (s.card : ℝ)]
    exact mul_le_mul_of_nonneg_left (step _ _ (enough hw ok)) hpC

end Tasting.Rows
