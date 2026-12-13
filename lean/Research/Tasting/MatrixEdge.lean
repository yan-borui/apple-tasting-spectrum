import Research.Tasting.MatrixQuery
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! Edge constraints. First count prescribed edges, then choose their rectangle. -/

open Finset
noncomputable section
namespace Tasting.Rows

variable {N L w a b : ℕ}

private def appears (E : Finset (Fin L × Fin L)) (f : Chart L) : Prop :=
  ∀ e ∈ E, e.2 ∈ f e.1

private lemma bound_appears (hw : 0 < w) (hwL : 8*w ≤ L)
    (E : Finset (Fin L × Fin L)) : Bound w (appears E) ((4 * (w:ℝ) / L) ^ E.card) := by
  let ρ := 4 * (w:ℝ) / L
  let fibre (i : Fin L) := E.filter fun e => e.1 = i
  let T (i : Fin L) := (fibre i).image Prod.snd
  have ht (i : Fin L) : (T i).card = (fibre i).card := by
    apply card_image_of_injOn
    intro x hx y hy hxy
    exact Prod.ext ((mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm) hxy
  have hsum : ∑ i, (T i).card = E.card := by
    simp_rw [ht]
    simpa only [mem_univ, filter_true] using sum_card_fiberwise_eq_card_filter E univ Prod.fst
  refine (bound_product hw (fun i U => T i ⊆ U) (fun i => ρ ^ (T i).card)
    (fun i => by unfold ρ; positivity) ?_).mono ?_ ?_
  · intro i A hA
    exact row_contains (by omega) hA hwL _
  · intro f hf i y hy
    obtain ⟨e, he, rfl⟩ := mem_image.mp hy
    obtain ⟨heE, hei⟩ := mem_filter.mp he
    rw [← hei]
    exact hf e heE
  · rw [prod_pow_eq_pow_sum, hsum]

def weight (A B : Finset (Fin L)) (f : Chart L) : ℕ :=
  ∑ i ∈ B, (A ∩ col univ f i).card

private lemma weight_card (A B : Finset (Fin L)) (f : Chart L) :
    weight A B f = ((A ×ˢ B).filter (fun e => e.2 ∈ f e.1)).card := by
  have inter (i : Fin L) : A ∩ col univ f i = A.filter (fun j => i ∈ f j) := by
    ext j
    simp [col]
  have count := natCast_card_filter (R := ℕ) (fun e : Fin L × Fin L => e.2 ∈ f e.1) (A ×ˢ B)
  rw [Nat.cast_id, sum_product_right] at count
  simp [weight, inter, count]

private lemma bound_count {ι : Type} (s : Finset ι) (event : ι → Chart L → Prop)
    (p : ℝ) (h : ∀ x ∈ s, Bound w (event x) p) :
    Bound w (fun f => ∃ x ∈ s, event x f) (s.card * p) := by
  simpa only [sum_const, nsmul_eq_mul] using bound_union s event (fun _ => p) h

private lemma bound_rectangle (hw : 0 < w) (hwL : 8*w ≤ L)
    (A B : Finset (Fin L)) (k : ℕ) :
    Bound w (fun f => k < weight A B f)
      (((A.card * B.card).choose k : ℝ) * (4 * (w:ℝ) / L) ^ k) := by
  let S := (A ×ˢ B).powersetCard k
  have each (E) (hE : E ∈ S) :
      Bound w (appears E) ((4 * (w:ℝ) / L) ^ k) := by
    simpa only [(mem_powersetCard.mp hE).2] using bound_appears hw hwL E
  refine (bound_count S appears _ each).mono ?_ ?_
  · intro f h
    rw [weight_card] at h
    obtain ⟨E, hsub, hcard⟩ := exists_subset_card_eq h.le
    exact ⟨E, mem_powersetCard.mpr ⟨Subset.trans hsub (filter_subset _ _), hcard⟩,
      fun e he => (mem_filter.mp (hsub he)).2⟩
  · simp [S]

private lemma cost {ρ : ℝ} (hρ : 0 ≤ ρ) (ha : 0 < a)
    (hc : (L:ℝ) * (3 * (b:ℝ) * ρ) ^ 8 ≤ 1/8) :
    (L.choose a : ℝ) * ((L.choose b : ℝ) *
      (((a*b).choose (8*(a+b)) : ℝ) * ρ ^ (8*(a+b)))) ≤
      (1/8:ℝ)^a * (1/8:ℝ)^b := by
  let k := 8*(a+b)
  have hk : 0 < k := by unfold k; omega
  have hbin : ((a*b).choose k : ℝ) ≤ (3 * (b:ℝ)) ^ k := by
    refine (choose_le_three _ _).trans (pow_le_pow_left₀ (by positivity) ?_ _)
    rw [div_le_iff₀ (by positivity : (0:ℝ) < k), Nat.cast_mul]
    have hak : (a:ℝ) ≤ k := by exact_mod_cast (show a ≤ k by unfold k; omega)
    calc
      _ = 3 * (b:ℝ) * a := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hak (by positivity)
  have hchoose (i : ℕ) : (L.choose i:ℝ) ≤ (L:ℝ)^i := by exact_mod_cast Nat.choose_le_pow L i
  calc
    _ ≤ (L:ℝ)^a * ((L:ℝ)^b * ((3 * (b:ℝ)) ^ k * ρ ^ k)) := by
      gcongr
      · exact hchoose _
      · exact hchoose _
    _ = ((L:ℝ) * (3 * (b:ℝ) * ρ)^8) ^ (a+b) := by
      rw [mul_pow (L:ℝ), ← pow_mul, pow_add (L:ℝ), mul_pow (3 * (b:ℝ))]
      unfold k
      ring
    _ ≤ (1/8:ℝ)^(a+b) := pow_le_pow_left₀ (by positivity) hc _
    _ = _ := pow_add _ _ _

private def over (a b : ℕ) (f : Chart L) : Prop :=
  ∃ A ∈ (univ : Finset (Fin L)).powersetCard a,
  ∃ B ∈ (univ : Finset (Fin L)).powersetCard b, 8*(a+b) < weight A B f

private lemma bound_over (hw : 0 < w) (hwL : 8*w ≤ L) (ha : 0 < a)
    (hc : (L:ℝ) * (3 * (b:ℝ) * (4 * (w:ℝ) / L)) ^ 8 ≤ 1/8) :
    Bound (L := L) w (over a b) ((1/8:ℝ)^a * (1/8:ℝ)^b) := by
  let k := 8*(a+b)
  let p := ((a*b).choose k : ℝ) * (4 * (w:ℝ) / L)^k
  let S (n) := (univ : Finset (Fin L)).powersetCard n
  let bad (A B : Finset (Fin L)) (f : Chart L) := k < weight A B f
  have each (A) (hA : A ∈ S a) (B) (hB : B ∈ S b) : Bound w (bad A B) p := by
    simpa only [p, bad, (mem_powersetCard.mp hA).2, (mem_powersetCard.mp hB).2] using
      bound_rectangle hw hwL A B k
  apply (bound_count (S a) (fun A f => ∃ B ∈ S b, bad A B f) _
    (fun A hA => bound_count (S b) (bad A) p (each A hA))).mono (fun _ h => h)
  simp only [S, card_powersetCard, card_univ, Fintype.card_fin]
  exact cost (by positivity) ha hc

private lemma series (n : ℕ) :
    (∑ i ∈ range n, (1/8:ℝ)^(i+1)) ≤ 1/2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    simp_rw [pow_succ (1/8:ℝ) (_ + 1)]
    rw [← sum_mul]
    linarith

def crowded (N : ℕ) (f : Chart L) : Prop :=
  ∃ A B : Finset (Fin L), B.card ^ 10 ≤ N ∧ 8 * (A.card + B.card) < weight A B f

lemma bound_edges (hw : 0 < w) (hwL : 8*w ≤ L)
    (hc : ∀ b : ℕ, b ^ 10 ≤ N →
      (L:ℝ) * (3 * (b:ℝ) * (4 * (w:ℝ) / L)) ^ 8 ≤ 1/8) :
    Bound (L := L) w (crowded N) (1/4) := by
  let S := (range L).filter fun i => (i+1)^10 ≤ N
  let r (i : ℕ) := (1/8:ℝ)^(i+1)
  let event (i : ℕ) (f : Chart L) := ∃ j ∈ S, over (i+1) (j+1) f
  have row (i : ℕ) (_hi : i ∈ range L) :
      Bound (L := L) w (event i) (r i * ∑ j ∈ S, r j) := by
    rw [mul_sum]
    exact bound_union S (fun j => over (i+1) (j+1)) (fun j => r i * r j)
      (fun j hj => bound_over hw hwL (by omega) (hc _ (mem_filter.mp hj).2))
  refine (bound_union (range L) event (fun i => r i * ∑ j ∈ S, r j) row).mono ?_ ?_
  · rintro f ⟨A, B, hB, h⟩
    have ha : 0 < A.card := card_pos.mpr (by
      by_contra! hempty
      simp [hempty, weight] at h)
    have hb : 0 < B.card := card_pos.mpr (by
      by_contra! hempty
      simp [hempty, weight] at h)
    have haL : A.card ≤ L := by simpa using card_le_univ A
    have hbL : B.card ≤ L := by simpa using card_le_univ B
    refine ⟨A.card - 1, mem_range.mpr (by omega), B.card - 1, ?_, ?_⟩
    · exact mem_filter.mpr ⟨mem_range.mpr (by omega), by rwa [Nat.sub_add_cancel hb]⟩
    · rw [Nat.sub_add_cancel ha, Nat.sub_add_cancel hb]
      exact ⟨A, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩,
        B, mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, h⟩
  · have hS : (∑ j ∈ S, r j) ≤ 1/2 := by
      refine le_trans ?_ (series L)
      exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    rw [← sum_mul]
    refine (mul_le_mul (series L) hS (by unfold r; positivity) (by norm_num)).trans ?_
    norm_num

end Tasting.Rows
