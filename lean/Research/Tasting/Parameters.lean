import Research.Tasting.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

open Real
namespace Tasting
namespace Params

private theorem small {N L b w : ℕ} {u t : ℝ}
    (hu : 1 ≤ u) (hu4 : u^4 ≤ (N:ℝ)) (ht : 0 < t) (he : t^2 = N*u)
    (hl : 0 < (L:ℝ)) (hl' : (L:ℝ) ≤ N) (hw : t*w ≤ 2*L*u)
    (hb : b^10 ≤ N) (hn : 8 * (24:ℝ)^8 ≤ N) :
    (L:ℝ) * (3 * (b:ℝ) * (4 * (w:ℝ) / L)) ^ 8 ≤ 1/8 := by
  have up : 0 < u := by linarith
  have np : 0 < (N:ℝ) := hl.trans_le hl'
  have bb : (b:ℝ)^8 ≤ N := by
    exact_mod_cast (show b^8 ≤ N by
      by_cases hb0 : b = 0
      · simp [hb0]
      exact le_trans (Nat.pow_le_pow_right (by omega : 0 < b) (by decide : 8 ≤ 10)) hb)
  have step : (3:ℝ) * b * (4 * (w:ℝ) / L) ≤ 24 * b * u / t := by
    apply le_trans _ (show 3*(b:ℝ)*(8*u/t) ≤ 24*b*u/t by apply le_of_eq; ring)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [div_le_div_iff₀ hl ht]
    linarith
  calc
    _ ≤ (N:ℝ) * (24 * (b:ℝ) * u / t)^8 := by gcongr
    _ = 24^8 * (b:ℝ)^8 * u^4 / (N:ℝ)^3 := by
      rw [div_pow, show t^8 = (N:ℝ)^4 * u^4 by
        rw [show 8 = 2*4 by decide, pow_mul, he, mul_pow]]
      field_simp
    _ ≤ 24^8 * (N:ℝ) * N / (N:ℝ)^3 := by gcongr
    _ ≤ _ := by field_simp; linarith

private theorem cover {L m w : ℕ} {t u : ℝ} (hu : 1 ≤ u)
    (ht : 16 ≤ t) (hw : exp (16*u) ≤ (w:ℝ)) (hw' : (w:ℝ) ≤ exp (17*u))
    (hm : t ≤ 16*m) (hm' : 8*(m:ℝ) ≤ t)
    (hl : t*w ≤ 2*(L:ℝ)*u) (hl' : (L:ℝ)*u ≤ t*w) :
    (m:ℝ) * log (3 * L / (m:ℝ)) + 2 ≤ L * exp (-(8 * (m:ℝ) * w / L)) := by
  have tp : 0 < t := by linarith
  have up : 0 < u := by linarith
  have wp : 0 < (w:ℝ) := (exp_pos _).trans_le hw
  have lp : 0 < (L:ℝ) := by
    by_contra! h
    exact (not_le.mpr (mul_pos tp wp)) (hl.trans (mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) up.le))
  have mp : 0 < (m:ℝ) := by linarith
  have ratio : 3 * L / (m:ℝ) ≤ exp (23*u) := by
    have h48 : 48 ≤ exp (6*u) := by
      rw [show 6*u=3*u+3*u by ring, exp_add]
      have low : 7 ≤ exp (3*u) := by
        rw [show 3*u=u+(u+u) by ring, exp_add, exp_add]
        have h : 2 ≤ exp u := by linarith [add_one_le_exp u]
        exact (by norm_num : (7:ℝ) ≤ 2*(2*2)).trans (by gcongr)
      exact (by norm_num : (48:ℝ) ≤ 7*7).trans (by gcongr)
    rw [show 23*u=6*u+17*u by ring, exp_add]
    apply le_trans _ (mul_le_mul h48 hw' wp.le (exp_pos _).le)
    apply (div_le_iff₀ mp).mpr
    linarith only [mul_le_mul_of_nonneg_left hu lp.le, hl',
      mul_le_mul_of_nonneg_right hm wp.le]
  have logbd : log (3 * L / (m:ℝ)) ≤ 23*u := by
    simpa only [log_exp] using log_le_log (by positivity) ratio
  have ex : -(2*u) ≤ -(8 * (m:ℝ) * w / L) := by
    apply neg_le_neg
    exact (div_le_iff₀ lp).mpr (by linarith [mul_le_mul_of_nonneg_right hm' wp.le])
  have huge : 49 * u^2 ≤ exp (14*u) := by
    rw [show 14*u=7*u+7*u by ring, exp_add]
    have q : 7*u ≤ exp (7*u) := by linarith [add_one_le_exp (7*u)]
    exact (show 49*u^2 = 7*u*(7*u) by ring).le.trans (by gcongr)
  calc
    _ ≤ 5*t*u := by
      linarith only [mul_le_mul_of_nonneg_left logbd mp.le,
        mul_le_mul_of_nonneg_right hm' up.le, mul_le_mul ht hu zero_le_one tp.le]
    _ ≤ (L:ℝ)*exp (-(2*u)) := by
      apply le_of_mul_le_mul_right _ up
      have h1 : 49*u^2 ≤ (w:ℝ)*exp (-(2*u)) := by
        apply huge.trans
        rw [show 14*u=16*u+ -(2*u) by ring, exp_add]
        exact mul_le_mul_of_nonneg_right hw (exp_pos _).le
      linarith only [mul_le_mul_of_nonneg_left h1 tp.le,
        mul_le_mul_of_nonneg_right hl (exp_pos (-(2*u))).le, mul_pos tp (sq_pos_of_pos up)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (exp_le_exp.mpr ex) lp.le

end Params

/-- The constants are uniform in both the scale and the block parameter. -/
theorem block_at (matrix : FiniteBlocks) (N : ℕ) (u : ℝ)
    (hn8 : 8*24^8 ≤ N) (hu : 1 ≤ u) (hlN : 64*u ≤ log N) :
    ∃ (L m w : ℕ) (P : Fin L → Finset (Fin L)), GoodBlock N L m w P ∧
      0 < L ∧ m ≤ (N / L) * w ∧
      sqrt (N * u) ≤ 20 * m ∧ log (1 + 2 * (w:ℝ)) ≤ 20 * u := by
  have up : 0 < u := by linarith
  have hN : 8*(24:ℝ)^8 ≤ N := by exact_mod_cast hn8
  have np : 0 < (N:ℝ) := by linarith
  have exn : exp (64*u) ≤ N := (exp_le_exp.mpr hlN).trans_eq (exp_log np)
  have us : u^4 ≤ (N:ℝ) := by
    have le : u ≤ exp u := by linarith [add_one_le_exp u]
    calc
      _ ≤ (exp u)^4 := by gcongr
      _ = exp (4*u) := by simpa using (exp_nat_mul u 4).symm
      _ ≤ _ := (exp_le_exp.mpr (by linarith : 4*u ≤ 64*u)).trans exn
  have large : 256*u ≤ N := by
    have e : 32*u ≤ exp (32*u) := by linarith [add_one_le_exp (32*u)]
    have q := mul_le_mul e e (by positivity) (exp_pos _).le
    rw [← exp_add, show 32*u+32*u=64*u by ring] at q
    nlinarith
  let t := sqrt (N*u)
  have tp : 0 < t := sqrt_pos_of_pos (by positivity)
  have te : t^2 = N*u := sq_sqrt (by positivity)
  have ht : 16*u ≤ t := le_sqrt_of_sq_le (by
    linarith only [mul_le_mul_of_nonneg_right large up.le])
  have ht16 : 16 ≤ t := by linarith
  let m := ⌊t/8⌋₊
  have ml : (m:ℝ) ≤ t/8 := Nat.floor_le (by positivity)
  have mu : t/8 < (m:ℝ)+1 := Nat.lt_floor_add_one _
  have hm : t ≤ 16*m := by linarith
  have hm' : 8*(m:ℝ) ≤ t := by linarith
  have mp : 0 < m := by exact_mod_cast (by linarith : 0 < (m:ℝ))
  let w := ⌈exp (16*u)⌉₊
  have hw : exp (16*u) ≤ (w:ℝ) := Nat.le_ceil _
  have wp : 0 < (w:ℝ) := (exp_pos _).trans_le hw
  have wbig : 16*u ≤ w := by linarith [add_one_le_exp (16*u)]
  have hw' : (w:ℝ) ≤ exp (17*u) := by
    have a : (w:ℝ) < exp (16*u) + 1 := Nat.ceil_lt_add_one (exp_pos _).le
    rw [show 17*u=16*u+u by ring, exp_add]
    linarith [mul_le_mul_of_nonneg_left (show 2 ≤ exp u by linarith [add_one_le_exp u])
      (exp_pos (16*u)).le, add_one_le_exp (16*u)]
  have w2 : (w:ℝ)^2 ≤ N := by
    rw [sq]
    apply le_trans (mul_le_mul hw' hw' wp.le (exp_pos _).le)
    rw [← exp_add]
    exact (exp_le_exp.mpr (by linarith : 17*u+17*u ≤ 64*u)).trans exn
  let L := ⌊t*w/u⌋₊
  have l1 : (L:ℝ) ≤ t*w/u := Nat.floor_le (by positivity)
  have l2 : t*w/u < (L:ℝ)+1 := Nat.lt_floor_add_one _
  have hl' := (le_div_iff₀ up).mp l1
  have hl : t*w ≤ 2*(L:ℝ)*u := by
    linarith only [(div_lt_iff₀ up).mp l2,
      mul_le_mul_of_nonneg_left wbig tp.le, mul_le_mul_of_nonneg_right ht16 up.le, up]
  have l8w : 8*(w:ℝ) ≤ L := by
    apply le_of_mul_le_mul_right _ up
    linarith only [hl, mul_le_mul_of_nonneg_right ht wp.le]
  have l8m : 8*(m:ℝ) ≤ L := by
    apply le_of_mul_le_mul_right _ up
    linarith only [hl, mul_le_mul_of_nonneg_left wbig tp.le,
      mul_le_mul_of_nonneg_right hm' up.le, mul_pos tp up]
  have lp : 0 < (L:ℝ) := by linarith
  have lN : (L:ℝ) ≤ N := by
    apply le_trans l1
    rw [div_le_iff₀ up, ← te, sq]
    exact mul_le_mul_of_nonneg_left (by nlinarith) tp.le
  have lpos : 0 < L := by exact_mod_cast lp
  obtain ⟨P,hP⟩ := matrix N L m w mp (by exact_mod_cast wp)
    (by exact_mod_cast l8m) (by exact_mod_cast l8w)
    (Params.cover hu ht16 hw hw' hm hm' hl hl')
    (fun b hb => Params.small hu us tp te lp lN hl hb hN)
  refine ⟨L,m,w,P,hP,lpos,?_,?_,?_⟩
  · have bound : (N:ℝ) ≤ 2 * ((N/L:ℕ):ℝ) * L := by
      have one : 1 ≤ N / L := (Nat.le_div_iff_mul_le lpos).mpr (by
        simpa using (show L ≤ N by exact_mod_cast lN))
      have e := Nat.mod_add_div N L
      have q := Nat.mod_lt N lpos
      have r := Nat.mul_le_mul_left L one
      rw [Nat.mul_one] at r
      have key : N ≤ L * (N/L) + L * (N/L) := by omega
      rw [show 2 * ((N/L:ℕ):ℝ) * L = L * ((N/L:ℕ):ℝ) + L * ((N/L:ℕ):ℝ) by ring]
      exact_mod_cast key
    have b : (m:ℝ) ≤ ((N/L:ℕ):ℝ) * w := by
      apply le_of_mul_le_mul_right _ lp
      apply le_of_mul_le_mul_right _ up
      have k1 := mul_le_mul_of_nonneg_right hm' (mul_pos lp up).le
      have k2 := mul_le_mul_of_nonneg_left hl' tp.le
      have k3 := mul_le_mul_of_nonneg_right bound (mul_pos wp up).le
      linarith only [k1, k2, k3, congrArg (fun x : ℝ => x * w) te,
        mul_pos np (mul_pos wp up)]
    exact_mod_cast b
  · change t ≤ 20*(m:ℝ)
    linarith
  · apply (log_le_iff_le_exp (by positivity)).mpr
    rw [show 20*u=17*u+3*u by ring, exp_add]
    linarith [mul_le_mul_of_nonneg_left
      (show 3 ≤ exp (3*u) by linarith [add_one_le_exp (3*u)]) (exp_pos (17*u)).le]

/-- The finite construction only needs this single quantitative logarithmic bound. -/
theorem params_at (matrix : FiniteBlocks) (g : ℕ → ℝ)
    (hlow : ∃ N, ∀ t ≥ N, 1 ≤ g t)
    (hg : ∃ N, ∀ t ≥ N, g t ≤ (1/64) * log t) : HasBlocks g := by
  obtain ⟨n,hn⟩ := hlow
  obtain ⟨k,hk⟩ := hg
  refine ⟨20, by norm_num, max (max n k) (8*24^8), ?_⟩
  intro N hN
  obtain ⟨hnk, hn8⟩ := max_le_iff.mp hN
  exact block_at matrix N (g N) hn8 (hn N (max_le_iff.mp hnk).1)
    (by linarith [hk N (max_le_iff.mp hnk).2])

theorem params (matrix : FiniteBlocks) : BlocksAtRates := by
  intro g hlow hg
  exact params_at matrix g hlow (hg (1/64) (by norm_num))

#print axioms params

end Tasting
