import Research.Tasting.Lower
import Research.Tasting.UpperAccount

open Finset
open scoped Classical
noncomputable section

namespace Tasting
namespace Upper

variable {X H : Type} [DecidableEq H] [DecidableEq X]
    {P col : X → Finset H} {S : Finset X} {s : Memory X} {z : X}
    {truth : H} {r D K : ℕ}

private theorem turn (a : Assignment P S r D col) (v : Valid P S r D K truth s)
    (hr : 1 ≤ r) (hD : 1 ≤ D) (hK : 1 ≤ K) (hz : z ∈ S) (p : Bool)
    (hp : p = guess P r D K s z) :
    let b := label P truth z
    let u := update s z (if p then some b else none)
    Valid P S r D K truth u ∧
    hits P u.skips truth = hits P s.skips truth + (if p = false ∧ b = true then 1 else 0) ∧
    account P col S r D K u + (if p = true ∧ b = false then (K : ℝ)*D else 0) ≤
      account P col S r D K s + 4*D := by
  dsimp only
  cases hk : s.known z with
  | some b =>
    have he : p = b := by rw [hp, guess, hk]
    rw [he, v.live z b hk, update.eq_def, hk]
    refine ⟨v, ?_, ?_⟩
    · cases b <;> simp
    · cases b <;> simp
  | none =>
    by_cases trigger : K ≤ visits s.skips z ∨ Heavy P r D K s z
    · have he : p = true := by simp [hp, guess, hk, trigger]
      rw [he, update.eq_def, hk]
      refine ⟨v.revealed hk, ?_, ?_⟩
      · simp [reveal]
      · have pay := account_reveal a v hz hk (label P truth z) trigger
        simpa using pay.trans (le_add_of_nonneg_right
          (show (0 : ℝ) ≤ 4 * D by positivity))
    · have he : p = false := by simp [hp, guess, hk, trigger]
      rw [he, update.eq_def, hk]
      have low : visits s.skips z < K := lt_of_not_ge fun h => trigger (.inl h)
      have light : ¬Heavy P r D K s z := fun h => trigger (.inr h)
      refine ⟨v.passed hr hD hK hz low light, ?_, ?_⟩
      · simp [pass, hits, label]
      · simpa using account_pass a v hr hK hz hk light

private theorem count_next (f : ℕ → Prop) [DecidablePred f] (t : ℕ) :
    ((range (t+1)).filter f).card =
    ((range t).filter f).card + (if f t then 1 else 0) := by
  by_cases ht : f t <;> simp [range_add_one, filter_insert, ht]

private def state (x : ℕ → X) (y p : ℕ → Bool) (t : ℕ) : Memory X :=
  replay t (fun i => (x i, if p i then some (y i) else none))

private theorem state_next (x : ℕ → X) (y p : ℕ → Bool) (t : ℕ) :
    state x y p (t+1) = update (state x y p t) (x t) (if p t then some (y t) else none) := by
  rfl

/-- The offline assignment may depend on the full sequence. Every invocation
    of the learner itself uses just the feedback visible at that time. -/
theorem trajectory (a : Assignment P S r D col)
    (hr : 1 ≤ r) (hD : 1 ≤ D) (hK : 1 ≤ K) (T : ℕ)
    (x : ℕ → X) (inside : ∀ t < T, x t ∈ S) (h : H) (p : ℕ → Bool)
    (hp : Plays (learner P r D K) x (fun t => label P h (x t)) p T) :
    let y := fun t => label P h (x t)
    K * ((range T).filter (fun t => p t = true ∧ y t = false)).card ≤ 4*T ∧
    ((range T).filter (fun t => p t = false ∧ y t = true)).card ≤ limit r D K := by
  let y := fun t => label P h (x t)
  let fp := fun t => p t = true ∧ y t = false
  let fn := fun t => p t = false ∧ y t = true
  have invariant (t : ℕ) (ht : t ≤ T) :
      Valid P S r D K h (state x y p t) ∧
      hits P (state x y p t).skips h = ((range t).filter fn).card ∧
      account P col S r D K (state x y p t) +
        (((range t).filter fp).card : ℝ) * (K*D) ≤ (t : ℝ) * (4*D) := by
    induction t with
    | zero =>
      change Valid P S r D K h start ∧ hits P (start : Memory X).skips h = _ ∧
        account P col S r D K start + _ ≤ _
      exact ⟨valid_start, by simp [start, hits], by simp [account_start]⟩
    | succ t ih =>
      obtain ⟨v, misses, balance⟩ := ih (Nat.le_of_succ_le ht)
      have ht' : t < T := ht
      obtain ⟨v', misses', balance'⟩ := turn a v hr hD hK (inside t ht') (p t) (hp t ht')
      rw [state_next]
      refine ⟨v', ?_, ?_⟩
      · rw [count_next, ← misses]
        exact misses'
      · rw [count_next, Nat.cast_add, Nat.cast_add, Nat.cast_one]
        by_cases hf : fp t
        · rw [ite_eq_left hf, Nat.cast_one]
          rw [ite_eq_left (show p t = true ∧ label P h (x t) = false from hf)] at balance'
          linarith only [balance, balance']
        · rw [ite_eq_right hf, Nat.cast_zero]
          rw [ite_eq_right (show ¬(p t = true ∧ label P h (x t) = false) from hf)] at balance'
          linarith only [balance, balance']
  obtain ⟨v, misses, balance⟩ := invariant T le_rfl
  constructor
  · have bound : (D : ℝ) * ((K : ℝ) * ((range T).filter fp).card) ≤
        (D : ℝ) * (4 * (T : ℝ)) := by
      have nn : 0 ≤ account P col S r D K (state x y p T) := account_nonneg
      linarith only [balance, nn]
    have hd : 0 < (D : ℝ) := by positivity
    exact_mod_cast (le_of_mul_le_mul_left bound hd)
  · exact misses.ge.trans v.misses

end Upper

theorem potential_bound : Potential := by
  intro X H _ _ P T r D K hr hD hK sparse
  refine ⟨Upper.learner P r D K, ?_⟩
  intro x h
  refine ⟨plays_exists _ _ _ _, ?_⟩
  intro p hp
  let S := (range T).image x
  have size : S.card ≤ T := card_image_le.trans (card_range T).le
  obtain ⟨col, cols, rs⟩ := sparse S size
  have a : Upper.Assignment P S r D col := ⟨cols, rs⟩
  exact Upper.trajectory a hr hD hK T x
    (fun t ht => mem_image_of_mem x (mem_range.mpr ht)) h p hp

end Tasting

#print axioms Tasting.potential_bound
