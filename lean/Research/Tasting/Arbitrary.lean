import Research.Tasting.Upper

open Finset
open scoped Classical
noncomputable section

namespace Tasting
namespace Arbitrary

variable {X H : Type}

def label (P : X → Set H) (h : H) (x : X) : Bool := decide (h ∈ P x)

/-- Only the incidences charged to a column need to form a finite set. -/
def Sparse (P : X → Set H) (T r D : ℕ) : Prop :=
  ∀ S : Finset X, S.card ≤ T → ∃ col : X → Finset H,
    (∀ x ∈ S, (col x : Set H) ⊆ P x ∧ (col x).card ≤ D) ∧
    ∀ h, (S.filter (fun x => h ∈ P x ∧ h ∉ col x)).card ≤ r

def matrix (P : X → Set H) (R : Finset H) (x : X) : Finset H :=
  R.filter (fun h => h ∈ P x)

/-- A positive decision needs only a finite witness, even for an infinite column. -/
def Heavy (P : X → Set H) (r D K : ℕ) (s : Upper.Memory X) (z : X) : Prop :=
  ∃ R : Finset H, Upper.Heavy (matrix P R) r D K s z

def guess (P : X → Set H) (r D K : ℕ) (s : Upper.Memory X) (z : X) : Bool :=
  match s.known z with
  | some b => b
  | none => if K ≤ Upper.visits s.skips z ∨ Heavy P r D K s z then true else false

def learner (P : X → Set H) (r D K : ℕ) : Strategy X :=
  fun t v z => guess P r D K (Upper.replay t v) z

variable {P : X → Set H} {R U : Finset H} {h : H} {T r D K : ℕ}
    {s : Upper.Memory X} {z : X}

theorem label_matrix (P : X → Set H) (hh : h ∈ R) :
    Tasting.label (matrix P R) h = label P h := by
  funext x
  simp [Tasting.label, label, matrix, hh]

private theorem hits_eq (P : X → Set H) (hh : h ∈ R) (hu : h ∈ U) (l : List X) :
    Upper.hits (matrix P R) l h = Upper.hits (matrix P U) l h := by
  induction l with
  | nil => rfl
  | cons x l ih => simp [Upper.hits, ih, matrix, hh, hu]

private theorem heavy_mono (sub : R ⊆ U) (heavy : Upper.Heavy (matrix P R) r D K s z) :
    Upper.Heavy (matrix P U) r D K s z := by
  obtain ⟨B, ok, card, high⟩ := heavy
  refine ⟨B, ?_, card, high.trans_eq ?_⟩
  · intro h hh
    obtain ⟨pos, live⟩ := ok h hh
    obtain ⟨hr, hz⟩ := mem_filter.mp pos
    refine ⟨mem_filter.mpr ⟨sub hr, hz⟩, ?_⟩
    intro x b hb
    rw [label_matrix P (sub hr), ← label_matrix P hr]
    exact live x b hb
  · apply sum_congr rfl
    intro h hh
    have hr := (mem_filter.mp (ok h hh).1).1
    rw [Upper.weight, Upper.weight, hits_eq P hr (sub hr)]

private theorem guess_eq (same : Heavy P r D K s z ↔ Upper.Heavy (matrix P R) r D K s z) :
    guess P r D K s z = Upper.guess (matrix P R) r D K s z := by
  cases hk : s.known z <;> simp [guess, Upper.guess, hk, same]

/-- The finite restriction is chosen after the play and used only in the proof.
    Keep the target and one witness for each successful weight test. -/
private theorem finite_play (x : ℕ → X) (y p : ℕ → Bool) (h : H)
    (hp : Plays (learner P r D K) x y p T) :
    ∃ U : Finset H, h ∈ U ∧ Plays (Upper.learner (matrix P U) r D K) x y p T := by
  let state := fun t => Upper.replay t (fun i => (x i, if p i then some (y i) else none))
  have witness (t : ℕ) : ∃ R : Finset H, Heavy P r D K (state t) (x t) →
      Upper.Heavy (matrix P R) r D K (state t) (x t) := by
    by_cases ht : Heavy P r D K (state t) (x t)
    · obtain ⟨R, hw⟩ := ht
      exact ⟨R, fun _ => hw⟩
    · exact ⟨∅, fun yes => (ht yes).elim⟩
  choose R hw using witness
  let U := insert h ((range T).biUnion R)
  refine ⟨U, mem_insert_self _ _, ?_⟩
  intro t ht
  have sub : R t ⊆ U := by
    intro q hq
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨t, mem_range.mpr ht, hq⟩)
  exact (hp t ht).trans (guess_eq (P := P) (R := U) (s := state t) (z := x t)
    ⟨fun yes => heavy_mono sub (hw t yes), fun yes => ⟨U, yes⟩⟩)

private theorem assignment (sparse : Sparse P T r D) (S : Finset X) (size : S.card ≤ T)
    (R : Finset H) : ∃ col, Upper.Assignment (matrix P R) S r D col := by
  obtain ⟨col, cols, rows⟩ := sparse S size
  refine ⟨fun x => (col x).filter (· ∈ R), ?_, ?_⟩
  · intro x hx
    refine ⟨?_, (card_filter_le _ _).trans (cols x hx).2⟩
    intro h hh
    obtain ⟨hc, hr⟩ := mem_filter.mp hh
    exact mem_filter.mpr ⟨hr, (cols x hx).1 hc⟩
  · intro h
    refine le_trans (card_le_card ?_) (rows h)
    intro x hx
    obtain ⟨hs, hp, hn⟩ := mem_filter.mp hx
    obtain ⟨hr, pos⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨hs, pos, fun hc => hn (mem_filter.mpr ⟨hc, hr⟩)⟩

end Arbitrary

/-- The explicit local mistake bounds with no cardinality restriction on any column. -/
def ArbitraryPotential : Prop :=
  ∀ {X H : Type} (P : X → Set H) (T r D K : ℕ),
    1 ≤ r → 1 ≤ D → 1 ≤ K → Arbitrary.Sparse P T r D →
    ∃ A : Strategy X, ∀ (x : ℕ → X) (h : H),
      let y := fun t => Arbitrary.label P h (x t)
      (∃ p, Plays A x y p T) ∧ ∀ p, Plays A x y p T →
        K * ((range T).filter (fun t => p t = true ∧ y t = false)).card ≤ 4*T ∧
        ((range T).filter (fun t => p t = false ∧ y t = true)).card ≤
          (r+1)*K + ⌈4*(r:ℝ)*K*Real.log (1+D:ℝ)⌉₊

theorem arbitrary_potential_bound : ArbitraryPotential := by
  intro X H P T r D K hr hD hK sparse
  refine ⟨Arbitrary.learner P r D K, ?_⟩
  intro x h
  refine ⟨plays_exists _ _ _ _, ?_⟩
  intro p hp
  obtain ⟨R, hh, play⟩ := Arbitrary.finite_play x _ p h hp
  let S := (range T).image x
  have size : S.card ≤ T := card_image_le.trans (card_range T).le
  obtain ⟨col, a⟩ := Arbitrary.assignment sparse S size R
  have lab := Arbitrary.label_matrix P hh
  rw [← lab] at play
  simpa only [lab, Upper.limit] using Upper.trajectory a hr hD hK T x
    (fun t ht => mem_image_of_mem x (mem_range.mpr ht)) h p play

end Tasting

#print axioms Tasting.arbitrary_potential_bound
