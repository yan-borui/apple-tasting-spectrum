import Research.Tasting.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Finset
open scoped Classical
noncomputable section

namespace Tasting.Upper

variable {X H : Type} [DecidableEq H] [DecidableEq X]

/-- Repetitions of a revealed column need no further updates. The list records
    predictions of zero made on columns whose labels were still unknown. -/
structure Memory (X : Type) where
  known : X → Option Bool
  skips : List X

def start : Memory X := ⟨fun _ => none, []⟩
def pass (s : Memory X) (z : X) : Memory X := ⟨s.known, z :: s.skips⟩
def reveal (s : Memory X) (z : X) (b : Bool) : Memory X :=
  ⟨fun w => if w = z then some b else s.known w, s.skips⟩

def update (s : Memory X) (z : X) (o : Option Bool) : Memory X :=
  match s.known z with
  | some _ => s
  | none => match o with
    | none => pass s z
    | some b => reveal s z b

def replay : (t : ℕ) → (Fin t → X × Option Bool) → Memory X
  | 0, _ => start
  | t+1, v => update (replay t (fun i => v i.castSucc))
      (v (Fin.last t)).1 (v (Fin.last t)).2

def visits : List X → X → ℕ
  | [], _ => 0
  | z :: l, w => visits l w + if z = w then 1 else 0

def hits (Q : X → Finset H) : List X → H → ℕ
  | [], _ => 0
  | z :: l, h => hits Q l h + if h ∈ Q z then 1 else 0

def Alive (P : X → Finset H) (s : Memory X) (h : H) : Prop :=
  ∀ w b, s.known w = some b → label P h w = b

def rate (r K : ℕ) : ℝ := 1 / (4 * (r : ℝ) * K)

def limit (r D K : ℕ) : ℕ :=
  (r+1)*K + ⌈4*(r:ℝ)*K*Real.log (1+D:ℝ)⌉₊

def weight (P : X → Finset H) (r K : ℕ) (s : Memory X) (h : H) : ℝ :=
  max 0 (Real.exp (rate r K * ((hits P s.skips h : ℝ) - ↑((r+1)*K))) - 1)

/-- A witness is any group of at most D surviving rows with sufficient weight.
    Equivalently one may test the D largest weights. -/
def Heavy (P : X → Finset H) (r D K : ℕ) (s : Memory X) (z : X) : Prop :=
  ∃ B : Finset H, (∀ h ∈ B, h ∈ P z ∧ Alive P s h) ∧ B.card ≤ D ∧
    (D : ℝ) ≤ ∑ h ∈ B, weight P r K s h

def guess (P : X → Finset H) (r D K : ℕ) (s : Memory X) (z : X) : Bool :=
  match s.known z with
  | some b => b
  | none => if K ≤ visits s.skips z ∨ Heavy P r D K s z then true else false

def learner (P : X → Finset H) (r D K : ℕ) : Strategy X :=
  fun t v z => guess P r D K (replay t v) z

variable {P : X → Finset H} {S : Finset X} {s : Memory X} {z : X}
    {h : H} {r D K : ℕ}

theorem alive_reveal (hz : s.known z = none) (b : Bool) :
    Alive P (reveal s z b) h ↔ Alive P s h ∧ label P h z = b := by
  constructor
  · intro a
    refine ⟨?_, a z b (by simp [reveal])⟩
    intro w c hc
    have ne : w ≠ z := by
      rintro rfl
      simp [hz] at hc
    exact a w c (by simp [reveal, ne, hc])
  · rintro ⟨a, e⟩ w c hc
    by_cases hw : w = z
    · subst w
      simpa [reveal, ← e] using hc
    · exact a w c (by simpa [reveal, hw] using hc)

structure Valid (P : X → Finset H) (S : Finset X) (r D K : ℕ)
    (truth : H) (s : Memory X) : Prop where
  inside : ∀ w ∈ s.skips, w ∈ S
  bounded : ∀ w, visits s.skips w ≤ K
  live : Alive P s truth
  misses : hits P s.skips truth ≤ limit r D K

theorem valid_start : Valid P S r D K h start := by
  constructor <;> simp [start, visits, hits, Alive]

theorem Valid.revealed (v : Valid P S r D K h s) (hz : s.known z = none) :
    Valid P S r D K h (reveal s z (label P h z)) :=
  ⟨v.inside, v.bounded, (alive_reveal hz _).mpr ⟨v.live, rfl⟩, v.misses⟩

omit [DecidableEq X] in
theorem limit_heavy (hr : 1 ≤ r) (hD : 1 ≤ D) (hK : 1 ≤ K)
    (live : Alive P s h) (hm : h ∈ P z) (n : limit r D K ≤ hits P s.skips h) :
    Heavy P r D K s z := by
  refine ⟨{h}, by simpa using And.intro hm live, by simpa, ?_⟩
  rw [sum_singleton, weight]
  apply le_max_of_le_right
  rw [le_sub_iff_add_le, add_comm]
  apply (Real.exp_log (show 0 < (1 + D : ℝ) by positivity)).symm.le.trans
  apply Real.exp_le_exp.mpr
  have hp : 0 < 4 * (r : ℝ) * K := by positivity
  rw [rate, one_div, inv_mul_eq_div, le_div_iff₀ hp]
  have hn : ((limit r D K : ℕ) : ℝ) ≤ (hits P s.skips h : ℝ) := by exact_mod_cast n
  rw [limit, Nat.cast_add] at hn
  linarith only [hn, Nat.le_ceil (4 * (r : ℝ) * K * Real.log (1 + D : ℝ))]

theorem Valid.passed (v : Valid P S r D K h s) (hr : 1 ≤ r) (hD : 1 ≤ D)
    (hK : 1 ≤ K) (hz : z ∈ S) (low : visits s.skips z < K)
    (light : ¬Heavy P r D K s z) :
    Valid P S r D K h (pass s z) := by
  constructor
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact hz
    · exact v.inside w hw
  · intro w
    by_cases hw : z = w
    · subst w
      simpa [pass, visits] using low
    · simpa [pass, visits, hw] using v.bounded w
  · exact v.live
  · by_cases hm : h ∈ P z
    · have lt : hits P s.skips h < limit r D K :=
        lt_of_not_ge fun n => light (limit_heavy hr hD hK v.live hm n)
      simpa [pass, hits, hm] using lt
    · simpa [pass, hits, hm] using v.misses

end Tasting.Upper
