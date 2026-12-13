import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Sqrt

open Finset
noncomputable section
namespace Tasting

variable {X H : Type} [DecidableEq H] [DecidableEq X]
abbrev Strategy (X : Type) := (t : ℕ) → (Fin t → X × Option Bool) → X → Bool

def label (P : X → Finset H) (h : H) (x : X) : Bool := decide (h ∈ P x)

def Plays (A : Strategy X) (x : ℕ → X) (y p : ℕ → Bool) (T : ℕ) : Prop :=
  ∀ t < T, p t = A t (fun i => (x i, if p i then some (y i) else none)) (x t)

def mistakes (y p : ℕ → Bool) (T : ℕ) : ℕ :=
  ((range T).filter (fun t => p t ≠ y t)).card

def Sparse (P : X → Finset H) (T r D : ℕ) : Prop :=
  ∀ S : Finset X, S.card ≤ T → ∃ col : X → Finset H,
    (∀ x ∈ S, col x ⊆ P x ∧ (col x).card ≤ D) ∧
    ∀ h, (S.filter (fun x => h ∈ P x ∧ h ∉ col x)).card ≤ r

def Potential : Prop :=
  ∀ {X H : Type} [DecidableEq H] [DecidableEq X] (P : X → Finset H) (T r D K : ℕ),
    1 ≤ r → 1 ≤ D → 1 ≤ K → Sparse P T r D →
    ∃ A : Strategy X, ∀ (x : ℕ → X) (h : H),
      let y := fun t => label P h (x t)
      (∃ p, Plays A x y p T) ∧ ∀ p, Plays A x y p T →
        K * ((range T).filter (fun t => p t = true ∧ y t = false)).card ≤ 4*T ∧
        ((range T).filter (fun t => p t = false ∧ y t = true)).card ≤
          (r+1)*K + ⌈4*(r:ℝ)*K*Real.log (1+D:ℝ)⌉₊

def BlockLower : Prop :=
  ∀ {X H : Type} [DecidableEq H] [DecidableEq X] (P : X → Finset H)
    (x : ℕ → X) (T m L w : ℕ) (C : Finset X),
    (∃ h, ∀ t < T, h ∉ P (x t)) →
    (∀ z ∈ C, L ≤ ((range T).filter (fun t => x t = z)).card) →
    (∀ Q : Finset X, Q.card ≤ m → ∃ h,
      (∀ z ∈ Q, h ∉ P z) ∧ w ≤ (C.filter (fun z => h ∈ P z)).card) →
    m ≤ L*w →
    ∀ A : Strategy X, ∃ h p, Plays A x (fun t => label P h (x t)) p T ∧
      m ≤ mistakes (fun t => label P h (x t)) p T

def Spectrum : Prop :=
  ∀ g : ℕ → ℝ, Monotone g → (∃ N, ∀ t ≥ N, 1 ≤ g t) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ t ≥ N, g t ≤ ε * Real.log t) →
    (∃ b : ℝ, 0 < b ∧ ∃ N, ∀ t ≥ N, g (t^10) ≤ b * g t) →
    ∃ (P : ℕ → Finset ℕ) (a b : ℝ) (N : ℕ), 0 < a ∧ 0 < b ∧ ∀ T ≥ N,
      (∃ A : Strategy ℕ, ∀ (x : ℕ → ℕ) (h : ℕ), let y := fun t => label P h (x t)
        (∃ p, Plays A x y p T) ∧ ∀ p, Plays A x y p T →
          (mistakes y p T : ℝ) ≤ b * Real.sqrt (T * g T)) ∧
      (∀ A : Strategy ℕ, ∃ x : ℕ → ℕ, ∃ h p, Plays A x (fun t => label P h (x t)) p T ∧
        a * Real.sqrt (T * g T) ≤ (mistakes (fun t => label P h (x t)) p T : ℝ))

end Tasting
