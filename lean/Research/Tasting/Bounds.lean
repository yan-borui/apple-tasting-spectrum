import Research.Tasting.Blocks

namespace Tasting

/-- The conclusion of Spectrum for one prescribed function.
The proof of the frozen theorem uses this definition by definitional equality. -/
def Realizes (g : ℕ → ℝ) : Prop :=
    ∃ (P : ℕ → Finset ℕ) (a b : ℝ) (N : ℕ), 0 < a ∧ 0 < b ∧ ∀ T ≥ N,
      (∃ A : Strategy ℕ, ∀ (x : ℕ → ℕ) (h : ℕ), let y := fun t => label P h (x t)
        (∃ p, Plays A x y p T) ∧ ∀ p, Plays A x y p T →
          (mistakes y p T : ℝ) ≤ b * Real.sqrt (T * g T)) ∧
      (∀ A : Strategy ℕ, ∃ x : ℕ → ℕ, ∃ h p, Plays A x (fun t => label P h (x t)) p T ∧
        a * Real.sqrt (T * g T) ≤ (mistakes (fun t => label P h (x t)) p T : ℝ))

/-- The finite block estimates needed at this one rate. -/
def HasBlocks (g : ℕ → ℝ) : Prop :=
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ (L m w : ℕ) (P : Fin L → Finset (Fin L)), GoodBlock N L m w P ∧
        0 < L ∧ m ≤ (N / L) * w ∧
        Real.sqrt (N * g N) ≤ C * m ∧ Real.log (1 + 2 * (w:ℝ)) ≤ C * g N

end Tasting
