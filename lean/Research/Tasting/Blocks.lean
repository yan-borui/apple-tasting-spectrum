import Research.Tasting.Defs

open Finset
namespace Tasting

def GoodBlock (N L m w : ℕ) (P : Fin L → Finset (Fin L)) : Prop :=
  (∀ i, (P i).card ≤ 2 * w) ∧
  (∀ Q : Finset (Fin L), Q.card ≤ m → ∃ h : Fin L, (∀ i ∈ Q, h ∉ P i) ∧
    w ≤ (univ.filter (fun i => h ∈ P i)).card) ∧
  ∀ (A B : Finset (Fin L)), B.card ^ 10 ≤ N →
    (∑ i ∈ B, (A ∩ P i).card) ≤ 8 * (A.card + B.card)

def FiniteBlocks : Prop :=
  ∀ N L m w : ℕ, 0 < m → 0 < w → 8*m ≤ L → 8*w ≤ L →
    (m:ℝ) * Real.log (3 * L / (m:ℝ)) + 2 ≤ L * Real.exp (-(8 * (m:ℝ) * w / L)) →
    (∀ b : ℕ, b ^ 10 ≤ N → (L:ℝ) * (3 * (b:ℝ) * (4 * (w:ℝ) / L)) ^ 8 ≤ 1/8) →
    ∃ P : Fin L → Finset (Fin L), GoodBlock N L m w P

def BlocksAtRates : Prop :=
  ∀ g : ℕ → ℝ, (∃ N, ∀ t ≥ N, 1 ≤ g t) →
    (∀ ε : ℝ, 0 < ε → ∃ N, ∀ t ≥ N, g t ≤ ε * Real.log t) →
    ∃ C : ℝ, 0 < C ∧ ∃ N₀ : ℕ, ∀ N ≥ N₀,
      ∃ (L m w : ℕ) (P : Fin L → Finset (Fin L)), GoodBlock N L m w P ∧
        0 < L ∧ m ≤ (N / L) * w ∧
        Real.sqrt (N * g N) ≤ C * m ∧ Real.log (1 + 2 * (w:ℝ)) ≤ C * g N

end Tasting
