import Research.Tasting.GlueHall
import Research.Tasting.Bounds
import Research.Tasting.GlueUnion
import Research.Tasting.Rate

open Finset
namespace Tasting

/-- Hall's theorem allocates the edges of large blocks. A small block may charge every
edge to its column. Take a maximum only over the finitely many small blocks. -/
private theorem uniform_capacity {g : ℕ → ℝ} {C b : ℝ} {T N₀ : ℕ}
    {L m w : ℕ → ℕ} {P : ∀ n, Fin (L n) → Finset (Fin (L n))}
    (mono : Monotone g) (g₁ : 1 ≤ g T) (growth : g (T^10) ≤ b * g T)
    (hC : 0 < C) (hb : 0 < b)
    (good : ∀ n, GoodBlock (n + N₀) (L n) (m n) (w n) (P n))
    (logw : ∀ n, Real.log (1 + 2 * (w n : ℝ)) ≤ C * g (n + N₀)) :
    ∃ D : ℕ, 1 ≤ D ∧ Real.log (1 + (D : ℝ)) ≤ (9 + C * b) * g T ∧
      ∀ n, Sparse (P n) T 8 D := by
  let small := (range (T^10)).filter fun n => n + N₀ < T^10
  let caps := insert 8 (small.image fun n => 2 * w n)
  have h8 : 8 ∈ caps := mem_insert_self _ _
  let D := caps.max' ⟨8, h8⟩
  have hD : 8 ≤ D := le_max' _ _ h8
  refine ⟨D, by omega, ?_, ?_⟩
  · rw [add_mul, mul_assoc C]
    have g₀ : 0 ≤ g T := by linarith
    have hd : D ∈ caps := max'_mem _ _
    rcases mem_insert.mp hd with eq | hm
    · rw [eq]
      norm_num
      have hlog := Real.log_le_sub_one_of_pos (show (0:ℝ) < 9 by norm_num)
      linarith [show 0 ≤ C * (b * g T) by positivity]
    · obtain ⟨n, hn, eq⟩ := mem_image.mp hm
      rw [← eq, Nat.cast_mul, Nat.cast_ofNat]
      have hg := (mono (mem_filter.mp hn).2.le).trans growth
      exact (logw n).trans ((mul_le_mul_of_nonneg_left hg hC.le).trans
        (le_add_of_nonneg_left (by positivity)))
  · intro n S hs
    by_cases big : T^10 ≤ n + N₀
    · obtain ⟨c, hc, hr⟩ := sparse_of_goodBlock (good n) T big S hs
      exact ⟨c, fun i hi => ⟨(hc i hi).1, (hc i hi).2.trans hD⟩, hr⟩
    · have hsml : n ∈ small := mem_filter.mpr ⟨mem_range.mpr (by omega), by omega⟩
      have hw : 2 * w n ∈ caps :=
        mem_insert_of_mem (mem_image_of_mem (fun i => 2 * w i) hsml)
      refine ⟨P n, fun i _ => ⟨Subset.rfl, ((good n).1 i).trans (le_max' _ _ hw)⟩, ?_⟩
      intro h
      simp

/-- One fixed countable class works at every sufficiently large horizon.
The block for horizon T supplies the lower bound, and every block contributes
to the common upper bound. -/
theorem realize_of_blocks (g : ℕ → ℝ) (mono : Monotone g)
    (ge_one : ∃ N, ∀ t ≥ N, 1 ≤ g t)
    (growth : ∃ b : ℝ, 0 < b ∧ ∃ N, ∀ t ≥ N, g (t^10) ≤ b * g t)
    (blocks : HasBlocks g) : Realizes g := by
  obtain ⟨C, hC, N₀, families⟩ := blocks
  obtain ⟨N₁, h₁⟩ := ge_one
  obtain ⟨b, hb, N₂, h₂⟩ := growth
  choose L m w P data using fun n => families (n + N₀) (Nat.le_add_left _ _)
  have hp : ∀ n, 0 < L n := fun n => (data n).2.1
  obtain ⟨e⟩ := DisjointBlocks.numbering hp
  let F := DisjointBlocks.assemble e P
  let K := 9 + C * b
  have hk : 0 < K := by unfold K; positivity
  refine ⟨F, C⁻¹, 106 * Real.sqrt K, max N₀ (max N₁ N₂), by positivity,
    by positivity, ?_⟩
  intro T hT
  obtain ⟨ht₀, ht⟩ := max_le_iff.mp hT
  obtain ⟨ht₁, ht₂⟩ := max_le_iff.mp ht
  constructor
  · obtain ⟨D, hd, hlog, hs⟩ := uniform_capacity mono (h₁ _ ht₁) (h₂ _ ht₂) hC hb
      (fun n => (data n).1) (fun n => (data n).2.2.2.2)
    obtain ⟨A, hA⟩ := rate F T 8 D (by decide) hd (DisjointBlocks.sparse e P hs)
    refine ⟨A, fun x h => ⟨(hA x h).1, fun p hp' => ((hA x h).2 p hp').trans ?_⟩⟩
    have scale : (T:ℝ) * Real.log (1 + (D:ℝ)) ≤ K * (T * g T) := by
      rw [mul_left_comm K]
      exact mul_le_mul_of_nonneg_left hlog (Nat.cast_nonneg _)
    rw [mul_assoc (106:ℝ), ← Real.sqrt_mul hk.le,
      show 12 * ((8:ℕ):ℝ) + 10 = 106 by norm_num]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt scale)
      (show (0:ℝ) ≤ 106 by norm_num)
  · intro A
    let n := T - N₀
    have eq : n + N₀ = T := Nat.sub_add_cancel ht₀
    have hn := data n
    rw [eq] at hn
    obtain ⟨good, _, size, mass, _⟩ := hn
    obtain ⟨x, h, p, plays, count⟩ :=
      DisjointBlocks.lower e P hp n T (m n) (w n) good size A
    refine ⟨x, h, p, plays, ?_⟩
    exact ((inv_mul_le_iff₀ hC).mpr mass).trans (Nat.cast_le.mpr count)

theorem of_blocks : BlocksAtRates → Spectrum := by
  intro blocks g mono ge_one sublog growth
  exact realize_of_blocks g mono ge_one growth (blocks g ge_one sublog)

end Tasting
