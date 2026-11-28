module

public import SpaceTimeOptimality.HilbertSequence.Frozen.QuasiOrthogonality

public section

open SpaceTimeOptimality.HilbertSequence

universe u
namespace SpaceTimeOptimality.Optimality.Provider

/-- A finite window starting at an arbitrary phase, with constants fixed first. -/
theorem hilbertQuasiOrthogonalityFiniteWindow :
    ∀ (Ccea Csep : ℝ) (hCcea : 0 < Ccea) (hCsep : 0 < Csep),
    let δ : ℝ := 1 - Real.logb 2
      (max (3 / 2 : ℝ) ((1 / 2 : ℝ) + 1 / (16 * Csep))⁻¹)
    0 < δ ∧ ∃ C : ℝ, 0 < C ∧
      ∀ (U : Type u)
        [NormedAddCommGroup U] [InnerProductSpace ℝ U] [CompleteSpace U]
        (x : ℕ → U) (ℓ N : ℕ),
        let y : ℕ → U := fun i => x (ℓ + (i - 1))
        let hn : 1 ≤ N + 2 := by omega
        (∀ i j k l : ℕ, 1 ≤ i → i ≤ j → j ≤ k → k ≤ l → l ≤ N + 2 →
          ‖y k - y j‖ ≤ Ccea * ‖y l - y i‖) →
        (∀ (J : Finset ℕ) (hJ : J.Nonempty) (hJn : J ⊆ Finset.Icc 1 (N + 2))
          (w : ℕ → ℝ),
          (∀ j ∈ J, 0 ≤ w j ∧ w j ≤ 1) →
          (∑ j ∈ J, w j) = 1 →
          (∑ j ∈ J, w j * ‖y j - ∑ k ∈ J, w k • y k‖ ^ 2) =
            SpaceTimeOptimality.PetrovGalerkin.maximalVariance U y (N + 2) hn J hJ hJn →
          ∀ v ∈ convexHull ℝ
            (y '' {i : ℕ | 1 ≤ i ∧ i ≤ N + 2 ∧ ∀ j ∈ J, i ≤ j}),
            SpaceTimeOptimality.PetrovGalerkin.maximalVariance U y (N + 2) hn J hJ hJn ≤
              Csep * ‖(∑ j ∈ J, w j • y j) - v‖ ^ 2) →
        (∑ i ∈ Finset.Ico 1 (N + 2), ‖y (i + 1) - y i‖ ^ 2) ≤
          C * Real.rpow (N + 2 : ℝ) (1 - δ) * ‖y (N + 2) - y 1‖ ^ 2 := by
  intro Ccea Csep hCcea hCsep
  obtain ⟨hδ, C, hC, hbound⟩ :=
    SpaceTimeOptimality.HilbertSequence.quasi_orthogonality Ccea Csep hCcea hCsep
  refine ⟨hδ, C, hC, ?_⟩
  intro U _ _ _ x ℓ N
  dsimp
  intro hCea hSep
  simpa using hbound U (fun i => x (ℓ + (i - 1))) (N + 2) (by omega) hCea hSep

end SpaceTimeOptimality.Optimality.Provider
