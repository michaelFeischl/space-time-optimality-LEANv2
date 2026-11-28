module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialGradientPairing

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The scalar component of the smooth graph has exactly the source `L²(Ω)` pairing. -/
theorem spatialSmoothGraph_value_inner_eq_integral
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ ψ : TestFunction Ω ℝ ⊤) :
    inner ℝ (spatialSmoothGraph n Ω φ).1 (spatialSmoothGraph n Ω ψ).1 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        inner ℝ (φ x) (ψ x) ∂volume := by
  let φ' : TestFunction Ω ℝ ⊤ := φ
  let ψ' : TestFunction Ω ℝ ⊤ := ψ
  let μ : Measure (EuclideanSpace ℝ (Fin n.val)) := volume.restrict Ω
  have hφ : MemLp (φ' : EuclideanSpace ℝ (Fin n.val) → ℝ) 2 μ :=
    φ'.continuous.memLp_of_hasCompactSupport φ'.hasCompactSupport
  have hψ : MemLp (ψ' : EuclideanSpace ℝ (Fin n.val) → ℝ) 2 μ :=
    ψ'.continuous.memLp_of_hasCompactSupport ψ'.hasCompactSupport
  have hgraphφ : (spatialSmoothGraph n Ω φ).1 = hφ.toLp _ := by
    unfold spatialSmoothGraph
    rfl
  have hgraphψ : (spatialSmoothGraph n Ω ψ).1 = hψ.toLp _ := by
    unfold spatialSmoothGraph
    rfl
  rw [hgraphφ, hgraphψ]
  change (∫ x, inner ℝ ((hφ.toLp _) x) ((hψ.toLp _) x) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx hy
  simp only [hx, hy, φ', ψ']

/-- The gradient component of the smooth graph has exactly its vector `L²(Ω)` pairing. -/
theorem spatialSmoothGraph_gradient_inner_eq_integral
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (φ ψ : TestFunction Ω ℝ ⊤) :
    inner ℝ (spatialSmoothGraph n Ω φ).2 (spatialSmoothGraph n Ω ψ).2 =
      ∫ x in (Ω : Set (EuclideanSpace ℝ (Fin n.val))),
        inner ℝ
          (gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x)
          (gradient (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) ∂volume := by
  let μ : Measure (EuclideanSpace ℝ (Fin n.val)) := volume.restrict Ω
  have hφ_continuous :
      Continuous (fun x => gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n.val))).symm.continuous.comp
      (φ.contDiff.continuous_fderiv (by simp))
  have hψ_continuous :
      Continuous (fun x => gradient (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) := by
    unfold gradient
    exact (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n.val))).symm.continuous.comp
      (ψ.contDiff.continuous_fderiv (by simp))
  have hφ_compact :
      HasCompactSupport (fun x => gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) := by
    unfold gradient
    exact (φ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
  have hψ_compact :
      HasCompactSupport (fun x => gradient (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) := by
    unfold gradient
    exact (ψ.hasCompactSupport.fderiv ℝ).comp_left (by simp)
  have hφ : MemLp (fun x => gradient (φ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) 2 μ :=
    hφ_continuous.memLp_of_hasCompactSupport hφ_compact
  have hψ : MemLp (fun x => gradient (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x) 2 μ :=
    hψ_continuous.memLp_of_hasCompactSupport hψ_compact
  have hgraphφ : (spatialSmoothGraph n Ω φ).2 = hφ.toLp _ := by
    unfold spatialSmoothGraph
    rfl
  have hgraphψ : (spatialSmoothGraph n Ω ψ).2 = hψ.toLp _ := by
    unfold spatialSmoothGraph
    rfl
  rw [hgraphφ, hgraphψ]
  change (∫ x, inner ℝ ((hφ.toLp _) x) ((hψ.toLp _) x) ∂μ) = _
  apply integral_congr_ae
  filter_upwards [hφ.coeFn_toLp, hψ.coeFn_toLp] with x hx hy
  simp only [hx, hy]

end SpaceTimeOptimality.Optimality
