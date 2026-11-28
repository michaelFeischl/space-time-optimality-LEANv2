module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestPairingIntegral

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The literal directional derivative of a smooth compactly supported test as a scalar `L²`
class on `Ω`. -/
@[expose] noncomputable def spatialDirectionalTestL2
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (ψ : TestFunction Ω ℝ ⊤)
    (v : EuclideanSpace ℝ (Fin n.val)) : SpatialL2 n Ω := by
  let μ : Measure (EuclideanSpace ℝ (Fin n.val)) := volume.restrict Ω
  have hc : Continuous
      (fun x => fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x v) :=
    (ψ.contDiff.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hs : HasCompactSupport
      (fun x => fderiv ℝ (ψ : EuclideanSpace ℝ (Fin n.val) → ℝ) x v) := by
    exact (ψ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin n.val) →L[ℝ] ℝ => L v) (by simp)
  exact (hc.memLp_of_hasCompactSupport hs).toLp _

end SpaceTimeOptimality.Optimality
