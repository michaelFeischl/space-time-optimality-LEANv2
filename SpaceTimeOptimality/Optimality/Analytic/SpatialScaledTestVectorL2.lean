module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialTestPairingIntegral

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The literal vector field `ψ • v` as a vector-valued `L²` class on `Ω`. -/
@[expose] noncomputable def spatialScaledTestVectorL2
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (ψ : TestFunction Ω ℝ ⊤)
    (v : EuclideanSpace ℝ (Fin n.val)) : SpatialVectorL2 n Ω := by
  let μ : Measure (EuclideanSpace ℝ (Fin n.val)) := volume.restrict Ω
  have hc : Continuous (fun x => ψ x • v) := ψ.continuous.smul continuous_const
  have hs : HasCompactSupport (fun x => ψ x • v) := ψ.hasCompactSupport.smul_right
  exact (hc.memLp_of_hasCompactSupport hs).toLp _

end SpaceTimeOptimality.Optimality
