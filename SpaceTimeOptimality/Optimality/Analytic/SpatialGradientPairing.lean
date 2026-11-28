module

public import SpaceTimeOptimality.Optimality.Analytic.SpatialGradientClosability
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2InnerProductSpaceInstance
public import SpaceTimeOptimality.Optimality.Analytic.SpatialVectorL2InnerProductSpaceInstance
public import Mathlib.Analysis.InnerProductSpace.Continuous

public section

open TopologicalSpace MeasureTheory Filter

namespace SpaceTimeOptimality.Optimality

/-- Pairing with a fixed scalar `L²` function respects convergence in spatial `L²`. -/
theorem spatialL2_inner_tendsto
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    {ι : Type*} {l : Filter ι}
    (u : ι → SpatialL2 n Ω)
    (u₀ v : SpatialL2 n Ω)
    (hu : Tendsto u l (nhds u₀)) :
    Tendsto (fun i => inner ℝ (u i) v) l (nhds (inner ℝ u₀ v)) := by
  exact hu.inner tendsto_const_nhds

/-- Pairing with a fixed vector `L²` field respects convergence in spatial `L²`. -/
theorem spatialVectorL2_inner_tendsto
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    {ι : Type*} {l : Filter ι}
    (g : ι → SpatialVectorL2 n Ω)
    (g₀ w : SpatialVectorL2 n Ω)
    (hg : Tendsto g l (nhds g₀)) :
    Tendsto (fun i => inner ℝ (g i) w) l (nhds (inner ℝ g₀ w)) := by
  exact hg.inner tendsto_const_nhds

end SpaceTimeOptimality.Optimality
