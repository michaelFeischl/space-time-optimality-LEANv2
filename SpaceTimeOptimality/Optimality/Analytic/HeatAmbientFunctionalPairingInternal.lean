module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphBilinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabLiftingFunctionalInternal

/-! The genuine time derivative plus variational Laplacian represents the
ordinary heat form on every global L²(V) test. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
  [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
  (T : {t : ℝ // 0 < t})

/-- This identity uses the actual derivative of the field and the actual
variational operator, with no equation or trace premise. -/
theorem heatAmbientGraph_functional_pair_internal
    (X : HeatAmbientXFTCIntersection n Ω T)
    (v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    let A := heatVariationalLaplacianInternal n Ω
    let G := (show Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) from X.val.2.val.2) +
      A.compLp X.val.1
    heatAmbientGraphBilinearInternal n Ω T (heatAmbientGraphPointInternal n Ω T X) v =
      heatTimeDualPairingInternal n Ω T G v := by
  intro A G
  let μ := volume.restrict (Ioo (0 : ℝ) T.val)
  let u : Lp (SpatialH10 n Ω) 2 μ := X.val.1
  let d : Lp (SpatialH10Dual n Ω) 2 μ := X.val.2.val.2
  let R : SpatialH10Dual n Ω →L[ℝ] SpatialH10 n Ω :=
    (InnerProductSpace.toDual ℝ (SpatialH10 n Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hAu : heatTimeRieszInverseInternal n Ω T (A.compLp u) = u := by
    apply Lp.ext
    filter_upwards [R.coeFn_compLpL (A.compLp u), A.coeFn_compLp u] with t ht ha
    exact ht.trans ((congrArg R ha).trans
      ((InnerProductSpace.toDual ℝ (SpatialH10 n Ω)).symm_apply_apply (u t)))
  rw [← heatTimeRieszInverse_pair_internal]
  change inner ℝ (heatTimeRieszInverseInternal n Ω T d + u) v =
    inner ℝ (heatTimeRieszInverseInternal n Ω T (d + A.compLp u)) v
  rw [map_add, hAu]

end SpaceTimeOptimality.Optimality
