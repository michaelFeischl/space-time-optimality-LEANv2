module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2V
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2VDual
public import Mathlib.MeasureTheory.Function.Holder

/-! The source time-integrated evaluation pairing between actual L²(V*) and L²(V). -/

@[expose] public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The integrated dual pairing built from Mathlib's continuous Hölder pairing. -/
noncomputable def heatTimeDualPairingInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (du : HeatTimeL2VDual n Ω tEnd) (u : HeatTimeL2V n Ω tEnd) : ℝ := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  exact (ContinuousLinearMap.id ℝ (SpatialH10Dual n Ω)).lpPairing
    (volume.restrict (Set.Ioo 0 tEnd.val)) 2 2 du u

end SpaceTimeOptimality.Optimality
