module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeDualPairing

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2V
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2VDual
public import SpaceTimeOptimality.Optimality.Analytic.SpatialGelfandPivotInternal
public import Mathlib.MeasureTheory.Function.Holder

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The `L²(V)` carrier is the canonical Mathlib `Lp` space. -/
theorem heatTimeL2V_eq_lp
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    HeatTimeL2V n Ω tEnd =
      Lp (SpatialH10 n Ω) 2 (volume.restrict (Set.Ioo 0 tEnd.val)) := rfl

/-- The `L²(V*)` carrier uses the canonical operator norm on `V*`. -/
theorem heatTimeL2VDual_eq_lp
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    HeatTimeL2VDual n Ω tEnd =
      (letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
        unfold SpatialH10Dual
        infer_instance
      Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Set.Ioo 0 tEnd.val))) := rfl

/-- The pointwise dual evaluation of the two canonical `Lp` representatives.
Its integral is independent of the representative by the theorem below. -/
noncomputable def heatTimeDualPairingIntegrandInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (du : HeatTimeL2VDual n Ω tEnd) (u : HeatTimeL2V n Ω tEnd)
    (t : ℝ) : ℝ := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  let f : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Set.Ioo 0 tEnd.val)) := du
  let g : Lp (SpatialH10 n Ω) 2 (volume.restrict (Set.Ioo 0 tEnd.val)) := u
  exact (show SpatialH10 n Ω →L[ℝ] ℝ from f t) (g t)

/-- The integrand is actual pointwise evaluation of the canonical dual and
spatial-value `Lp` representatives. -/
theorem heatTimeDualPairingIntegrandInternal_apply
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (du : HeatTimeL2VDual n Ω tEnd)
    (u : HeatTimeL2V n Ω tEnd) (t : ℝ) :
    heatTimeDualPairingIntegrandInternal n Ω tEnd du u t =
      (show SpatialH10 n Ω →L[ℝ] ℝ from
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from du) t)
        ((show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from u) t) := by
  rfl

/-- On the full source carriers, the pairing is exactly the Bochner integral
of the pointwise `V*` evaluation on `V`. -/
theorem heatTimeDualPairingInternal_eq_integral
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (du : HeatTimeL2VDual n Ω tEnd) (u : HeatTimeL2V n Ω tEnd) :
    heatTimeDualPairingInternal n Ω tEnd du u =
      ∫ t : ℝ, heatTimeDualPairingIntegrandInternal n Ω tEnd du u t
        ∂(volume.restrict (Set.Ioo 0 tEnd.val)) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  change (ContinuousLinearMap.id ℝ (SpatialH10Dual n Ω)).lpPairing
    (volume.restrict (Set.Ioo 0 tEnd.val)) 2 2 du u = _
  convert (ContinuousLinearMap.lpPairing_eq_integral
    (B := ContinuousLinearMap.id ℝ (SpatialH10Dual n Ω))
    (μ := volume.restrict (Set.Ioo 0 tEnd.val))
    (p := 2) (q := 2) (f := du) (g := u)) using 1; rfl

end SpaceTimeOptimality.Optimality
