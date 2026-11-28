module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeL2VNormedGroupInstance

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphInternal
public import Mathlib.MeasureTheory.Function.Holder

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The canonical `L²(V*)` normed group on the time alias. -/
noncomputable instance instNormedAddCommGroupHeatTimeL2VDualInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    NormedAddCommGroup (HeatTimeL2VDual n Ω tEnd) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  change NormedAddCommGroup
    (Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Set.Ioo 0 tEnd.val)))
  infer_instance

/-- The exact full-carrier dual pairing agrees with Mathlib's continuous
Hölder pairing for its canonical `L²(V*)` and `L²(V)` representatives. -/
theorem heatTimeDualPairingInternal_eq_lpPairing
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (du : HeatTimeL2VDual n Ω tEnd)
    (u : HeatTimeL2V n Ω tEnd) :
    heatTimeDualPairingInternal n Ω tEnd du u =
      (ContinuousLinearMap.id ℝ (SpatialH10Dual n Ω)).lpPairing
        (volume.restrict (Set.Ioo 0 tEnd.val)) 2 2 du u := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  rw [heatTimeDualPairingInternal_eq_integral]
  convert (ContinuousLinearMap.lpPairing_eq_integral
    (B := ContinuousLinearMap.id ℝ (SpatialH10Dual n Ω))
    (μ := volume.restrict (Set.Ioo 0 tEnd.val))
    (p := 2) (q := 2) (f := du) (g := u)).symm using 1
  congr 1
  funext t
  rw [heatTimeDualPairingIntegrandInternal_apply]
  rfl

/-- For a fixed spatial-time test, the exact dual pairing is continuous in
the full `L²(0,T;V*)` class. -/
theorem continuous_heatTimeDualPairingInternal_left
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (u : HeatTimeL2V n Ω tEnd) :
    Continuous (fun du : HeatTimeL2VDual n Ω tEnd =>
      heatTimeDualPairingInternal n Ω tEnd du u) := by
  let pair := (ContinuousLinearMap.id ℝ (SpatialH10Dual n Ω)).lpPairing
    (volume.restrict (Set.Ioo 0 tEnd.val)) 2 2
  have h : Continuous (fun du : HeatTimeL2VDual n Ω tEnd => pair du u) :=
    (pair.flip u).continuous
  convert h using 1
  funext du
  exact heatTimeDualPairingInternal_eq_lpPairing n Ω tEnd du u

/-- The exact full-carrier time pivot is continuous between the canonical
`L²(V)` and `L²(V*)` norm topologies. -/
theorem continuous_heatTimePivotLpInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    Continuous (heatTimePivotLpInternal n Ω tEnd) := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  letI : NormedSpace ℝ (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  have h : Continuous (fun u : HeatTimeL2V n Ω tEnd =>
      ((spatialGelfandPivotCLMInternal n Ω).compLpL 2
          (volume.restrict (Set.Ioo 0 tEnd.val))).comp
        ((spatialH10ValueContinuousInternal n Ω).compLpL 2
          (volume.restrict (Set.Ioo 0 tEnd.val))) u) :=
    (((spatialGelfandPivotCLMInternal n Ω).compLpL 2
          (volume.restrict (Set.Ioo 0 tEnd.val))).comp
        ((spatialH10ValueContinuousInternal n Ω).compLpL 2
          (volume.restrict (Set.Ioo 0 tEnd.val)))).continuous
  have heq : (heatTimePivotLpInternal n Ω tEnd) =
      (fun u : HeatTimeL2V n Ω tEnd =>
        ((spatialGelfandPivotCLMInternal n Ω).compLpL 2
          (volume.restrict (Set.Ioo 0 tEnd.val))).comp
        ((spatialH10ValueContinuousInternal n Ω).compLpL 2
          (volume.restrict (Set.Ioo 0 tEnd.val))) u) := by
    funext u
    exact heatTimePivotLpInternal_eq_compLpL n Ω tEnd u
  rw [heq]
  have hcoe : Continuous (fun x : Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)) =>
      (show HeatTimeL2VDual n Ω tEnd from x)) := by
    apply Isometry.continuous
    intro x y
    rfl
  exact hcoe.comp h

/-- The exact distributional weak-time-derivative graph is closed in the
product of its canonical time-`L²` norm topologies. -/
theorem isClosed_heatWeakTimeDerivativeInternal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T}) :
    IsClosed {p : HeatTimeL2V n Ω tEnd × HeatTimeL2VDual n Ω tEnd |
      HasHeatWeakTimeDerivativeInternal n Ω tEnd p.1 p.2} := by
  have hclosed (φ : TestFunction
      (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤)
      (v : SpatialH10 n Ω) :
      IsClosed {p : HeatTimeL2V n Ω tEnd × HeatTimeL2VDual n Ω tEnd |
        heatTimeDualPairingInternal n Ω tEnd p.2
          (heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v) =
          - heatTimeDualPairingInternal n Ω tEnd
            (heatTimePivotLpInternal n Ω tEnd p.1)
            (heatTimeTestVectorInternal n Ω tEnd (deriv φ)
              (φ.contDiff.continuous_deriv (by simp))
              φ.hasCompactSupport.deriv v)} := by
    let test := heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v
    let dtest := heatTimeTestVectorInternal n Ω tEnd (deriv φ)
      (φ.contDiff.continuous_deriv (by simp)) φ.hasCompactSupport.deriv v
    have ha : Continuous (fun p : HeatTimeL2V n Ω tEnd × HeatTimeL2VDual n Ω tEnd =>
        heatTimeDualPairingInternal n Ω tEnd p.2 test) :=
      (continuous_heatTimeDualPairingInternal_left n Ω tEnd test).comp continuous_snd
    have hb : Continuous (fun p : HeatTimeL2V n Ω tEnd × HeatTimeL2VDual n Ω tEnd =>
        - heatTimeDualPairingInternal n Ω tEnd
          (heatTimePivotLpInternal n Ω tEnd p.1) dtest) := by
      have h : Continuous (fun p : HeatTimeL2V n Ω tEnd × HeatTimeL2VDual n Ω tEnd =>
          heatTimeDualPairingInternal n Ω tEnd
            (heatTimePivotLpInternal n Ω tEnd p.1) dtest) :=
        (continuous_heatTimeDualPairingInternal_left n Ω tEnd dtest).comp
          ((continuous_heatTimePivotLpInternal n Ω tEnd).comp continuous_fst)
      exact continuous_neg.comp h
    exact isClosed_eq ha hb
  let s : Set (HeatTimeL2V n Ω tEnd × HeatTimeL2VDual n Ω tEnd) :=
    ⋂ (φ : TestFunction (⟨Set.Ioo 0 tEnd.val, isOpen_Ioo⟩ : Opens ℝ) ℝ ⊤),
      ⋂ (v : SpatialH10 n Ω),
        {p | heatTimeDualPairingInternal n Ω tEnd p.2
          (heatTimeTestVectorInternal n Ω tEnd φ φ.continuous φ.hasCompactSupport v) =
          - heatTimeDualPairingInternal n Ω tEnd
            (heatTimePivotLpInternal n Ω tEnd p.1)
            (heatTimeTestVectorInternal n Ω tEnd (deriv φ)
              (φ.contDiff.continuous_deriv (by simp))
              φ.hasCompactSupport.deriv v)}
  have hs : IsClosed s := isClosed_iInter fun φ => isClosed_iInter fun v => hclosed φ v
  have heq : {p : HeatTimeL2V n Ω tEnd × HeatTimeL2VDual n Ω tEnd |
      HasHeatWeakTimeDerivativeInternal n Ω tEnd p.1 p.2} = s := by
    ext p
    simp only [Set.mem_ofPred_eq, s, Set.mem_iInter]
    rw [hasHeatWeakTimeDerivativeInternal_iff_integrals]
    simp only [← heatTimeDualPairingInternal_eq_integral]
  rw [heq]
  exact hs

end SpaceTimeOptimality.Optimality
