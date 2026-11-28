module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphCoordinatesInternal
public import Mathlib.Topology.Order.ProjIcc

/-! The actual initial H trace of a heat field with a continuous V-valued
representative is the value of that representative at the initial time. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem heatAmbient_trace_of_continuous_value_internal
    (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (T : {t : ℝ // 0 < t}) (X : HeatAmbientXFTCIntersection n Ω T)
    (w : C(Icc (0 : ℝ) T.val, SpatialH10 n Ω))
    (hv : (show Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) from X.val.1)
      =ᵐ[volume.restrict (Ioo 0 T.val)] fun t => w (projIcc 0 T.val T.property.le t)) :
    heatWeakTimeGraphTraceZeroLinearInternal n Ω T
      (heatAmbientAsWeakGraphInternal n Ω T X) =
      (w ⟨0, le_rfl, T.property.le⟩).value.val := by
  let z := heatAmbientAsWeakGraphInternal n Ω T X
  let A := spatialH10ValueContinuousInternal n Ω
  let H : C(Icc (0 : ℝ) T.val, SpatialL2 n Ω) :=
    ⟨fun t => A (w t), A.continuous.comp w.continuous⟩
  have he : H = (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T z).choose := by
    apply (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T z).choose_spec.2
    filter_upwards [hv, heatWeakTimeGraphValueHInternal_ae n Ω T z] with t ht hz
    intro htime
    have hcc : t ∈ Icc 0 T.val := ⟨htime.1.le, htime.2.le⟩
    have hv' : (show Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)) from X.val.1) t =
        w ⟨t, hcc⟩ := by
      simpa only [projIcc_of_mem _ hcc] using ht
    exact (congrArg A hv'.symm).trans hz.symm
  change (heatWeakTimeGraph_HTrace_existsUnique_internal n Ω T z).choose
    ⟨0, le_rfl, T.property.le⟩ = _
  rw [← he]
  exact spatialH10ValueContinuousInternal_apply n Ω (w ⟨0, le_rfl, T.property.le⟩)

end SpaceTimeOptimality.Optimality
