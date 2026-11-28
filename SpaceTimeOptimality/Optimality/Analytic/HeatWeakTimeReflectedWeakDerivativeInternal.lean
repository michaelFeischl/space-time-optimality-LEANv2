module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphDensityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeVDualFTCInternal

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- The continuous folding map for reflection of the closed time interval
across its two endpoints, on the larger interval `[-T,2T]`. -/
def heatTimeEndpointFoldInternal (T t : ℝ) : ℝ :=
  T - abs (abs t - T)

private theorem heatTimeEndpointFoldInternal_continuous (T : ℝ) :
    Continuous (heatTimeEndpointFoldInternal T) := by
  unfold heatTimeEndpointFoldInternal
  fun_prop

private theorem heatTimeEndpointFoldInternal_mem_Icc
    (T : ℝ) (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc (-T) (2 * T)) :
    heatTimeEndpointFoldInternal T t ∈ Icc (0 : ℝ) T := by
  have habs : |t| ≤ 2 * T := abs_le.mpr ⟨by linarith [ht.1], ht.2⟩
  have hmid : |t| - T ≤ T := by linarith
  have hmid' : -(T : ℝ) ≤ |t| - T := by linarith [abs_nonneg t]
  have hbound : abs (abs t - T) ≤ T := abs_le.mpr ⟨hmid', hmid⟩
  simp only [heatTimeEndpointFoldInternal, mem_Icc]
  constructor
  · linarith
  · linarith [abs_nonneg (|t| - T)]

private theorem heatTimeEndpointFoldInternal_eq_left
    (T : ℝ) (t : ℝ) (ht : t ∈ Icc (-T) 0) :
    heatTimeEndpointFoldInternal T t = -t := by
  have ht0 : t ≤ 0 := ht.2
  have hneg : -t - T ≤ 0 := by linarith [ht.1]
  rw [heatTimeEndpointFoldInternal, abs_of_nonpos ht0, abs_of_nonpos hneg]
  ring

private theorem heatTimeEndpointFoldInternal_eq_middle
    (T : ℝ) (t : ℝ) (ht : t ∈ Icc 0 T) :
    heatTimeEndpointFoldInternal T t = t := by
  have hneg : t - T ≤ 0 := by linarith [ht.2]
  rw [heatTimeEndpointFoldInternal, abs_of_nonneg ht.1, abs_of_nonpos hneg]
  ring

private theorem heatTimeEndpointFoldInternal_eq_right
    (T : ℝ) (hT : 0 < T) (t : ℝ) (ht : t ∈ Icc T (2 * T)) :
    heatTimeEndpointFoldInternal T t = 2 * T - t := by
  have hnonneg : 0 ≤ t := by linarith [ht.1]
  have hmid : 0 ≤ t - T := by linarith [ht.1]
  rw [heatTimeEndpointFoldInternal, abs_of_nonneg hnonneg, abs_of_nonneg hmid]
  ring

/-- The exact graph pair has a continuous `V*` representative whose two
endpoint reflections fit continuously to the original representative. The
further distributional derivative identity for these reflections is separate. -/
theorem heatWeakTimeGraph_reflectedVDualRepresentative_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    ∃ G : ℝ → SpatialH10Dual n Ω,
      (G =ᵐ[volume.restrict (Ioo 0 tEnd.val)]
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Ioo 0 tEnd.val)) from
            heatTimePivotLpInternal n Ω tEnd p.val.1)) ∧
      ContinuousOn
        (fun t => G (heatTimeEndpointFoldInternal tEnd.val t))
        (Icc (-tEnd.val) (2 * tEnd.val)) ∧
      (∀ t ∈ Icc (-tEnd.val) 0,
        G (heatTimeEndpointFoldInternal tEnd.val t) = G (-t)) ∧
      (∀ t ∈ Icc 0 tEnd.val,
        G (heatTimeEndpointFoldInternal tEnd.val t) = G t) ∧
      (∀ t ∈ Icc tEnd.val (2 * tEnd.val),
        G (heatTimeEndpointFoldInternal tEnd.val t) =
          G (2 * tEnd.val - t)) := by
  obtain ⟨G, hGc, hGae, _⟩ :=
    heatWeakTimeVDualFTCInternal n Ω tEnd p.val.1 p.val.2 p.property
  refine ⟨G, hGae, ?_, ?_, ?_, ?_⟩
  · exact hGc.comp
      (heatTimeEndpointFoldInternal_continuous tEnd.val).continuousOn
      (heatTimeEndpointFoldInternal_mem_Icc tEnd.val tEnd.property)
  · intro t ht
    rw [heatTimeEndpointFoldInternal_eq_left tEnd.val t ht]
  · intro t ht
    rw [heatTimeEndpointFoldInternal_eq_middle tEnd.val t ht]
  · intro t ht
    rw [heatTimeEndpointFoldInternal_eq_right tEnd.val tEnd.property t ht]

end SpaceTimeOptimality.Optimality
