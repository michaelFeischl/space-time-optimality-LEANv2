module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphMollificationInternal

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Reflect the zero extension of an interval `L²` function through the left
endpoint, through the right endpoint, and retain the original copy. This is
the integrability part of the endpoint-extension step for graph density. -/
theorem heatIntervalL2_endpointReflections_memLp_internal
    {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (u : Lp E 2 (volume.restrict (Set.Ioo 0 T))) :
    let f : ℝ → E := (Set.Ioo (0 : ℝ) T).indicator u
    MemLp (fun t => f t + f (-t) + f (2 * T - t)) 2 volume := by
  dsimp
  let f : ℝ → E := (Set.Ioo (0 : ℝ) T).indicator u
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp u)
  have hleft : MemLp (fun t : ℝ => f (-t)) 2 volume := by
    simpa only [Function.comp_def] using
      hf.comp_measurePreserving
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hright : MemLp (fun t : ℝ => f (2 * T - t)) 2 volume := by
    simpa only [Function.comp_def] using
      hf.comp_measurePreserving
        ((volume : Measure ℝ).measurePreserving_sub_left (2 * T))
  exact (hf.add hleft).add hright

/-- Reflection reverses the sign of a time derivative. The signed copies of
an interval `L²` function remain whole-line `L²`; this is the integrability
component needed for the reflected weak derivative. -/
theorem heatIntervalL2_signedEndpointReflections_memLp_internal
    {E : Type*} [NormedAddCommGroup E]
    (T : ℝ) (u : Lp E 2 (volume.restrict (Set.Ioo 0 T))) :
    let f : ℝ → E := (Set.Ioo (0 : ℝ) T).indicator u
    MemLp (fun t => f t - f (-t) - f (2 * T - t)) 2 volume := by
  dsimp
  let f : ℝ → E := (Set.Ioo (0 : ℝ) T).indicator u
  have hf : MemLp f 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Ioo.nullMeasurableSet).2 (Lp.memLp u)
  have hleft : MemLp (fun t : ℝ => f (-t)) 2 volume := by
    simpa only [Function.comp_def] using
      hf.comp_measurePreserving
        (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hright : MemLp (fun t : ℝ => f (2 * T - t)) 2 volume := by
    simpa only [Function.comp_def] using
      hf.comp_measurePreserving
        ((volume : Measure ℝ).measurePreserving_sub_left (2 * T))
  exact (hf.sub hleft).sub hright

/-- The actual `L²(0,T;V)` value component of every graph pair admits the
two endpoint reflections as a whole-line Bochner `L²(V)` function. -/
theorem heatWeakTimeGraphValue_endpointReflections_memLp_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    let f : ℝ → SpatialH10 n Ω :=
      (Set.Ioo (0 : ℝ) tEnd.val).indicator
        (show Lp (SpatialH10 n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.1)
    MemLp (fun t => f t + f (-t) + f (2 * tEnd.val - t)) 2 volume := by
  exact heatIntervalL2_endpointReflections_memLp_internal tEnd.val
    (show Lp (SpatialH10 n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.1)

/-- The actual `L²(0,T;V*)` weak-derivative component also has whole-line
endpoint reflections. Its reflected derivative requires signed copies, which
are handled separately from this integrability statement. -/
theorem heatWeakTimeGraphDerivative_endpointReflections_memLp_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    let f : ℝ → SpatialH10Dual n Ω :=
      (Set.Ioo (0 : ℝ) tEnd.val).indicator
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.2)
    MemLp (fun t => f t + f (-t) + f (2 * tEnd.val - t)) 2 volume := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  exact heatIntervalL2_endpointReflections_memLp_internal tEnd.val
    (show Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.2)

/-- The signed endpoint reflection of the actual dual-valued graph derivative
has the required whole-line `L²(V*)` integrability. -/
theorem heatWeakTimeGraphDerivative_signedEndpointReflections_memLp_internal
    (n : {d : ℕ // 0 < d})
    (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (tEnd : {T : ℝ // 0 < T})
    (p : HeatWeakTimeDerivativePairsInternal n Ω tEnd) :
    let f : ℝ → SpatialH10Dual n Ω :=
      (Set.Ioo (0 : ℝ) tEnd.val).indicator
        (show Lp (SpatialH10Dual n Ω) 2
          (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.2)
    MemLp (fun t => f t - f (-t) - f (2 * tEnd.val - t)) 2 volume := by
  letI : NormedAddCommGroup (SpatialH10Dual n Ω) := by
    unfold SpatialH10Dual
    infer_instance
  exact heatIntervalL2_signedEndpointReflections_memLp_internal tEnd.val
    (show Lp (SpatialH10Dual n Ω) 2
      (volume.restrict (Set.Ioo 0 tEnd.val)) from p.val.2)

end SpaceTimeOptimality.Optimality
