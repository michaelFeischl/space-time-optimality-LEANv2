module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakTimeGraphHTraceExistsUnique
public import SpaceTimeOptimality.Optimality.Analytic.HeatActualSolutionResidualInternal

/-! The initial trace and the physical dual-space heat equation characterize the exact source solution. -/

public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (T : {t : ℝ // 0<t})

/-- The full energy coordinates evaluated from the two physical fields and the
initial value of the unique continuous H representative. -/
theorem heat_source_coordinates_eq_internal (u : HeatAmbientXFTCIntersection n Ω T) :
    let g : HeatWeakTimeGraphInternal n Ω T :=
      ⟨u.val.1,⟨u.val.2.val.2,heatFTC_pivot_weak_internal n Ω T u.val.1 u.val.2 u.property⟩⟩
    let tr := (heatWeakTimeGraph_HTrace_existsUnique n Ω T g).choose ⟨0,le_rfl,T.property.le⟩
    (WithLp.toLp 2 (WithLp.toLp 2 (u.val.2.val.2,u.val.1),tr) : HeatAmbientGraphCoordinatesInternal n Ω T)
      = heatAmbientGraphPointInternal n Ω T u := by
  rfl

/-- The weak heat equation on the full time interval. Its unique solution has
the prescribed H trace and satisfies the variational equation in L²(V*). -/
theorem heat_source_equation_existsUnique_internal
    (x : SpatialH10 n Ω) (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    ∃! u : HeatAmbientXFTCIntersection n Ω T,
      let g : HeatWeakTimeGraphInternal n Ω T :=
        ⟨u.val.1,⟨u.val.2.val.2,heatFTC_pivot_weak_internal n Ω T u.val.1 u.val.2 u.property⟩⟩
      let A : SpatialH10 n Ω →L[ℝ] SpatialH10Dual n Ω := innerSL ℝ
      (heatWeakTimeGraph_HTrace_existsUnique n Ω T g).choose ⟨0,le_rfl,T.property.le⟩=x.value.val ∧
        (show Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)) from u.val.2.val.2)+A.compLp u.val.1 =
          (spatialGelfandPivotCLMInternal n Ω).compLp f := by
  let u := heatActualSolutionInternal n Ω T x f
  have hu := heatActualSolution_spec_internal n Ω T x f
  refine ⟨u,⟨hu.1,heatActualSolution_Lp_equation_internal n Ω T x f⟩,?_⟩
  intro v hv
  obtain ⟨ht,eqn⟩ := hv
  apply (heatAmbientGraph_energyData_existsUnique_internal n Ω T x
    ((spatialGelfandPivotCLMInternal n Ω).compLp f)).unique _ hu
  refine ⟨ht,?_⟩
  intro z
  exact (heatAmbientGraph_functional_pair_internal n Ω T v z).trans
    (congrArg (fun d => heatTimeDualPairingInternal n Ω T d z) eqn)

/-- Both presentations select the same physical heat solution for every input. -/
theorem heat_source_solution_eq_internal
    (x : SpatialH10 n Ω) (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    (heat_source_equation_existsUnique_internal n Ω T x f).choose=heatActualSolutionInternal n Ω T x f := by
  symm
  exact (heat_source_equation_existsUnique_internal n Ω T x f).choose_spec.2 _
    ⟨(heatActualSolution_spec_internal n Ω T x f).1,heatActualSolution_Lp_equation_internal n Ω T x f⟩

end SpaceTimeOptimality.Optimality
