module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalEstimatorIdentificationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedUniformErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedPhysicalCoordinatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalEquationIdentificationInternal

/-! Source statements of the cited reliability and quasi-best estimates on the full data carrier. -/

public section

open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})
variable (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
  (p : {q : ℕ // 1≤q}) (j : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
variable (Q : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr)
  (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
  (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))

/-- The separate temporal and spatial portions of the same physical solve
give exactly the cited reliability bound. -/
theorem planeNVB_reliability_physical_iff_internal
    (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f) (R : {c : ℝ // 0<c}) :
    let coords := fun (u : HeatAmbientXFTCIntersection n₂ Ω T) (trace : SpatialL2 n₂ Ω) =>
      (WithLp.toLp 2 (WithLp.toLp 2 (u.val.2.val.2,u.val.1),trace) : HeatAmbientGraphCoordinatesInternal n₂ Ω T)
    let u := (heat_source_equation_existsUnique_internal n₂ Ω T x f).choose
    let poly := (planeNVB_projectedTime_existsUnique_internal Q.val.time Q.val.spatial j p x hx f).choose
    let trial : Q.val.trialStageInternal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) := ⟨poly,Q.val.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let selected := (Q.val.trialStageAmbientInternal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) trial).2
    let e := Q.val.physicalLocalIndicatorSq P.time j (planeNVBComparison_timeRefinement_internal P (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr Q) p x hx f hf
    (‖coords u x.value.val - coords selected x.value.val‖ ≤ R.val *
      (Real.sqrt (∑ i : Fin Q.val.time.slabCount,(e (.inl i)).val) +
       Real.sqrt (∑ i : Fin Q.val.time.slabCount,∑ l : Fin (Q.val.spatial i).val.leafNodes.length,
         (e (.inr ⟨i,l⟩)).val))) ↔ PlaneNVBCitedReliabilityAtInternal P p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr R Q x hx f hf := by
  intro coords u poly trial selected e
  have actual : coords u x.value.val=heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f) := by
    have ht := (heatActualSolution_spec_internal n₂ Ω T x f).1
    dsimp only [u,coords]
    rw [heat_source_solution_eq_internal,←ht]
    rfl
  have solved : coords selected x.value.val=planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hx f :=
    planeNVB_selected_physical_coordinates_internal Q.val p j x hx f
  rw [actual,solved]
  unfold PlaneNVBCitedReliabilityAtInternal planeNVBCitedTemporalEstimatorInternal planeNVBCitedSpatialEstimatorInternal
  dsimp only [e]
  rw [Q.val.physicalLocalIndicatorSq_eq_measuredLocalSq_internal]
  rfl

/-- Quasi-best approximation over every full trial with the given incoming
H value, expressed in the physical derivative, value, and trace coordinates. -/
theorem planeNVB_quasiBest_physical_iff_internal (K : {c : ℝ // 0<c}) :
    let coords := fun (u : HeatAmbientXFTCIntersection n₂ Ω T) (trace : SpatialL2 n₂ Ω) =>
      (WithLp.toLp 2 (WithLp.toLp 2 (u.val.2.val.2,u.val.1),trace) : HeatAmbientGraphCoordinatesInternal n₂ Ω T)
    let u := (heat_source_equation_existsUnique_internal n₂ Ω T x f).choose
    let poly := (planeNVB_projectedTime_existsUnique_internal Q.val.time Q.val.spatial j p x hx f).choose
    let trial : Q.val.trialStageInternal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) := ⟨poly,Q.val.selectedPolynomial_mem_trialStage_internal p j x hx f⟩
    let selected := (Q.val.trialStageAmbientInternal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) trial).2
    (∀ v : Q.val.trialStageInternal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}),
      let i : Fin Q.val.time.slabCount := ⟨0,Q.val.time.slabCount_pos⟩
      (PolynomialModule.eval (Q.val.time.cut i.castSucc) (v.val i)).value.val=x.value.val →
      ‖coords u x.value.val - coords selected x.value.val‖ ≤ K.val *
        ‖coords u x.value.val - coords (Q.val.trialStageAmbientInternal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) v).2 x.value.val‖) ↔
      PlaneNVBCitedQuasiBestAtInternal P p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr K Q x hx f := by
  intro coords u poly trial selected
  have actual : coords u x.value.val=heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f) := by
    have ht := (heatActualSolution_spec_internal n₂ Ω T x f).1
    dsimp only [u,coords]
    rw [heat_source_solution_eq_internal,←ht]
    rfl
  have solved : coords selected x.value.val=planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hx f :=
    planeNVB_selected_physical_coordinates_internal Q.val p j x hx f
  rw [actual,solved]
  apply forall_congr'
  intro v
  let i : Fin Q.val.time.slabCount := ⟨0,Q.val.time.slabCount_pos⟩
  let b := (PolynomialModule.eval (Q.val.time.cut i.castSucc) (v.val i)).value.val
  have ht : (heatAmbientGraphPointInternal n₂ Ω T (Q.val.trialStageAmbientInternal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) v).2).snd=b :=
    Q.val.trialStageAmbient_initialTrace_internal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) v
  have coordsV (h : b=x.value.val) :
      coords (Q.val.trialStageAmbientInternal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) v).2 x.value.val=
        heatAmbientGraphPointInternal n₂ Ω T (Q.val.trialStageAmbientInternal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) v).2 := by
    rw [←h,←ht]
    rfl
  constructor
  · intro bound initial
    have eq := ht.symm.trans initial
    simpa only [coordsV eq,Nat.add_sub_cancel] using bound eq
  · intro bound
    dsimp only
    intro initial
    rw [coordsV initial]
    simpa only [Nat.add_sub_cancel] using bound (ht.trans initial)

end SpaceTimeOptimality.Optimality
