module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedPhysicalErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectorPairBoundsInternal

/-! Uniform reliability and quasi-best approximation in the physical graph norm. -/

public section

open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) (j : ℕ)
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0<n})

theorem planeNVB_uniform_reliability_physical_iff_internal :
    let stableAt := fun (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (C : {c : ℝ // 0<c}) =>
      ∀ (h : SpatialL2 n₂ Ω) (w : planeNVBConformingFESubmoduleInternal p M),
        (∀ z : planeNVBConformingFESubmoduleInternal p M,inner ℝ z.val.value.val w.val.value.val=inner ℝ z.val.value.val h) →
        M.fullInvDiameterMassNormInternal w.val.value.val ≤ C.val*M.fullInvDiameterMassNormInternal h ∧
          ∀ u : SpatialH10 n₂ Ω,u.value.val=h → ‖w‖≤C.val*‖u‖
    let uses := fun {T : {t : ℝ // 0<t}} (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (C : {c : ℝ // 0<c}) => ∀ i : Fin Q.time.slabCount,
      stableAt (Q.spatial i) C ∧ stableAt (planeNVBReducedSpatialInternal Q.time Q.spatial i) C
    (∃ R : {c : ℝ // 0<c},∀ (Cs : {c : ℝ // 0<c}) {T : {t : ℝ // 0<t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (Q : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr),
      uses Q.val Cs →
      ∀ (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f),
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
         (e (.inr ⟨i,l⟩)).val)))) ↔ PlaneNVBCitedUniformReliabilityInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) := by
  intro stableAt uses
  have he {T : {t : ℝ // 0<t}} (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (C : {c : ℝ // 0<c}) : uses Q C ↔ Q.UsesMassProjectorStabilityInternal p C := by
    apply forall_congr'
    intro i
    exact and_congr (planeNVB_diameter_projector_pair_bounds_iff_internal _ p C)
      (planeNVB_diameter_projector_pair_bounds_iff_internal _ p C)
  constructor
  · rintro ⟨R,h⟩
    refine ⟨R,?_⟩
    intro Cs T P Cg Cr Q sites x hx f hf
    exact (planeNVB_reliability_physical_iff_internal P p j Cg Cr Q x hx f hf R).1
      (h Cs P Cg Cr Q ((he Q.val Cs).2 sites) x hx f hf)
  · rintro ⟨R,h⟩
    refine ⟨R,?_⟩
    intro Cs T P Cg Cr Q sites x hx f hf
    exact (planeNVB_reliability_physical_iff_internal P p j Cg Cr Q x hx f hf R).2
      (h Cs P Cg Cr Q ((he Q.val Cs).1 sites) x hx f hf)

theorem planeNVB_uniform_quasiBest_physical_iff_internal
    (Cs : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) :
    let stableAt := fun (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (C : {c : ℝ // 0<c}) =>
      ∀ (h : SpatialL2 n₂ Ω) (w : planeNVBConformingFESubmoduleInternal p M),
        (∀ z : planeNVBConformingFESubmoduleInternal p M,inner ℝ z.val.value.val w.val.value.val=inner ℝ z.val.value.val h) →
        M.fullInvDiameterMassNormInternal w.val.value.val ≤ C.val*M.fullInvDiameterMassNormInternal h ∧
          ∀ u : SpatialH10 n₂ Ω,u.value.val=h → ‖w‖≤C.val*‖u‖
    let uses := fun {T : {t : ℝ // 0<t}} (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (C : {c : ℝ // 0<c}) => ∀ i : Fin Q.time.slabCount,
      stableAt (Q.spatial i) C ∧ stableAt (planeNVBReducedSpatialInternal Q.time Q.spatial i) C
    (∃ K : {c : ℝ // 0<c},∀ {T : {t : ℝ // 0<t}}
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Q : P.ComparisonMeshInternal (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cg Cr),uses Q.val Cs →
      ∀ (x : SpatialH10 n₂ Ω) (hx : x∈planeNVBConformingFESpace p (Q.val.spatial ⟨0,Q.val.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))),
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
        ‖coords u x.value.val - coords (Q.val.trialStageAmbientInternal p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) v).2 x.value.val‖)) ↔ PlaneNVBCitedUniformQuasiBestInternal (a:=a) p (⟨j+2,Nat.le_add_left 2 j⟩ : {q : ℕ // 2≤q}) Cs Cg Cr := by
  intro stableAt uses
  have he {T : {t : ℝ // 0<t}} (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (C : {c : ℝ // 0<c}) : uses Q C ↔ Q.UsesMassProjectorStabilityInternal p C := by
    apply forall_congr'
    intro i
    exact and_congr (planeNVB_diameter_projector_pair_bounds_iff_internal _ p C)
      (planeNVB_diameter_projector_pair_bounds_iff_internal _ p C)
  constructor
  · rintro ⟨K,h⟩
    refine ⟨K,?_⟩
    intro T P Q sites x hx f
    exact (planeNVB_quasiBest_physical_iff_internal P p j Cg Cr Q x hx f K).1
      (h P Q ((he Q.val Cs).2 sites) x hx f)
  · rintro ⟨K,h⟩
    refine ⟨K,?_⟩
    intro T P Q sites x hx f
    exact (planeNVB_quasiBest_physical_iff_internal P p j Cg Cr Q x hx f K).2
      (h P Q ((he Q.val Cs).1 sites) x hx f)

end SpaceTimeOptimality.Optimality
