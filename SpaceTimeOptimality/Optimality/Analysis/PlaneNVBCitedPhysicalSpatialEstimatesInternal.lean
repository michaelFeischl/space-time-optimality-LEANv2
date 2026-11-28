module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialEligibilityInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBPhysicalEstimatorIdentificationInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedPhysicalCoordinatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphCoordinates
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectorPairBoundsInternal

/-! The cited spatial stability and reduction inequalities for the selected physical Radau fields. -/

public section
open Set MeasureTheory TopologicalSpace
open scoped InnerProductSpace
namespace SpaceTimeOptimality.Optimality
variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {q : ℕ // 0<q})

theorem planeNVB_spatial_physical_iff_internal
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (Q : P.ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr)
    (x : SpatialH10 n₂ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
    (S : Finset (Σ i : Fin P.time.slabCount, Fin (P.spatial i).val.leafNodes.length))
    (Λ1 Λ2 : ℝ) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let hxQ := P.first_fe_of_reachable_internal k Q.property.1 p hx
    let coords := fun (u : HeatAmbientXFTCIntersection n₂ Ω T) =>
      (WithLp.toLp 2 (WithLp.toLp 2 (u.val.2.val.2,u.val.1),x.value.val) : HeatAmbientGraphCoordinatesInternal n₂ Ω T)
    let selected := fun (V : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (hxV : x∈planeNVBConformingFESpace p (V.spatial ⟨0,V.time.slabCount_pos⟩)) =>
      let poly := (planeNVB_projectedTime_existsUnique_internal V.time V.spatial j p x hxV f).choose
      let trial : V.trialStageInternal p k := ⟨poly,V.selectedPolynomial_mem_trialStage_internal p j x hxV f⟩
      (V.trialStageAmbientInternal p k trial).2
    let d := ‖coords (selected Q.val hxQ)-coords (selected P hx)‖
    let fineI := Q.val.physicalLocalIndicatorSq P.time j
      (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
    let coarseI := P.physicalLocalIndicatorSq P.time j Relation.ReflTransGen.refl p x hx f hf
    let parent := fun (b : Σ i : Fin P.time.slabCount, Fin (P.spatial i).val.leafNodes.length)
        (q : Σ i : Fin Q.val.time.slabCount, Fin (Q.val.spatial i).val.leafNodes.length) =>
      Q.val.time.slab q.1⊆P.time.slab b.1 ∧
      (a.nodeTriangle ((Q.val.spatial q.1).val.leafNodes.get q.2)).triangle.closedInterior ⊆
        (a.nodeTriangle ((P.spatial b.1).val.leafNodes.get b.2)).triangle.closedInterior
    let fine := Real.sqrt (∑ q ∈ (@Finset.filter _ (fun q => ∃ b∈S,parent b q) (fun _ => Classical.propDecidable _) Finset.univ), (fineI (.inr q)).val)
    let coarse := Real.sqrt (∑ b∈S,(coarseI (.inr b)).val)
    (fine-coarse≤Λ1*d ∧
      ((∀ b∈S,∀ q,parent b q →
        let z := (P.spatial b.1).val.leafNodes.get b.2
        let D := planeNVBReducedSpatialInternal P.time P.spatial b.1
        let old := D.val.leafNodes.get (planeNVBReducedCellIndexInternal P.time P.spatial b.1 b.2)
        PlaneNVBTree.isInternalAt ((Q.val.spatial q.1).val.refinement z.root) z.path ∧
          PlaneNVBTree.isInternalAt
            ((planeNVBReducedSpatialInternal Q.val.time Q.val.spatial q.1).val.refinement old.root) old.path) →
      fine-Real.sqrt (Real.sqrt (1/2 : ℝ))*coarse≤Λ2*d)) ↔
    (let hxQ := P.first_fe_of_reachable_internal ⟨j+2,Nat.le_add_left 2 j⟩ Q.property.1 p hx
     let d := ‖planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hxQ f-
       planeNVBSelectedGraphPointInternal P.time P.spatial j p x hx f‖
     Real.sqrt (P.spatialPatchMassInternal Q.val Q.property.1 j p x hxQ f S)-
       Real.sqrt (∑ b∈S,(planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2).val) ≤Λ1*d ∧
     ((∀ b∈S,∀ q : Q.val.PrismTagInternal,P.IsPrismParentInternal Q.val b q →
       let z := (P.spatial b.1).val.leafNodes.get b.2
       let D := planeNVBReducedSpatialInternal P.time P.spatial b.1
       let old := D.val.leafNodes.get (planeNVBReducedCellIndexInternal P.time P.spatial b.1 b.2)
       PlaneNVBTree.isInternalAt ((Q.val.spatial q.1).val.refinement z.root) z.path ∧
         PlaneNVBTree.isInternalAt
           ((planeNVBReducedSpatialInternal Q.val.time Q.val.spatial q.1).val.refinement old.root) old.path) →
     Real.sqrt (P.spatialPatchMassInternal Q.val Q.property.1 j p x hxQ f S)-
       Real.sqrt (Real.sqrt (1/2 : ℝ))*
       Real.sqrt (∑ b∈S,(planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2).val) ≤Λ2*d)) := by
  classical
  intro k hxQ coords selected d fineI coarseI parent fine coarse
  have solved (V : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (hxV : x∈planeNVBConformingFESpace p (V.spatial ⟨0,V.time.slabCount_pos⟩)) :
      coords (selected V hxV)=planeNVBSelectedGraphPointInternal V.time V.spatial j p x hxV f := by
    have hs : selected V hxV=planeNVBSelectedAmbientXInternal V.time V.spatial j p x hxV f :=
      planeNVB_selected_trial_eq_cited_ambient_internal V p j x hxV f
    have ht := planeNVBSelectedAmbient_initialTrace_internal V.time V.spatial j p x hxV f
    dsimp only [coords]
    rw [hs,←ht]
    rfl
  have dEq : d=‖planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hxQ f-
      planeNVBSelectedGraphPointInternal P.time P.spatial j p x hx f‖ := by
    dsimp only [d]
    rw [solved,solved]
  have parentEq (b : P.PrismTagInternal) (q : Q.val.PrismTagInternal) :
      parent b q ↔ P.IsPrismParentInternal Q.val b q := Iff.rfl
  have filterEq : (@Finset.filter _ (fun q => ∃ b∈S,parent b q)
      (fun _ => Classical.propDecidable _) Finset.univ)=
      Finset.univ.filter (fun q => P.prismParentInternal Q.val Q.property.1 q∈S) := by
    apply Finset.ext
    intro q
    simp only [Finset.mem_filter,Finset.mem_univ,true_and]
    constructor
    · rintro ⟨b,hb,rel⟩
      exact (P.prismParent_iff_internal Q.val Q.property.1 b q).mpr rel ▸ hb
    · intro mem
      exact ⟨P.prismParentInternal Q.val Q.property.1 q,mem,
        (P.prismParent_iff_internal Q.val Q.property.1 _ q).mp rfl⟩
  have fineEq : fine=Real.sqrt (P.spatialPatchMassInternal Q.val Q.property.1 j p x hxQ f S) := by
    calc
      fine = Real.sqrt (∑ q ∈ Finset.univ.filter
          (fun q => P.prismParentInternal Q.val Q.property.1 q∈S),(fineI (.inr q)).val) :=
        congrArg (fun A : Finset Q.val.PrismTagInternal =>
          Real.sqrt (∑ q∈A,(fineI (.inr q)).val)) filterEq
      _ = _ := congrArg (fun e : Q.val.BulkTagInternal → NNReal =>
          Real.sqrt (∑ q ∈ Finset.univ.filter
            (fun q => P.prismParentInternal Q.val Q.property.1 q∈S),(e (.inr q)).val))
        (Q.val.physicalLocalIndicatorSq_eq_measuredLocalSq_internal P.time j
          (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf)
  have coarseEq : coarse=Real.sqrt (∑ b∈S,
      (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2).val) := by
    dsimp only [coarse,coarseI]
    exact congrArg (fun e : P.BulkTagInternal → NNReal => Real.sqrt (∑ b∈S,(e (.inr b)).val))
      (P.physicalLocalIndicatorSq_eq_measuredLocalSq_internal P.time j Relation.ReflTransGen.refl p x hx f hf)
  rw [fineEq,coarseEq,dEq]
  rfl

/-- Exact physical presentation of the used one-sided A1x and A2x citation.
The two constants precede all eligibility coefficients, meshes and data. -/
theorem planeNVB_cited_spatial_physical_iff_eligible_internal
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cr : {c : ℝ // 0<c}) :

    (∃ Λ1 Λ2 : ℝ, 0<Λ1 ∧ 0<Λ2 ∧
      ∀ (Cstb : {c : ℝ // 0<c}),
      let stable := fun (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) =>
        ∀ (h : SpatialL2 n₂ Ω) (w : planeNVBConformingFESubmoduleInternal p M),
          (∀ z : planeNVBConformingFESubmoduleInternal p M,
            ⟪z.val.value.val,w.val.value.val⟫_ℝ=⟪z.val.value.val,h⟫_ℝ) →
          M.fullInvDiameterMassNormInternal w.val.value.val≤Cstb.val*M.fullInvDiameterMassNormInternal h ∧
            ∀ u : SpatialH10 n₂ Ω,u.value.val=h → ‖w‖≤Cstb.val*‖u‖
      ∀ {T : {t : ℝ // 0<t}} (Cg : {c : ℝ // 1≤c})
        (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (_hP : P.IsAdmissibleInternal Cg Cr)
        (Q : P.ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr),
        (∀ i, stable (P.spatial i) ∧ stable (planeNVBReducedSpatialInternal P.time P.spatial i)) →
        (∀ i, stable (Q.val.spatial i) ∧ stable (planeNVBReducedSpatialInternal Q.val.time Q.val.spatial i)) →
      ∀ (x : SpatialH10 n₂ Ω)
        (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        (S : Finset (Σ i : Fin P.time.slabCount, Fin (P.spatial i).val.leafNodes.length)),
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let hxQ := P.first_fe_of_reachable_internal k Q.property.1 p hx
    let coords := fun (u : HeatAmbientXFTCIntersection n₂ Ω T) =>
      (WithLp.toLp 2 (WithLp.toLp 2 (u.val.2.val.2,u.val.1),x.value.val) : HeatAmbientGraphCoordinatesInternal n₂ Ω T)
    let selected := fun (V : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (hxV : x∈planeNVBConformingFESpace p (V.spatial ⟨0,V.time.slabCount_pos⟩)) =>
      let poly := (planeNVB_projectedTime_existsUnique_internal V.time V.spatial j p x hxV f).choose
      let trial : V.trialStageInternal p k := ⟨poly,V.selectedPolynomial_mem_trialStage_internal p j x hxV f⟩
      (V.trialStageAmbientInternal p k trial).2
    let d := ‖coords (selected Q.val hxQ)-coords (selected P hx)‖
    let fineI := Q.val.physicalLocalIndicatorSq P.time j
      (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
    let coarseI := P.physicalLocalIndicatorSq P.time j Relation.ReflTransGen.refl p x hx f hf
    let parent := fun (b : Σ i : Fin P.time.slabCount, Fin (P.spatial i).val.leafNodes.length)
        (q : Σ i : Fin Q.val.time.slabCount, Fin (Q.val.spatial i).val.leafNodes.length) =>
      Q.val.time.slab q.1⊆P.time.slab b.1 ∧
      (a.nodeTriangle ((Q.val.spatial q.1).val.leafNodes.get q.2)).triangle.closedInterior ⊆
        (a.nodeTriangle ((P.spatial b.1).val.leafNodes.get b.2)).triangle.closedInterior
    let fine := Real.sqrt (∑ q ∈ (@Finset.filter _ (fun q => ∃ b∈S,parent b q) (fun _ => Classical.propDecidable _) Finset.univ), (fineI (.inr q)).val)
    let coarse := Real.sqrt (∑ b∈S,(coarseI (.inr b)).val)
    (fine-coarse≤Λ1*d ∧
      ((∀ b∈S,∀ q,parent b q →
        let z := (P.spatial b.1).val.leafNodes.get b.2
        let D := planeNVBReducedSpatialInternal P.time P.spatial b.1
        let old := D.val.leafNodes.get (planeNVBReducedCellIndexInternal P.time P.spatial b.1 b.2)
        PlaneNVBTree.isInternalAt ((Q.val.spatial q.1).val.refinement z.root) z.path ∧
          PlaneNVBTree.isInternalAt
            ((planeNVBReducedSpatialInternal Q.val.time Q.val.spatial q.1).val.refinement old.root) old.path) →
      fine-Real.sqrt (Real.sqrt (1/2 : ℝ))*coarse≤Λ2*d))) ↔ PlaneNVBCitedSpatialEligibleRegularEstimatesInternal Ω r a j p Cr := by
  constructor
  · rintro ⟨Λ1,Λ2,h1,h2,h⟩
    refine ⟨Λ1,Λ2,h1,h2,?_⟩
    intro Cstb T Cg P hP Q hpP hpQ x hx f hf
    have hs := h Cstb Cg P hP Q
      (fun i => ⟨(planeNVB_diameter_projector_pair_bounds_iff_internal (P.spatial i) p Cstb).mpr (hpP i).1,
        (planeNVB_diameter_projector_pair_bounds_iff_internal
          (planeNVBReducedSpatialInternal P.time P.spatial i) p Cstb).mpr (hpP i).2⟩)
      (fun i => ⟨(planeNVB_diameter_projector_pair_bounds_iff_internal (Q.val.spatial i) p Cstb).mpr (hpQ i).1,
        (planeNVB_diameter_projector_pair_bounds_iff_internal
          (planeNVBReducedSpatialInternal Q.val.time Q.val.spatial i) p Cstb).mpr (hpQ i).2⟩)
      x hx f hf
    intro reach hxQ d S
    exact (planeNVB_spatial_physical_iff_internal P j p Cg Cr Q x hx f hf S Λ1 Λ2).mp (hs S)
  · rintro ⟨Λ1,Λ2,h1,h2,h⟩
    refine ⟨Λ1,Λ2,h1,h2,?_⟩
    intro Cstb stable T Cg P hP Q hpP hpQ x hx f hf S
    have hs := h Cstb Cg P hP Q
      (fun i => ⟨(planeNVB_diameter_projector_pair_bounds_iff_internal (P.spatial i) p Cstb).mp (hpP i).1,
        (planeNVB_diameter_projector_pair_bounds_iff_internal
          (planeNVBReducedSpatialInternal P.time P.spatial i) p Cstb).mp (hpP i).2⟩)
      (fun i => ⟨(planeNVB_diameter_projector_pair_bounds_iff_internal (Q.val.spatial i) p Cstb).mp (hpQ i).1,
        (planeNVB_diameter_projector_pair_bounds_iff_internal
          (planeNVBReducedSpatialInternal Q.val.time Q.val.spatial i) p Cstb).mp (hpQ i).2⟩)
      x hx f hf S
    exact (planeNVB_spatial_physical_iff_internal P j p Cg Cr Q x hx f hf S Λ1 Λ2).mpr hs

/-- The source physical statement supplies the existing regular-load lane;
finite pair-specific eligibility is discharged internally. -/
theorem planeNVB_cited_spatial_regular_of_physical_internal
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cr : {c : ℝ // 0<c})
    (source : 
    (∃ Λ1 Λ2 : ℝ, 0<Λ1 ∧ 0<Λ2 ∧
      ∀ (Cstb : {c : ℝ // 0<c}),
      let stable := fun (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) =>
        ∀ (h : SpatialL2 n₂ Ω) (w : planeNVBConformingFESubmoduleInternal p M),
          (∀ z : planeNVBConformingFESubmoduleInternal p M,
            ⟪z.val.value.val,w.val.value.val⟫_ℝ=⟪z.val.value.val,h⟫_ℝ) →
          M.fullInvDiameterMassNormInternal w.val.value.val≤Cstb.val*M.fullInvDiameterMassNormInternal h ∧
            ∀ u : SpatialH10 n₂ Ω,u.value.val=h → ‖w‖≤Cstb.val*‖u‖
      ∀ {T : {t : ℝ // 0<t}} (Cg : {c : ℝ // 1≤c})
        (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (_hP : P.IsAdmissibleInternal Cg Cr)
        (Q : P.ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr),
        (∀ i, stable (P.spatial i) ∧ stable (planeNVBReducedSpatialInternal P.time P.spatial i)) →
        (∀ i, stable (Q.val.spatial i) ∧ stable (planeNVBReducedSpatialInternal Q.val.time Q.val.spatial i)) →
      ∀ (x : SpatialH10 n₂ Ω)
        (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 n₂ Ω T P.time f)
        (S : Finset (Σ i : Fin P.time.slabCount, Fin (P.spatial i).val.leafNodes.length)),
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let hxQ := P.first_fe_of_reachable_internal k Q.property.1 p hx
    let coords := fun (u : HeatAmbientXFTCIntersection n₂ Ω T) =>
      (WithLp.toLp 2 (WithLp.toLp 2 (u.val.2.val.2,u.val.1),x.value.val) : HeatAmbientGraphCoordinatesInternal n₂ Ω T)
    let selected := fun (V : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
        (hxV : x∈planeNVBConformingFESpace p (V.spatial ⟨0,V.time.slabCount_pos⟩)) =>
      let poly := (planeNVB_projectedTime_existsUnique_internal V.time V.spatial j p x hxV f).choose
      let trial : V.trialStageInternal p k := ⟨poly,V.selectedPolynomial_mem_trialStage_internal p j x hxV f⟩
      (V.trialStageAmbientInternal p k trial).2
    let d := ‖coords (selected Q.val hxQ)-coords (selected P hx)‖
    let fineI := Q.val.physicalLocalIndicatorSq P.time j
      (planeNVBComparison_timeRefinement_internal P k Cg Cr Q) p x hxQ f hf
    let coarseI := P.physicalLocalIndicatorSq P.time j Relation.ReflTransGen.refl p x hx f hf
    let parent := fun (b : Σ i : Fin P.time.slabCount, Fin (P.spatial i).val.leafNodes.length)
        (q : Σ i : Fin Q.val.time.slabCount, Fin (Q.val.spatial i).val.leafNodes.length) =>
      Q.val.time.slab q.1⊆P.time.slab b.1 ∧
      (a.nodeTriangle ((Q.val.spatial q.1).val.leafNodes.get q.2)).triangle.closedInterior ⊆
        (a.nodeTriangle ((P.spatial b.1).val.leafNodes.get b.2)).triangle.closedInterior
    let fine := Real.sqrt (∑ q ∈ (@Finset.filter _ (fun q => ∃ b∈S,parent b q) (fun _ => Classical.propDecidable _) Finset.univ), (fineI (.inr q)).val)
    let coarse := Real.sqrt (∑ b∈S,(coarseI (.inr b)).val)
    (fine-coarse≤Λ1*d ∧
      ((∀ b∈S,∀ q,parent b q →
        let z := (P.spatial b.1).val.leafNodes.get b.2
        let D := planeNVBReducedSpatialInternal P.time P.spatial b.1
        let old := D.val.leafNodes.get (planeNVBReducedCellIndexInternal P.time P.spatial b.1 b.2)
        PlaneNVBTree.isInternalAt ((Q.val.spatial q.1).val.refinement z.root) z.path ∧
          PlaneNVBTree.isInternalAt
            ((planeNVBReducedSpatialInternal Q.val.time Q.val.spatial q.1).val.refinement old.root) old.path) →
      fine-Real.sqrt (Real.sqrt (1/2 : ℝ))*coarse≤Λ2*d)))) :
    PlaneNVBCitedSpatialRegularEstimatesInternal Ω r a j p Cr := by
  exact planeNVBCitedSpatialRegular_of_finiteEligibility_internal Ω r a j p Cr
    ((planeNVB_cited_spatial_physical_iff_eligible_internal j p Cr).mp source)

end SpaceTimeOptimality.Optimality
