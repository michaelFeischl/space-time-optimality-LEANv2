module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalCoarseningStep
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalNestedRefinement
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCatalogInitial
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredComparisonInternal

/-! Actual events of a positive adaptive phase on the physical planar meshes. -/
public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- Start at the previous accepted mesh, grow a source-marked nested refinement until
the fine target is reached, and process the actual finite budget worklists. -/
@[expose] def IsPlaneNVBPhysicalPhaseStep
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    (θ : {q : ℝ // 0<q ∧ q≤1}) (μ : {q : ℝ // 0<q ∧ q<1}) (lam : {q : ℝ // 0<q ∧ q<1})
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    let Mesh := P.ComparisonMeshInternal k Cg Cr
    let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
    let Search := Σ F : Mesh, Σ C : Catalog F, {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
    Mesh → (Mesh ⊕ (Search ⊕ Mesh)) → (Mesh ⊕ (Search ⊕ Mesh)) → Prop :=
  let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
  let Mesh := P.ComparisonMeshInternal k Cg Cr
  let Catalog := fun F : Mesh => {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
  fun accepted before after =>
    let hxQ (Q : Mesh) := PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
    let hI (Q : Mesh) := planeNVBComparison_timeRefinement_internal P k Cg Cr Q
    let η (Q : Mesh) := Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxQ Q) f hf
    let localSq (Q : Mesh) := Q.val.physicalLocalIndicatorSq P.time j (hI Q) p x (hxQ Q) f hf
    ∃ hpos : 0<η accepted,
      let target : {c : NNReal // 0<c} :=
        ⟨⟨μ.val*η accepted,(mul_pos μ.property.1 hpos).le⟩,mul_pos μ.property.1 hpos⟩
      match before,after with
      | .inl Q,.inl U =>
        lam.val*η accepted<η Q ∧ ∃ S,
          θ.val*(∑ t,(localSq Q t : ℝ)) ≤ ∑ t∈S,(localSq Q t : ℝ) ∧
          IsPlaneNVBPhysicalNestedRefinement Q.val U.val k Cg Cr S
      | .inl Q,.inr (.inl ⟨F,C,B,state⟩) =>
        η Q≤lam.val*η accepted ∧ F=Q ∧ B.val=P.prismCount ∧ state=PlaneNVBCappedSearchCatalogState.initial a C.val
      | .inr (.inl ⟨F,C,B,state⟩),.inr (.inl ⟨F',C',B',state'⟩) =>
        ∃ h : (⟨F,C⟩ : Σ Y : Mesh,Catalog Y)=⟨F',C'⟩,
          IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x (hxQ F) f hf C gStar Cg Cr target
            (.inl (B,state)) (.inl (B',cast (congrArg
              (fun pair : Σ Y : Mesh,Catalog Y => PlaneNVBCappedSearchCatalogState a pair.2.val) h.symm) state'))
      | .inr (.inl ⟨F,C,B,state⟩),.inr (.inr U) =>
        IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x (hxQ F) f hf C gStar Cg Cr target
          (.inl (B,state)) (.inr U.val)
      | _,_ => False

end SpaceTimeOptimality.Optimality
