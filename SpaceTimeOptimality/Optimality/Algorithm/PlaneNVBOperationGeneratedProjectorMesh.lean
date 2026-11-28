module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalAcceptedLevel
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectorWeightComparisonInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalApproximationInputsInternal

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- Q₀-derived spatial projector sites. The operational branch uses actual
accepted levels, physical phase histories and their fixed target μ·η(A).
Original data and all source parameters/choices are inside membership; the
comparison branch is independent of budget and acceptance. -/
@[expose] def IsPlaneNVBOperationGeneratedProjectorMesh
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (j : ℕ) (p : {q : ℕ // 1≤q})
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
    (adm : P.IsAdmissibleInternal Cg Cr)
    (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
      (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) : Prop :=
  let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
  let Mesh := P.ComparisonMeshInternal k Cg Cr
  let Catalog := fun F : Mesh =>
    {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
  (∃ Q : Mesh,∃ i : Fin Q.val.time.slabCount,
    M=Q.val.spatial i ∨ M=planeNVBReducedSpatialInternal Q.val.time Q.val.spatial i) ∨
  ∃ (θ : {q : ℝ // 0<q ∧ q≤1}) (μ lam : {q : ℝ // 0<q ∧ q<1})
    (_ : lam.val<μ.val)
    (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f)
    (A : Mesh),
    IsPlaneNVBPhysicalAcceptedLevel P j p Cg Cr gStar θ μ lam x hx f hf adm A ∧
    let hxAt := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
    let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
    let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxAt Q) f hf
    let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf
    ∃ pos : 0<η A,
      let target : {c : NNReal // 0<c} :=
        ⟨⟨μ.val*η A,(mul_pos μ.property.1 pos).le⟩,mul_pos μ.property.1 pos⟩
      (∃ Q : Mesh,Relation.ReflTransGen (phase A) (.inl A) (.inl Q) ∧
        ∃ i : Fin Q.val.time.slabCount,
          M=a.slabFloor 0 ⟨1,le_rfl⟩ Cr ⟨Q.val.time.slabLength i,Q.val.time.slabLength_pos i⟩) ∨
      ∃ (F : Mesh) (C : Catalog F) (B : {b : ℕ // 0<b}) (s : PlaneNVBCappedSearchCatalogState a C.val),
        Relation.ReflTransGen (phase A) (.inl A) (.inr (.inl ⟨F,C,B,s⟩)) ∧
        ((∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (M.val.refinement z.root) z.path ↔
          ∃ i,PlaneNVBTree.isInternalAt ((F.val.spatial i).val.refinement z.root) z.path) ∨
        (∃ I : {q : ℝ × ℝ // q∈C.val},M=a.slabFloor gStar Cg Cr
          ⟨I.val.2-I.val.1,sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩) ∨
        let Live := {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
        let initial : Live := (⟨P.prismCount,P.prismCount_pos_internal⟩,
          PlaneNVBCappedSearchCatalogState.initial a C.val)
        let coarse := IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x (hxAt F) f hf C gStar Cg Cr target
        ∃ u : Live,
          Relation.ReflTransGen (fun before after : Live => coarse (.inl before) (.inl after)) initial u ∧
          ((∃ (I : {q : ℝ × ℝ // q∈C.val}) (memory : PlaneNVBCappedSearchMemory a),
            (u.2.stages I=.running memory ∨
              (∃ mark : memory.LiveLeaf,u.2.stages I=.marked memory mark) ∨
              (∃ mark : memory.LiveLeaf,u.2.stages I=.capped memory mark) ∨
              u.2.stages I=.retained memory) ∧ M=memory.mesh) ∨
          u.2.pending=∅ ∧
          ∃ path : TimePartition.retainedTilings (tEnd:=T) u.2.retainedIntervalsInternal Cg,
            let node := fun i : Fin path.val.slabCount =>
              (⟨(path.val.cut i.castSucc,path.val.cut i.succ),
                u.2.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩ : {q : ℝ × ℝ // q∈C.val})
            let core := fun i => ((u.2.retainedMemoryOption (node i)).get
              (u.2.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))).mesh
            let U := planeNVBRetainedPathRealization u.2 Cg path
            let previous : Fin path.val.slabCount → Fin path.val.slabCount :=
              match path.val.slabCount with
              | 0 => Fin.elim0
              | _+1 => Fin.cases 0 Fin.castSucc
            let next : Fin path.val.slabCount → Fin path.val.slabCount :=
              match path.val.slabCount with
              | 0 => Fin.elim0
              | n+1 => Fin.lastCases (Fin.last n) Fin.succ
            ∃ i : Fin path.val.slabCount,
              M=U.spatial i ∨ M=planeNVBReducedSpatialInternal U.time U.spatial i ∨
              M=core i ∨ M=(core (previous i)).overlay (core i) ∨
              M=(core i).overlay (core (next i))))

end SpaceTimeOptimality.Optimality
