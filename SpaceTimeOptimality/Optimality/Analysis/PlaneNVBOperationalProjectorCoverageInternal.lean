module


public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBOperationGeneratedProjectorMesh

/-! Projector stability on the meshes of every initialized phase and retained path. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- One source area-projector bound supplies all actual operational and
unrestricted comparison sites, with one fixed-forest shape enlargement. -/
theorem planeNVBOperationGenerated_all_retained_sites_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] :
    ∃ σ : {s : ℝ // 1≤s},
    ∀ {T : {t : ℝ // 0<t}} (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (j : ℕ) (p : {q : ℕ // 1≤q})
      (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (gStar : ℕ)
      (adm : P.IsAdmissibleInternal Cg Cr)
      (base : ∀ i,Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep
        (P.spatial i) (PlaneNVBMeshV2.fullGeneration a gStar))
      (Carea : {c : ℝ // 0<c}),
      (∀ M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
        IsPlaneNVBOperationGeneratedProjectorMesh P j p Cg Cr gStar adm base M →
        M.FullMassProjectorAreaStabilityAtInternal p Carea) →
      let Cs := planeNVBProjectorShapeScaledCoefficientInternal σ Carea
      let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
      let Mesh := P.ComparisonMeshInternal k Cg Cr
      let Catalog := fun F : Mesh =>
        {c : Finset (ℝ × ℝ) // TimePartition.IsTimeForestCatalog k P.time F.val.time c}
      (∀ Q : Mesh,Q.val.UsesMassProjectorStabilityInternal p Cs) ∧
      ∀ (θ : {q : ℝ // 0<q ∧ q≤1}) (μ lam : {q : ℝ // 0<q ∧ q<1}),lam.val<μ.val →
      ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f)
        (A : Mesh),
        IsPlaneNVBPhysicalAcceptedLevel P j p Cg Cr gStar θ μ lam x hx f hf adm A →
        let hxAt := fun Q : Mesh => PlaneNVBSpaceTimeMeshV2.first_fe_of_reachable_internal k Q.property.1 p hx
        let hI := fun Q : Mesh => planeNVBComparison_timeRefinement_internal P k Cg Cr Q
        let η := fun Q : Mesh => Q.val.physicalMeasuredEstimator P.time j (hI Q) p x (hxAt Q) f hf
        let phase := IsPlaneNVBPhysicalPhaseStep P j p Cg Cr gStar θ μ lam x hx f hf
        ∀ pos : 0<η A,
          let target : {c : NNReal // 0<c} :=
            ⟨⟨μ.val*η A,(mul_pos μ.property.1 pos).le⟩,mul_pos μ.property.1 pos⟩
          (∀ Q : Mesh,Relation.ReflTransGen (phase A) (.inl A) (.inl Q) →
            ∀ i : Fin Q.val.time.slabCount,
              (a.slabFloor 0 ⟨1,le_rfl⟩ Cr ⟨Q.val.time.slabLength i,Q.val.time.slabLength_pos i⟩).FullMassProjectorStabilityAtInternal p Cs) ∧
          ∀ (F : Mesh) (C : Catalog F) (B : {b : ℕ // 0<b}) (s : PlaneNVBCappedSearchCatalogState a C.val),
            Relation.ReflTransGen (phase A) (.inl A) (.inr (.inl ⟨F,C,B,s⟩)) →
            F.val.UsesMassProjectorStabilityInternal p Cs ∧
            (∀ R : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a,
              (∀ z : PlaneNVBNode r,PlaneNVBTree.isInternalAt (R.val.refinement z.root) z.path ↔
                ∃ i,PlaneNVBTree.isInternalAt ((F.val.spatial i).val.refinement z.root) z.path) →
              R.FullMassProjectorStabilityAtInternal p Cs) ∧
            (∀ I : {q : ℝ × ℝ // q∈C.val},
              (a.slabFloor gStar Cg Cr
                ⟨I.val.2-I.val.1,sub_pos.mpr (C.property.node_left_lt_right_internal I.val I.property)⟩).FullMassProjectorStabilityAtInternal p Cs) ∧
            let Live := {b : ℕ // 0<b} × PlaneNVBCappedSearchCatalogState a C.val
            let initial : Live := (⟨P.prismCount,P.prismCount_pos_internal⟩,
              PlaneNVBCappedSearchCatalogState.initial a C.val)
            let coarse := IsPlaneNVBPhysicalCoarseningStep P.time F.val j p x (hxAt F) f hf C gStar Cg Cr target
            ∀ u : Live,
              Relation.ReflTransGen (fun before after : Live => coarse (.inl before) (.inl after)) initial u →
              (∀ (I : {q : ℝ × ℝ // q∈C.val}) (memory : PlaneNVBCappedSearchMemory a),
                (u.2.stages I=.running memory ∨
                  (∃ mark : memory.LiveLeaf,u.2.stages I=.marked memory mark) ∨
                  (∃ mark : memory.LiveLeaf,u.2.stages I=.capped memory mark) ∨
                  u.2.stages I=.retained memory) →
                memory.mesh.FullMassProjectorStabilityAtInternal p Cs) ∧
              (u.2.pending=∅ →
              ∀ path : TimePartition.retainedTilings (tEnd:=T) u.2.retainedIntervalsInternal Cg,
                let node := fun i : Fin path.val.slabCount =>
                  (⟨(path.val.cut i.castSucc,path.val.cut i.succ),
                    u.2.retainedIntervals_subset_catalog_internal (path.property.2 i)⟩ : {q : ℝ × ℝ // q∈C.val})
                let core := fun i => ((u.2.retainedMemoryOption (node i)).get
                  (u.2.retainedMemoryOption_isSome_of_mem_internal (node i) (path.property.2 i))).mesh
                let U := planeNVBRetainedPathRealization u.2 Cg path
                U.UsesMassProjectorStabilityInternal p Cs ∧
                (∀ i,(core i).localMassProjectorStableInternal p Cs.val) ∧
                (∀ i,((core (overlayPrevIndex i)).overlay (core i)).localMassProjectorStableInternal p Cs.val) ∧
                (∀ i,((core i).overlay (core (overlayNextIndex i))).localMassProjectorStableInternal p Cs.val)) := by
  classical
  obtain ⟨σ,transport⟩ := a.exists_fullMassProjectorStabilityTransport_internal
  refine ⟨σ,?_⟩
  intro T P j p Cg Cr gStar adm base Carea bounds Cs k Mesh Catalog
  have used (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (hm : IsPlaneNVBOperationGeneratedProjectorMesh P j p Cg Cr gStar adm base M) :
      M.FullMassProjectorStabilityAtInternal p Cs := (transport M p Carea).1 (bounds M hm)
  have localUsed (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (hm : IsPlaneNVBOperationGeneratedProjectorMesh P j p Cg Cr gStar adm base M) :
      M.localMassProjectorStableInternal p Cs.val := by
    intro v
    rw [←M.fullMassProjector_energy_agree_internal p v]
    exact (used M hm).2 v
  have previous_eq (n : ℕ) : @overlayPrevIndex n =
      @IsPlaneNVBOperationGeneratedProjectorMesh.match_1
        (fun n => Fin n → Fin n) n (fun _ : Unit => Fin.elim0)
        (fun n i => Fin.cases 0 Fin.castSucc i) := by
    cases n <;> rfl
  have next_eq (n : ℕ) : @overlayNextIndex n =
      @IsPlaneNVBOperationGeneratedProjectorMesh.match_1
        (fun n => Fin n → Fin n) n (fun _ : Unit => Fin.elim0)
        (fun n i => Fin.lastCases (Fin.last n) Fin.succ i) := by
    cases n <;> rfl
  have comparison (Q : Mesh) : Q.val.UsesMassProjectorStabilityInternal p Cs := by
    intro i
    exact ⟨used _ (Or.inl ⟨Q,i,Or.inl rfl⟩),used _ (Or.inl ⟨Q,i,Or.inr rfl⟩)⟩
  refine ⟨comparison,?_⟩
  intro θ μ lam hlt x hx f hf A accepted hxAt hI η phase pos target
  refine ⟨?_,?_⟩
  · intro Q reach i
    apply used
    exact Or.inr ⟨θ,μ,lam,hlt,x,hx,f,hf,A,accepted,pos,Or.inl ⟨Q,reach,i,rfl⟩⟩
  · intro F C B s reach
    refine ⟨comparison F,?_,?_,?_⟩
    · intro R full
      apply used
      exact Or.inr ⟨θ,μ,lam,hlt,x,hx,f,hf,A,accepted,pos,
        Or.inr ⟨F,C,B,s,reach,Or.inl full⟩⟩
    · intro I
      apply used
      exact Or.inr ⟨θ,μ,lam,hlt,x,hx,f,hf,A,accepted,pos,
        Or.inr ⟨F,C,B,s,reach,Or.inr (Or.inl ⟨I,rfl⟩)⟩⟩
    · intro Live initial coarse u history
      constructor
      · intro I memory stage
        apply used
        exact Or.inr ⟨θ,μ,lam,hlt,x,hx,f,hf,A,accepted,pos,
          Or.inr ⟨F,C,B,s,reach,Or.inr (Or.inr ⟨u,history,Or.inl ⟨I,memory,stage,rfl⟩⟩)⟩⟩
      · intro completed path node core U
        have member (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
            (i : Fin path.val.slabCount)
            (site : M=U.spatial i ∨ M=planeNVBReducedSpatialInternal U.time U.spatial i ∨
              M=core i ∨ M=(core (overlayPrevIndex i)).overlay (core i) ∨
              M=(core i).overlay (core (overlayNextIndex i))) :
            IsPlaneNVBOperationGeneratedProjectorMesh P j p Cg Cr gStar adm base M := by
          refine Or.inr ⟨θ,μ,lam,hlt,x,hx,f,hf,A,accepted,pos,
            Or.inr ⟨F,C,B,s,reach,Or.inr (Or.inr ⟨u,history,
              Or.inr ⟨completed,path,i,?_⟩⟩)⟩⟩
          simpa only [previous_eq,next_eq] using site
        refine ⟨?_,?_,?_,?_⟩
        · intro i
          exact ⟨used _ (member _ i (Or.inl rfl)),used _ (member _ i (Or.inr (Or.inl rfl)))⟩
        · intro i
          exact localUsed _ (member _ i (Or.inr (Or.inr (Or.inl rfl))))
        · intro i
          exact localUsed _ (member _ i (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
        · intro i
          exact localUsed _ (member _ i (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))

end SpaceTimeOptimality.Optimality
