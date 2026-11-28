module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointTestSpaceInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkedPrismAreaInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCommonCoarseningFEIntersectionInternal

/-! The actual planar alternate Radau test spaces are nested under every
spatial patch and equal temporal subdivision, including reduced end traces. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "SpaceTime" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

variable {P U : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T} (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})

private theorem fe_mono {M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a}
    (h : Relation.ReflTransGen PlaneNVBMeshV2.FixedPatchStep M N) :
    planeNVBConformingFESubmoduleInternal p M ≤ planeNVBConformingFESubmoduleInternal p N := by
  have hs := M.feSpace_subset_of_history_internal N p
    ((PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp h)
  rwa [← planeNVBConformingFESubmodule_coe_internal,
    ← planeNVBConformingFESubmodule_coe_internal] at hs

private theorem parent_refines
    (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P U)
    (q : Fin U.time.slabCount) (i : Fin P.time.slabCount) (hs : U.time.slab q ⊆ P.time.slab i) :
    planeNVBConformingFESubmoduleInternal p (P.spatial i) ≤ planeNVBConformingFESubmoduleInternal p (U.spatial q) ∧
    planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal P.time P.spatial i) ≤
      planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal U.time U.spatial q) := by
  obtain ⟨j,hj,ref⟩ := (PlaneNVBSpaceTimeMeshV2.reachable_parent_internal reach).2 q
  have eq : j=i := by
    by_contra ne
    obtain ⟨t,ht⟩ := U.time.slab_nonempty q
    exact (P.time.slabs_disjoint _ _ ne).le_bot ⟨hj ht,hs ht⟩
  subst j
  exact ⟨fe_mono p ref,fe_mono p (P.reduced_refinement_of_time_parent_internal U reach i q hs)⟩

/-- At an interior cut of an old time slab, its active physical FE space
lies in the fine outgoing reduced space, including both adjacent meshes. -/
theorem PlaneNVBSpaceTimeMeshV2.radauAdjoint_interior_cut_fe_internal
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P U)
    (q : Fin U.time.slabCount) (i : Fin P.time.slabCount)
    (hs : U.time.slab q ⊆ P.time.slab i) (hend : U.time.cut q.succ < P.time.cut i.succ) :
    planeNVBConformingFESubmoduleInternal p (P.spatial i) ≤
      planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal U.time U.spatial q) := by
  have hcur := (parent_refines p k reach q i hs).1
  by_cases hn : q.val+1<U.time.slabCount
  · simp only [planeNVBReducedSpatialInternal,dif_pos hn]
    rw [planeNVBCommonCoarseningFESubmodule_eq_inf_internal]
    apply le_inf hcur
    let q' : Fin U.time.slabCount := ⟨q.val+1,hn⟩
    have he : U.time.cut q'.castSucc=U.time.cut q.succ := rfl
    obtain ⟨i',hi',hmesh⟩ := (reachable_parent_internal reach).2 q'
    have hi : i'=i := by
      by_contra hne
      let x := min (U.time.cut q'.succ) (P.time.cut i.succ)
      have hprev : U.time.cut q.succ∈P.time.slab i := hs ⟨U.time.cut_strictMono q.castSucc_lt_succ,le_rfl⟩
      have hx : U.time.cut q.succ<x := lt_min (he ▸ U.time.cut_strictMono q'.castSucc_lt_succ) hend
      have hu : x∈U.time.slab q' := ⟨he.symm ▸ hx,min_le_left ..⟩
      have hp : x∈P.time.slab i := ⟨hprev.1.trans hx,min_le_right ..⟩
      exact (P.time.slabs_disjoint i' i hne).le_bot ⟨hi' hu,hp⟩
    subst i'
    exact fe_mono p hmesh
  · simpa only [planeNVBReducedSpatialInternal,dif_neg hn] using hcur

/-- The literal planar alternate test subspace in the common L²(0,T;H¹₀) carrier. -/
noncomputable def PlaneNVBSpaceTimeMeshV2.radauAdjointTestSpaceInternal (Q : SpaceTime) :
    Submodule ℝ (Lp V₂ 2 (volume.restrict (Ioo 0 T.val))) :=
  Q.time.radauAdjointTestSpaceInternal (k.val-2)
    (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
    (fun i => planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i))

private theorem one_step (href : PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k P U) :
    P.radauAdjointTestSpaceInternal p k ≤ U.radauAdjointTestSpaceInternal p k := by
  let n := k.val-2
  let K : {c : ℕ // 2≤c} := ⟨n+2,by omega⟩
  have hK : K=k := Subtype.ext (by dsimp [K,n]; have := k.property; omega)
  let S (A : SpaceTime) i := planeNVBConformingFESubmoduleInternal p (A.spatial i)
  let E (A : SpaceTime) i := planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal A.time A.spatial i)
  have reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P U := Relation.ReflTransGen.single href
  intro z hz q
  have retained (i : Fin P.time.slabCount) (hI : U.time.slab q=P.time.slab i) :
      ∃ ψ∈U.time.radauAdjointTestPolynomialSpaceInternal n (S U) (E U) q,
        (z : ℝ → V₂) =ᵐ[volume.restrict (U.time.slab q)] U.time.radauAdjointLocalInternal q n ψ := by
    obtain ⟨ψ,hψ,he⟩ := hz i
    obtain ⟨hd,hval,hout⟩ := hψ
    have h := parent_refines p k reach q i hI.le
    have hp := (Ioc_subset_Ioc_iff (U.time.cut_strictMono q.castSucc_lt_succ)).mp hI.le
    have hf := (Ioc_subset_Ioc_iff (P.time.cut_strictMono i.castSucc_lt_succ)).mp hI.ge
    have ha := le_antisymm hp.2 hf.2
    have hb := le_antisymm hf.1 hp.1
    refine ⟨ψ,⟨hd,fun t ht => h.1 (hval t (hI.le ht)),?_⟩,?_⟩
    · rw [← hb]; exact h.2 hout
    · rw [← P.time.radauAdjointLocal_eq_of_cuts_internal i n U.time q ψ ha hb,hI]
      exact he
  cases href with
  | space I M i N patch => exact retained q rfl
  | time P U step split cuts hall =>
    obtain ⟨i,hs,hchild,hkeep⟩ := hall q
    by_cases hspl : i=split
    · subst i
      obtain ⟨l,hl,hmesh⟩ := hchild rfl
      obtain ⟨ψ,⟨hd,hval,hout⟩,he⟩ := hz split
      let l' : Fin (temporalSubdivisionCount K) := Fin.cast (congrArg temporalSubdivisionCount hK.symm) l
      have castChild {c d : {x : ℕ // 2≤x}} (e : c=d) (s : Fin (temporalSubdivisionCount c)) :
          P.time.equalChildSlab split c s=P.time.equalChildSlab split d (Fin.cast (congrArg temporalSubdivisionCount e) s) := by cases e; rfl
      have hchildSet : U.time.slab q=P.time.equalChildSlab split K l' := hl.trans (castChild hK.symm l)
      obtain ⟨A,hA,hEval⟩ := P.time.radauAdjointLocal_polynomialOnChild_internal split n ψ l'
      have heq (t : ℝ) (ht : t∈U.time.slab q) :
          P.time.radauAdjointLocalInternal split n ψ t=PolynomialModule.eval t A := hEval t (hchildSet.le ht)
      have hspace (t : ℝ) : P.time.radauAdjointLocalInternal split n ψ t∈S P split :=
        P.time.radauAdjointLocal_mem_submodule_internal split n ψ (S P split) hval t
      have hbq : U.time.cut q.succ∈U.time.slab q := ⟨U.time.cut_strictMono q.castSucc_lt_succ,le_rfl⟩
      refine ⟨A,⟨fun m hm => hA m (by omega),fun t ht => ?_,?_⟩,?_⟩
      · rw [← heq t ht]; exact fe_mono p hmesh (hspace t)
      · rw [← heq _ hbq]
        rcases (hs hbq).2.eq_or_lt with hlast | hinterior
        · rw [hlast,P.time.radauAdjointLocal_outgoing_internal]
          exact (parent_refines p k reach q split hs).2 hout
        · exact PlaneNVBSpaceTimeMeshV2.radauAdjoint_interior_cut_fe_internal p k reach q split hs hinterior (hspace _)
      · filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono_set volume hs)),
            ae_restrict_mem (by simp [TimePartition.slab])] with t ht hs'
        exact ht.trans ((heq t hs').trans (U.time.radauAdjointLocal_fixed_low_internal q n A (fun m hm => hA m (by omega)) t).symm)
    · exact retained i (hkeep hspl).1

/-- Nestedness of the actual planar alternate test spaces along all finite
histories of spatial patch refinement and equal temporal subdivision. -/
theorem PlaneNVBSpaceTimeMeshV2.radauAdjointTestSpace_mono_internal
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P U) :
    P.radauAdjointTestSpaceInternal p k ≤ U.radauAdjointTestSpaceInternal p k := by
  induction reach with
  | refl => exact le_rfl
  | tail h hstep ih => exact ih.trans (one_step p k hstep)

end SpaceTimeOptimality.Optimality
