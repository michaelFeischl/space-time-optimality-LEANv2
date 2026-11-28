module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointTestSpaceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialNestingInternal
public import SpaceTimeOptimality.Optimality.Temporal.EqualMSectionSlabClassificationCompleteInternal

/-! The actual alternate finite-element test spaces, with their outgoing
reduced-space traces, are nested along the one-dimensional mesh refinement. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
  {P U : OneDimSpaceTimeMesh domain roots T} (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

/-- At an endpoint strictly inside its old slab, both adjacent fine spatial
meshes refine that old spatial mesh, hence so does their common coarsening. -/
theorem OneDimSpaceTimeMesh.radauAdjoint_interior_cut_refines_internal (href : P.Reachable k U)
    (q : Fin U.time.slabCount) (i : Fin P.time.slabCount)
    (hs : U.time.slab q ⊆ P.time.slab i) (hend : U.time.cut q.succ<P.time.cut i.succ) :
    (P.spatial i).Refines (U.reducedSpatial q) := by
  have hcur := (OneDimSpaceTimeMesh.reachable_refines_spatial_and_reduced_internal k href q i hs).1
  by_cases hn : q.val+1<U.time.slabCount
  · rw [U.reducedSpatial_of_successor q hn]
    apply OneDimForestMesh.refines_treeMeet_greatest hcur
    let q' : Fin U.time.slabCount := ⟨q.val+1,hn⟩
    have he : U.time.cut q'.castSucc=U.time.cut q.succ := rfl
    obtain ⟨i',hi',hmesh⟩ := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k P U href).2 q'
    have hi : i'=i := by
      by_contra hne
      let x := min (U.time.cut q'.succ) (P.time.cut i.succ)
      have hprev : U.time.cut q.succ∈P.time.slab i := hs ⟨U.time.cut_strictMono q.castSucc_lt_succ,le_rfl⟩
      have hx : U.time.cut q.succ<x := lt_min (he ▸ U.time.cut_strictMono q'.castSucc_lt_succ) hend
      have hu : x∈U.time.slab q' := ⟨he.symm ▸ hx,min_le_left ..⟩
      have hp : x∈P.time.slab i := ⟨hprev.1.trans hx,min_le_right ..⟩
      exact (P.time.slabs_disjoint i' i hne).le_bot ⟨hi' hu,hp⟩
    exact hi ▸ hmesh
  · rwa [U.reducedSpatial_of_final q hn]

variable [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

/-- The actual 1D alternate subspace in the common global L²(0,T;H¹₀) space. -/
noncomputable def OneDimSpaceTimeMesh.radauAdjointTestSpaceInternal (Q : OneDimSpaceTimeMesh domain roots T) :
    Submodule ℝ (Lp (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val))) :=
  Q.time.radauAdjointTestSpaceInternal (k.val-2) (fun i => oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i))
    (fun i => oneDimConformingFESpaceSubmodule domain roots p (Q.reducedSpatial i))

private theorem space_mono {A B : OneDimForestMesh domain roots} (href : A.Refines B) :
    oneDimConformingFESpaceSubmodule domain roots p A ≤ oneDimConformingFESpaceSubmodule domain roots p B := by
  intro v hv
  change v∈(oneDimConformingFESpaceSubmodule domain roots p B : Set (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain))
  rw [oneDimConformingFESpaceSubmodule_coe]
  apply oneDimConformingFESpace_subset_of_refines p href
  change v∈(oneDimConformingFESpaceSubmodule domain roots p A : Set (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)) at hv
  rwa [oneDimConformingFESpaceSubmodule_coe] at hv

private theorem equal_slabs_witness {A B : TimePartition T} (h : A=B) (q : Fin B.slabCount) :
    ∃ i : Fin A.slabCount, A.slab i=B.slab q := by cases h; exact ⟨q,rfl⟩

private theorem one_step (href : P.IsOneStep k U) :
    P.radauAdjointTestSpaceInternal p k ≤ U.radauAdjointTestSpaceInternal p k := by
  let n := k.val-2
  let K : {c : ℕ // 2≤c} := ⟨n+2,by omega⟩
  have hK : K=k := Subtype.ext (by dsimp [K,n]; have := k.property; omega)
  let S (A : OneDimSpaceTimeMesh domain roots T) i := oneDimConformingFESpaceSubmodule domain roots p (A.spatial i)
  let E (A : OneDimSpaceTimeMesh domain roots T) i := oneDimConformingFESpaceSubmodule domain roots p (A.reducedSpatial i)
  have reach : P.Reachable k U := Relation.ReflTransGen.single href
  intro z hz q
  have retained (i : Fin P.time.slabCount) (hI : U.time.slab q=P.time.slab i) :
      ∃ ψ∈U.time.radauAdjointTestPolynomialSpaceInternal n (S U) (E U) q,
        (z : ℝ → (SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)) =ᵐ[volume.restrict (U.time.slab q)] U.time.radauAdjointLocalInternal q n ψ := by
    obtain ⟨ψ,hψ,he⟩ := hz i
    obtain ⟨hd,hval,hout⟩ := hψ
    have h := OneDimSpaceTimeMesh.reachable_refines_spatial_and_reduced_internal k reach q i hI.le
    have hp := (Ioc_subset_Ioc_iff (U.time.cut_strictMono q.castSucc_lt_succ)).mp hI.le
    have hf := (Ioc_subset_Ioc_iff (P.time.cut_strictMono i.castSucc_lt_succ)).mp hI.ge
    have ha := le_antisymm hp.2 hf.2
    have hb := le_antisymm hf.1 hp.1
    refine ⟨ψ,⟨hd,fun t ht => space_mono p h.1 (hval t (hI.le ht)),?_⟩,?_⟩
    · rw [← hb]; exact space_mono p h.2 hout
    · rw [← P.time.radauAdjointLocal_eq_of_cuts_internal i n U.time q ψ ha hb,hI]
      exact he
  rcases href with spatial | temporal
  · obtain ⟨ht,_⟩ := spatial
    obtain ⟨i,hi⟩ := equal_slabs_witness ht q
    exact retained i hi.symm
  · obtain ⟨_,split,_,hall⟩ := temporal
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
      · rw [← heq t ht]; exact space_mono p hmesh (hspace t)
      · rw [← heq _ hbq]
        rcases (hs hbq).2.eq_or_lt with hlast | hinterior
        · rw [hlast,P.time.radauAdjointLocal_outgoing_internal]
          exact space_mono p (OneDimSpaceTimeMesh.reachable_refines_spatial_and_reduced_internal k reach q split hs).2 hout
        · exact space_mono p (OneDimSpaceTimeMesh.radauAdjoint_interior_cut_refines_internal k reach q split hs hinterior) (hspace _)
      · filter_upwards [he.filter_mono (ae_mono (Measure.restrict_mono_set volume hs)),
            ae_restrict_mem (by simp [TimePartition.slab])] with t ht hs'
        exact ht.trans ((heq t hs').trans (U.time.radauAdjointLocal_fixed_low_internal q n A (fun m hm => hA m (by omega)) t).symm)
    · exact retained i (hkeep hspl).1

/-- Nestedness of the actual conforming global alternate test spaces along
every finite chain of spatial bisections and equal temporal sections. -/
theorem OneDimSpaceTimeMesh.radauAdjointTestSpace_mono_internal (href : P.Reachable k U) :
    P.radauAdjointTestSpaceInternal p k≤U.radauAdjointTestSpaceInternal p k := by
  change Relation.ReflTransGen (OneDimSpaceTimeMesh.IsOneStep k) P U at href
  induction href with
  | refl => exact le_rfl
  | tail h hstep ih => exact ih.trans (one_step p k hstep)

end SpaceTimeOptimality.Optimality
