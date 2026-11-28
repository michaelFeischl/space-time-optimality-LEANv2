module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMarkingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBReachabilityCharacterizationInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBStrictDescendantSizeInternal

/-! The genuine physical prism patches in the cited local A1x and A2x
estimates. Every refined prism has one old time slab and triangle owner. -/

@[expose] public section

open Set TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

noncomputable def prismCellInternal (P : Mesh) (q : P.PrismTagInternal) : Set NVBPlane :=
  (a.nodeTriangle ((P.spatial q.1).val.leafNodes.get q.2)).triangle.closedInterior

def IsPrismParentInternal (P Q : Mesh) (b : P.PrismTagInternal) (q : Q.PrismTagInternal) : Prop :=
  Q.time.slab q.1⊆P.time.slab b.1 ∧ Q.prismCellInternal q⊆P.prismCellInternal b

theorem existsUnique_prismParent_internal (P Q : Mesh) {k : {d : ℕ // 2≤d}}
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q) (q : Q.PrismTagInternal) :
    ∃! b : P.PrismTagInternal,P.IsPrismParentInternal Q b q := by
  obtain ⟨i,ht,hr⟩ := (reachable_parent_internal reach).2 q.1
  obtain ⟨z,hz,_,_,sub,_⟩ := (P.spatial i).refined_leaf_area_internal (Q.spatial q.1) hr
    _ (List.get_mem _ q.2)
  obtain ⟨c,rfl⟩ := List.mem_iff_get.mp hz
  refine ⟨⟨i,c⟩,⟨ht,sub⟩,?_⟩
  rintro ⟨j,d⟩ ⟨time,space⟩
  have ij : j=i := by
    by_contra ne
    obtain ⟨s,hs⟩ := Q.time.slab_nonempty q.1
    exact (P.time.slabs_disjoint _ _ ne).le_bot ⟨time hs,ht hs⟩
  subst j
  have hi := ((Q.spatial q.1).cell_interior_nonempty_subset_domain_internal _ (List.get_mem _ q.2)).1
  exact congrArg (Sigma.mk i) ((P.spatial i).cell_containers_eq_internal _ hi d c space sub)

noncomputable def prismParentInternal (P Q : Mesh) {k : {d : ℕ // 2≤d}}
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q) (q : Q.PrismTagInternal) : P.PrismTagInternal :=
  (P.existsUnique_prismParent_internal Q reach q).choose

theorem prismParent_iff_internal (P Q : Mesh) {k : {d : ℕ // 2≤d}} (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (b : P.PrismTagInternal) (q : Q.PrismTagInternal) :
    P.prismParentInternal Q reach q=b ↔ P.IsPrismParentInternal Q b q := by
  have h := (P.existsUnique_prismParent_internal Q reach q).choose_spec
  exact ⟨fun e => e ▸ h.1,fun hb => (h.2 b hb).symm⟩

/-- The descendants on each coarse patch partition all fine physical prisms
for every reachable refinement and every squared local estimator. -/
theorem sum_prismPatches_internal (P Q : Mesh) {k : {d : ℕ // 2≤d}}
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q) (weight : Q.PrismTagInternal → ℝ) :
    (∑ b : P.PrismTagInternal,∑ q∈Finset.univ.filter (fun q => P.prismParentInternal Q reach q=b),weight q)=
      ∑ q,weight q := Finset.sum_fiberwise Finset.univ _ _

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
