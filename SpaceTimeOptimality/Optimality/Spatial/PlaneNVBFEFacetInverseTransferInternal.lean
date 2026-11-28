module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetSubfaceDisjointInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCoreFacetEnergyInternal

/-! Weighted spatial transfer of all actual directed flux jumps of a
coarse conforming FE field on a refined planar NVB triangulation. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private noncomputable abbrev faceSet {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
    (N : PlaneNVBMeshV2 Ω r a) (e : N.directedFacetIndexInternal) : Set NVBPlane :=
  ((a.nodeTriangle (N.val.leafNodes.get e.1)).triangle.faceOpposite e.2.1).closedInterior

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M N : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (history : ∀ b : PlaneNVBNode r, PlaneNVBTree.isInternalAt (M.val.refinement b.root) b.path →
      PlaneNVBTree.isInternalAt (N.val.refinement b.root) b.path)
    (p : {q : ℕ // 1≤q}) (u : planeNVBConformingFESubmoduleInternal p M)

private abbrev cross := {e : N.directedFacetIndexInternal //
  M.fineCell_coarseParentInternal N history e.1 ≠ M.fineCell_coarseParentInternal N history e.2.2.val.1}

/-- Choose only among actual oriented coarse incidences on which the fine
jump is the physical restriction of the coarse FE jump. -/
private theorem crossWitness (z : cross M N history) :
    ∃ e : M.directedFacetIndexInternal,
      e.1=M.fineCell_coarseParentInternal N history z.val.1 ∧
        ∃ hc : faceSet N z.val ⊆ faceSet M e,
          ‖N.facetFluxJumpInternal p z.val.1 z.val.2.1 z.val.2.2 (M.coreFEFineLiftInternal N p history u)‖^2 =
            ‖planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set (μH[1]) hc) ℝ
              (M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 u)‖^2 := by
  obtain ⟨d,_,neighbor,_,hc,eqv⟩ := M.coreFEFineFacetJump_restrict_of_coarseFacet_internal N history p u
    z.val.1 z.val.2.1 z.val.2.2 z.property
  refine ⟨⟨M.fineCell_coarseParentInternal N history z.val.1,d,neighbor⟩,rfl,hc,?_⟩
  exact congrArg (fun g : Lp ℝ 2 ((μH[1]).restrict (faceSet N z.val)) => ‖g‖^2) eqv

private noncomputable def coarseIncidence (z : cross M N history) : M.directedFacetIndexInternal :=
  (crossWitness M N history p u z).choose

private theorem fiberWitness (z : cross M N history) (e : M.directedFacetIndexInternal)
    (h : coarseIncidence M N history p u z = e) :
    e.1=M.fineCell_coarseParentInternal N history z.val.1 ∧
      ∃ hc : faceSet N z.val ⊆ faceSet M e,
        ‖N.facetFluxJumpInternal p z.val.1 z.val.2.1 z.val.2.2 (M.coreFEFineLiftInternal N p history u)‖^2 =
          ‖planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set (μH[1]) hc) ℝ
            (M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 u)‖^2 := by
  subst e
  exact (crossWitness M N history p u z).choose_spec

omit [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] in
private theorem subfaceEnergy
    (e : M.directedFacetIndexInternal) {ι : Type} [Fintype ι]
    (idx : ι ↪ M.coreBoundaryDirectedFacetIndexInternal N history e.1)
    (hc : ∀ z, faceSet N (idx z).val ⊆ faceSet M e)
    (g : Lp ℝ 2 ((μH[1]).restrict (faceSet M e))) :
    (∑ z, ‖planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set (μH[1]) (hc z)) ℝ g‖^2) ≤ ‖g‖^2 := by
  let t := a.nodeTriangle (M.val.leafNodes.get e.1)
  let fine (z : ι) := a.nodeTriangle (N.val.leafNodes.get (idx z).val.1)
  let j (z : ι) := (idx z).val.2.1
  apply planeNVBCoreFacet_physicalSubface_energy_le_internal t e.2.1 fine j hc _ g
  intro z w hzw
  rw [(fine z).facet_closedSdiffEndpoints_eq_openEdge_internal,(fine w).facet_closedSdiffEndpoints_eq_openEdge_internal]
  exact M.coreBoundaryDirectedFacet_openEdges_disjoint_internal N history e.1 (idx.injective.ne hzw)

private theorem fiberEnergy (e : M.directedFacetIndexInternal) :
    let C := coarseIncidence M N history p u
    let V := M.coreFEFineLiftInternal N p history u
    (∑ z : {y : cross M N history // C y=e}, ‖N.facetFluxJumpInternal p z.val.val.1
      z.val.val.2.1 z.val.val.2.2 V‖^2) ≤ ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 u‖^2 := by
  classical
  intro C V
  let Z := {y : cross M N history // C y=e}
  let edge (z : Z) := z.val.val
  let g := M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 u
  have spec (z : Z) : e.1=M.fineCell_coarseParentInternal N history (edge z).1 ∧
      ∃ hc : faceSet N (edge z) ⊆ faceSet M e,
        ‖N.facetFluxJumpInternal p (edge z).1 (edge z).2.1 (edge z).2.2 V‖^2 =
          ‖planeNVBSearchCellRestrictLpInternal (Measure.restrict_mono_set (μH[1]) hc) ℝ g‖^2 :=
    fiberWitness M N history p u z.val e z.property
  let contain (z : Z) := (spec z).2.choose
  let boundary (z : Z) : M.coreBoundaryDirectedFacetIndexInternal N history e.1 :=
    ⟨edge z,(spec z).1.symm,fun he => z.val.property ((spec z).1.symm.trans he.symm)⟩
  have inj : Function.Injective boundary := by
    intro x y he
    apply Subtype.ext
    apply Subtype.ext
    exact congrArg (fun b : M.coreBoundaryDirectedFacetIndexInternal N history e.1 => b.val) he
  let emb : Z ↪ M.coreBoundaryDirectedFacetIndexInternal N history e.1 := ⟨boundary,inj⟩
  refine (Finset.sum_congr rfl (fun z _ => (spec z).2.choose_spec)).trans_le ?_
  exact subfaceEnergy M N history e emb contain g

private theorem weightedSumOnSupport {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]
    (pred : ι→Prop) [DecidablePred pred] (C : {e // pred e}→κ)
    (f : ι→ℝ) (g : κ→ℝ) (wf : ι→ℝ) (wc : κ→ℝ) (h0 : ∀ y, 0≤wc y)
    (zero : ∀ x, ¬pred x → f x=0) (weights : ∀ z : {x // pred x}, wf z.val=wc (C z))
    (fibers : ∀ e, (∑ z : {y : {x // pred x} // C y=e},f z.val.val)≤g e) :
    (∑ x,wf x*f x)≤∑ y,wc y*g y := by
  have sumZero : (∑ z : {e // ¬pred e},wf z.val*f z.val)=0 :=
    Finset.sum_eq_zero fun z _ => by rw [zero z.val z.property,mul_zero]
  have active : (∑ e,wf e*f e) = ∑ z : {e // pred e},wf z.val*f z.val := by
    have h := Fintype.sum_subtype_add_sum_subtype pred (fun x => wf x*f x)
    rw [sumZero,add_zero] at h
    exact h.symm
  rw [active,←Fintype.sum_fiberwise C (fun z => wf z.val*f z.val)]
  apply Finset.sum_le_sum
  intro e _
  calc
    _ = ∑ z : {y : {x // pred x} // C y=e},wc e*f z.val.val := by
      apply Finset.sum_congr rfl
      intro z _
      rw [weights z.val,z.property]
    _ = wc e*∑ z : {y : {x // pred x} // C y=e},f z.val.val := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (fibers e) (h0 e)

/-- The weighted sum over all directed physical fine facets is at most
the coarse directed sum, for every nonnegative weight on coarse owners.
Interior fine edges inside a coarse cell carry zero jump. -/
theorem PlaneNVBMeshV2.coreFEFineFacetJump_weighted_sum_internal
    (w : Fin M.val.leafNodes.length→ℝ) (hw : ∀ m,0≤w m) :
    let parent := M.fineCell_coarseParentInternal N history
    let V := M.coreFEFineLiftInternal N p history u
    (∑ e : N.directedFacetIndexInternal,w (parent e.1)*‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 V‖^2) ≤
      ∑ e : M.directedFacetIndexInternal,w e.1*‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 u‖^2 := by
  classical
  intro parent V
  let f (e : N.directedFacetIndexInternal) := ‖N.facetFluxJumpInternal p e.1 e.2.1 e.2.2 V‖^2
  let pred (e : N.directedFacetIndexInternal) := parent e.1 ≠ parent e.2.2.val.1
  let C := coarseIncidence M N history p u
  have zero e (he : ¬pred e) : f e=0 := by
    have equal : parent e.1=parent e.2.2.val.1 := not_not.mp he
    have hj := M.coreFEFineFacetJump_zero_of_sameParent_internal N history p u e.1 e.2.1 e.2.2 equal
    exact (congrArg (fun g : Lp ℝ 2 ((μH[1]).restrict (faceSet N e)) => ‖g‖^2) hj).trans (by simp)
  have weights (z : cross M N history) : w (parent z.val.1) = w (C z).1 :=
    congrArg w (crossWitness M N history p u z).choose_spec.1.symm
  exact weightedSumOnSupport pred C f (fun e => ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 u‖^2)
    (fun e => w (parent e.1)) (fun e => w e.1) (fun e => hw e.1) zero weights (fiberEnergy M N history p u)

end SpaceTimeOptimality.Optimality
