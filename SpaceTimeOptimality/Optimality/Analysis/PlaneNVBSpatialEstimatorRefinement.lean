module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialFixedFieldRefinement
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialCommonCell
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialEligibleRegularEstimatesInternal

/-! The planar spatial stability and reduction estimates in the Radau companion paper, Theorem 4.4. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
  [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

private theorem fixedPrism_parentSum (P Q : Mesh) (p : {d : ℕ // 1≤d}) (k : {d : ℕ // 2≤d})
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (trial : P.trialStageInternal p k) (copy : Q.trialStageInternal p k)
    (same : (Q.trialStageAmbientInternal p k copy).2=(P.trialStageAmbientInternal p k trial).2)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (b : P.PrismTagInternal) (reduce : Bool) (strict : reduce=true → P.StrictPrismDescendants Q b) :
    let B i := (P.trialStage_existsUnique_slabTrial_internal p k trial i).choose
    let W i := (Q.trialStage_existsUnique_slabTrial_internal p k copy i).choose
    let weight (z : Q.PrismTagInternal) :=
      (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k z.1 (W z.1) f z.2).val
    (∑ z ∈ Finset.univ.filter (fun z => P.prismParentInternal Q reach z=b),weight z) ≤
      Real.sqrt (if reduce then (1/2 : ℝ) else 1)*
        (planeNVBFEPrismSpatialIndicatorSqInternal P.time P.spatial p k b.1 (B b.1) f b.2).val := by
  classical
  intro B W weight
  let parent := P.prismParentInternal Q reach
  let slabs := Finset.univ.filter fun j => Q.time.slab j ⊆ P.time.slab b.1
  have subI (j : slabs) : Q.time.slab j.val ⊆ P.time.slab b.1 := (Finset.mem_filter.mp j.property).2
  let history (j : slabs) := (PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp
    (spatialRefinement_of_slab_subset reach (subI j))
  let owner (j : slabs) := (P.spatial b.1).fineCell_coarseParentInternal (Q.spatial j.val) (history j)
  have parentEq (j : slabs) (n : Fin (Q.spatial j.val).val.leafNodes.length) :
      parent ⟨j.val,n⟩=b ↔ owner j n=b.2 := by
    rw [show parent ⟨j.val,n⟩=b ↔ _ from P.prismParent_iff_internal Q reach b ⟨j.val,n⟩]
    have holds := (P.spatial b.1).fineCell_coarseParent_contains_internal (Q.spatial j.val) (history j) n
    constructor
    · intro h
      exact ((P.spatial b.1).fineCell_coarseParent_existsUnique_internal (Q.spatial j.val) (history j) n).unique holds h.2
    · intro h
      refine ⟨subI j,?_⟩
      change _ ⊆ (a.nodeTriangle ((P.spatial b.1).val.leafNodes.get (owner j n))).triangle.closedInterior at holds
      rw [h] at holds
      exact holds
  let F (j : Fin Q.time.slabCount) := ∑ n : Fin (Q.spatial j).val.leafNodes.length,
    if parent ⟨j,n⟩=b then weight ⟨j,n⟩ else 0
  have outside (j : Fin Q.time.slabCount) (hj : j ∉ slabs) : F j=0 := by
    apply Finset.sum_eq_zero
    intro n _
    apply ite_eq_right
    intro h
    exact hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _,((P.prismParent_iff_internal Q reach b _).mp h).1⟩)
  have decomp : (∑ z ∈ Finset.univ.filter (fun z => parent z=b),weight z) = ∑ j : slabs,F j.val := by
    rw [Finset.sum_filter,Fintype.sum_sigma,Finset.sum_coe_sort]
    exact (Finset.sum_subset (Finset.subset_univ _) (fun j _ => outside j)).symm
  rw [decomp]
  calc
    _ = ∑ j : slabs, ∑ n ∈ Finset.univ.filter (fun n => owner j n=b.2),weight ⟨j.val,n⟩ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_filter]
      exact Finset.sum_congr rfl (fun n _ => if_congr (parentEq j n) rfl rfl)
    _ ≤ _ := P.fixedField_prism_refinement Q p k reach b reduce strict (B b.1) f slabs subI
      (fun j => W j.val) (fun j => P.refinedTrial_slabLift Q p k trial copy same _ _ (subI j) (history j))

/-- Fixed coarse stages satisfy both monotonicity and the strict reduction
factor on every marked subset of coarse prisms. -/
theorem fixedField_spatial_patch_bound (P Q : Mesh) (p : {d : ℕ // 1≤d}) (k : {d : ℕ // 2≤d})
    (reach : Relation.ReflTransGen (RefinementStepInternal k) P Q)
    (trial : P.trialStageInternal p k) (copy : Q.trialStageInternal p k)
    (same : (Q.trialStageAmbientInternal p k copy).2=(P.trialStageAmbientInternal p k trial).2)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (S : Finset P.PrismTagInternal) (reduce : Bool) (strict : reduce=true → ∀ b ∈ S,P.StrictPrismDescendants Q b) :
    let B i := (P.trialStage_existsUnique_slabTrial_internal p k trial i).choose
    let W i := (Q.trialStage_existsUnique_slabTrial_internal p k copy i).choose
    Real.sqrt (∑ z ∈ Finset.univ.filter (fun z => P.prismParentInternal Q reach z∈S),
      (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k z.1 (W z.1) f z.2).val) ≤
      Real.sqrt (Real.sqrt (if reduce then (1/2 : ℝ) else 1)) *
      Real.sqrt (∑ b ∈ S, (planeNVBFEPrismSpatialIndicatorSqInternal P.time P.spatial p k b.1 (B b.1) f b.2).val) := by
  classical
  intro B W
  rw [← Real.sqrt_mul (Real.sqrt_nonneg _)]
  apply Real.sqrt_le_sqrt
  rw [← Finset.sum_fiberwise_eq_sum_filter,Finset.mul_sum]
  exact Finset.sum_le_sum fun b hb => fixedPrism_parentSum P Q p k reach trial copy same f b reduce
    (fun h => strict h b hb)

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

namespace SpaceTimeOptimality.Optimality

/-- One-sided stability on all descendants of a marked patch and strict
reduction by the fourth root of one half on the designated strict patches.
Both hold for the original square-integrable physical load. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem planeNVB_spatial_patch_stability_reduction_of_shapeBound
    (j : ℕ) (p : {d : ℕ // 1≤d}) (Cr : {c : ℝ // 0<c}) (σ : ℝ) (hσ : 1≤σ) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0<t}} (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
      (Cg : {c : ℝ // 1≤c}), Q.IsAdmissibleInternal Cg Cr →
      ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (S : Finset P.PrismTagInternal),
        let hxQ := P.first_fe_of_reachable_internal k reach p hx
        let d := ‖planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hxQ f -
          planeNVBSelectedGraphPointInternal P.time P.spatial j p x hx f‖
        let coarse := Real.sqrt (∑ b ∈ S,(planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2).val)
        let fine := Real.sqrt (P.spatialPatchMassInternal Q reach j p x hxQ f S)
        fine-coarse ≤ C*d ∧ ((∀ b ∈ S,P.StrictPrismDescendants Q b) →
          fine-Real.sqrt (Real.sqrt (1/2 : ℝ))*coarse ≤ C*d) := by
  classical
  intro k
  obtain ⟨C,hC,perturb⟩ := planeNVB_selected_spatial_patch_perturbation_of_shapeBound p j Cr σ hσ
  refine ⟨C,hC,?_⟩
  intro Ω r a bounded shape T P Q reach Cg adm x hx f S hxQ d coarse fine
  obtain ⟨copy,copyEq,allPatch⟩ := perturb a shape P Q reach Cg adm x hx f
  let trial := (P.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose
  have same := copyEq.trans (P.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1.2.symm
  let patch := Finset.univ.filter fun q => P.prismParentInternal Q reach q ∈ S
  have changeBound := (abs_le.mp (allPatch patch)).2
  have selected (b : P.PrismTagInternal) :
      planeNVBFEPrismSpatialIndicatorSqInternal P.time P.spatial p k b.1
        (P.trialStage_existsUnique_slabTrial_internal p k trial b.1).choose f b.2 =
      planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2 := by
    rw [P.selectedFullTrial_slabLift_eq_internal p j x hx f b.1]
    exact planeNVBFEPrismSpatialIndicatorSq_selected_internal P.time P.spatial j p x hx f b.1 b.2
  have estimate (reduce : Bool) (strict : reduce=true → ∀ b ∈ S,P.StrictPrismDescendants Q b) :
      Real.sqrt (P.spatialPatchMassInternal Q reach j p x hxQ f S) -
        Real.sqrt (Real.sqrt (if reduce then (1/2 : ℝ) else 1)) *
          Real.sqrt (∑ b ∈ S,(planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2).val)
        ≤ C*d := by
    have fixed := P.fixedField_spatial_patch_bound Q p k reach trial copy same f S reduce strict
    dsimp only at fixed
    simp only [selected] at fixed
    exact (sub_le_sub_left fixed _).trans changeBound
  constructor
  · simpa only [Bool.false_eq_true,ite_false,Real.sqrt_one,one_mul,coarse,fine] using estimate false (by simp)
  · intro strict
    exact estimate true (fun _ => strict)

/-- One-sided stability on all descendants of a marked patch and strict
reduction by the fourth root of one half on the designated strict patches.
Both hold for the original square-integrable physical load. -/
theorem planeNVB_spatial_patch_stability_reduction
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (j : ℕ) (p : {d : ℕ // 1≤d}) (Cr : {c : ℝ // 0<c}) :
    let k : {d : ℕ // 2≤d} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ C : ℝ,0<C ∧ ∀ {T : {t : ℝ // 0<t}} (P Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) P Q)
      (Cg : {c : ℝ // 1≤c}), Q.IsAdmissibleInternal Cg Cr →
      ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
        (S : Finset P.PrismTagInternal),
        let hxQ := P.first_fe_of_reachable_internal k reach p hx
        let d := ‖planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hxQ f -
          planeNVBSelectedGraphPointInternal P.time P.spatial j p x hx f‖
        let coarse := Real.sqrt (∑ b ∈ S,(planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hx f b.1 b.2).val)
        let fine := Real.sqrt (P.spatialPatchMassInternal Q reach j p x hxQ f S)
        fine-coarse ≤ C*d ∧ ((∀ b ∈ S,P.StrictPrismDescendants Q b) →
          fine-Real.sqrt (Real.sqrt (1/2 : ℝ))*coarse ≤ C*d) := by
  let geometry := a.exists_shapeBound
  let bound := planeNVB_spatial_patch_stability_reduction_of_shapeBound j p Cr geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

/-- The two spatial estimates required by the instance-optimality algorithm. -/
theorem planeNVB_spatialEligibleRegularEstimates
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (j : ℕ) (p : {d : ℕ // 1≤d}) (Cr : {c : ℝ // 0<c}) :
    PlaneNVBCitedSpatialEligibleRegularEstimatesInternal Ω r a j p Cr := by
  let _ : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a.property.1.2.1⟩
  obtain ⟨C,hC,bound⟩ := planeNVB_spatial_patch_stability_reduction a j p Cr
  refine ⟨C,C,hC,hC,?_⟩
  intro Cs T Cg P hP Q hp hq x hx f hf reach hxQ d S
  exact bound P Q.val reach Cg Q.property.2 x hx f S

end SpaceTimeOptimality.Optimality
