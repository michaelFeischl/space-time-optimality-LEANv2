module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialCommonPatch
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSpatialEstimatorRefinement

/-! The three spatial estimator inequalities of the Radau companion paper, Theorem 4.4. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

/-- One constant controls arbitrary descendants, the absolute difference
on common prisms with unchanged outgoing cells, and strict spatial
reduction by the planar factor `(1/2)^(1/4)`. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem planeNVB_spatial_stability_reduction_of_shapeBound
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
        fine-coarse ≤ C*d ∧
        (∀ common : S → Q.PrismTagInternal,
          (∀ b, Q.time.slab (common b).1=P.time.slab b.val.1 ∧
            Q.prismCellInternal (common b)=P.prismCellInternal b.val ∧
            (a.nodeTriangle (Q.outgoingPrismNode (common b))).triangle.closedInterior =
              (a.nodeTriangle (P.outgoingPrismNode b.val)).triangle.closedInterior) →
          |Real.sqrt (∑ b : S,(planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hxQ f
            (common b).1 (common b).2).val)-coarse| ≤ C*d) ∧
        ((∀ b ∈ S,P.StrictPrismDescendants Q b) →
          fine-Real.sqrt (Real.sqrt (1/2 : ℝ))*coarse ≤ C*d) := by
  intro k
  obtain ⟨A,hA,hAZ⟩ := planeNVB_spatial_patch_stability_reduction_of_shapeBound j p Cr σ hσ
  obtain ⟨B,_,hBZ⟩ := planeNVB_common_spatial_patch_stability_of_shapeBound p j Cr σ hσ
  refine ⟨max A B,lt_of_lt_of_le hA (le_max_left ..),?_⟩
  intro Ω r a bounded shape T P Q reach Cg adm x hx f S hxQ d coarse fine
  obtain ⟨one,reduce⟩ := hAZ a shape P Q reach Cg adm x hx f S
  have pos : 0≤d := norm_nonneg _
  have boundA := mul_le_mul_of_nonneg_right (le_max_left A B) pos
  have boundB := mul_le_mul_of_nonneg_right (le_max_right A B) pos
  exact ⟨one.trans boundA,fun common same => (hBZ a shape P Q reach Cg adm x hx f S common same).trans boundB,
    fun strict => (reduce strict).trans boundA⟩

/-- One constant controls arbitrary descendants, the absolute difference
on common prisms with unchanged outgoing cells, and strict spatial
reduction by the planar factor `(1/2)^(1/4)`. -/
theorem planeNVB_spatial_stability_reduction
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
        fine-coarse ≤ C*d ∧
        (∀ common : S → Q.PrismTagInternal,
          (∀ b, Q.time.slab (common b).1=P.time.slab b.val.1 ∧
            Q.prismCellInternal (common b)=P.prismCellInternal b.val ∧
            (a.nodeTriangle (Q.outgoingPrismNode (common b))).triangle.closedInterior =
              (a.nodeTriangle (P.outgoingPrismNode b.val)).triangle.closedInterior) →
          |Real.sqrt (∑ b : S,(planeNVBSpatialIndicatorSqInternal Q.time Q.spatial j p x hxQ f
            (common b).1 (common b).2).val)-coarse| ≤ C*d) ∧
        ((∀ b ∈ S,P.StrictPrismDescendants Q b) →
          fine-Real.sqrt (Real.sqrt (1/2 : ℝ))*coarse ≤ C*d) := by
  let geometry := a.exists_shapeBound
  let bound := planeNVB_spatial_stability_reduction_of_shapeBound j p Cr geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality
