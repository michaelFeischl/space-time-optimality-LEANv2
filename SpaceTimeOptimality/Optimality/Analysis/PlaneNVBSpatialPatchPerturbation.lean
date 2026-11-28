module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTrialSlabInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedGraphPointInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECollectiveSpatialGraphInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBTrialStageDifferenceEnergyInternal

/-! Perturbation on arbitrary subsets of space-time prisms, as used in the
proof of spatial stability and reduction in the Radau companion paper, §4. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- With the load and mesh fixed, the spatial estimator on every subset of
prisms is Lipschitz in the graph norm. Its coefficient precedes the temporal
grading parameter, the horizon, the two trial fields, and the subset. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem planeNVB_spatial_patch_perturbation_of_shapeBound
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (Cr : {c : ℝ // 0 < c}) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0 < t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1 ≤ c}), Q.IsAdmissibleInternal Cg Cr →
      ∀ (P R : Q.trialStageInternal p k) (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
        (volume.restrict (Ioo 0 T.val)))
        (S : Finset (Σ i : Fin Q.time.slabCount, Fin (Q.spatial i).val.leafNodes.length)),
      let η := fun (v : Q.trialStageInternal p k) =>
        Real.sqrt (∑ b ∈ S, (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k b.1
          (Q.trialStage_existsUnique_slabTrial_internal p k v b.1).choose f b.2).val)
      let point := fun (v : Q.trialStageInternal p k) =>
        heatAmbientGraphPointInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω T (Q.trialStageAmbientInternal p k v).2
      |η P - η R| ≤ C * ‖point P - point R‖ := by
  obtain ⟨K,hK,slabBound⟩ := exists_shape_uniform_feCollectiveSpatial_graph p k Cr σ hσ
  refine ⟨Real.sqrt K, Real.sqrt_pos.mpr hK, ?_⟩
  intro Ω r a bounded shape T Q Cg adm P R f S η point
  let Cell := Σ i : Fin Q.time.slabCount, Fin (Q.spatial i).val.leafNodes.length
  let slab (v : Q.trialStageInternal p k) (i : Fin Q.time.slabCount) :=
    (Q.trialStage_existsUnique_slabTrial_internal p k v i).choose
  let values (v : Q.trialStageInternal p k) : EuclideanSpace ℝ S :=
    WithLp.toLp 2 fun b => Real.sqrt (planeNVBFEPrismSpatialIndicatorSqInternal
      Q.time Q.spatial p k b.val.1 (slab v b.val.1) f b.val.2).val
  have hnorm (v : Q.trialStageInternal p k) : ‖values v‖ = η v := by
    rw [EuclideanSpace.norm_eq]
    simp only [values, Real.norm_eq_abs, sq_abs]
    apply congrArg Real.sqrt
    refine (Finset.sum_congr rfl (fun b _ => Real.sq_sqrt (NNReal.coe_nonneg _))).trans ?_
    exact Finset.sum_coe_sort S (fun b : Cell => (planeNVBFEPrismSpatialIndicatorSqInternal
      Q.time Q.spatial p k b.1 (slab v b.1) f b.2).val)
  let mass (b : Cell) := (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k
    b.1 (slab P b.1 - slab R b.1) 0 b.2).val
  have hlocal (b : S) : ((values P-values R) b)^2 ≤ mass b.val := by
    have h := planeNVBFEPrismSpatialIndicator_reverseTriangle_internal Q.time Q.spatial p k
      b.val.1 (slab P b.val.1) (slab R b.val.1) f b.val.2
    have hs := pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs] at hs
    calc
      _ ≤ (Real.sqrt (mass b.val))^2 := hs
      _ = mass b.val := Real.sq_sqrt (NNReal.coe_nonneg _)
  have hpatch : ‖values P-values R‖^2 ≤ ∑ b : Cell, mass b := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply (Finset.sum_le_sum (fun b _ => hlocal b)).trans
    rw [Finset.sum_coe_sort]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ S) (fun _ _ _ => NNReal.coe_nonneg _)
  let J := (spatialGelfandPivotCLMInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω).comp
    (spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω)
  let energy (i : Fin Q.time.slabCount) := oneDimDirichletPolynomialEnergyInternal
    (Q.time.cut i.castSucc) (Q.time.cut i.succ) J ((P-R).val i)
  have hslab (i : Fin Q.time.slabCount) : ∑ l, mass ⟨i,l⟩ ≤ K*energy i := by
    have h := slabBound a shape Q Cg adm i (slab P i - slab R i)
    have hmap : PolynomialModule.map ℝ (planeNVBConformingFESubmoduleInternal p (Q.spatial i)).subtype
        (slab P i - slab R i).val = (P-R).val i := by
      change PolynomialModule.map ℝ _ ((slab P i).val-(slab R i).val) = P.val i-R.val i
      rw [map_sub, (Q.trialStage_existsUnique_slabTrial_internal p k P i).choose_spec.1,
        (Q.trialStage_existsUnique_slabTrial_internal p k R i).choose_spec.1]
    dsimp only at h
    rw [hmap] at h
    exact h
  have hglobal := Q.trialStage_difference_slabEnergy_le_graphNorm_sq_internal p k P R
  rw [← hnorm, ← hnorm]
  apply (abs_norm_sub_norm_le (values P) (values R)).trans
  apply le_of_sq_le_sq _ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow,Real.sq_sqrt hK.le]
  apply hpatch.trans
  rw [Fintype.sum_sigma]
  calc
    _ ≤ ∑ i, K*energy i := Finset.sum_le_sum fun i _ => hslab i
    _ = K*∑ i, energy i := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hglobal hK.le

/-- With the load and mesh fixed, the spatial estimator on every subset of
prisms is Lipschitz in the graph norm. Its coefficient precedes the temporal
grading parameter, the horizon, the two trial fields, and the subset. -/
theorem planeNVB_spatial_patch_perturbation
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (Cr : {c : ℝ // 0 < c}) :
    ∃ C : ℝ, 0 < C ∧ ∀ {T : {t : ℝ // 0 < t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (Cg : {c : ℝ // 1 ≤ c}), Q.IsAdmissibleInternal Cg Cr →
      ∀ (P R : Q.trialStageInternal p k) (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2
        (volume.restrict (Ioo 0 T.val)))
        (S : Finset (Σ i : Fin Q.time.slabCount, Fin (Q.spatial i).val.leafNodes.length)),
      let η := fun (v : Q.trialStageInternal p k) =>
        Real.sqrt (∑ b ∈ S, (planeNVBFEPrismSpatialIndicatorSqInternal Q.time Q.spatial p k b.1
          (Q.trialStage_existsUnique_slabTrial_internal p k v b.1).choose f b.2).val)
      let point := fun (v : Q.trialStageInternal p k) =>
        heatAmbientGraphPointInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω T (Q.trialStageAmbientInternal p k v).2
      |η P - η R| ≤ C * ‖point P - point R‖ := by
  let geometry := a.exists_shapeBound
  let bound := planeNVB_spatial_patch_perturbation_of_shapeBound p k Cr geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

/-- The perturbation term in Theorem 4.4 for the two selected Radau solutions.
The coarse solution has one representation on the refined mesh that works for
every subset of fine prisms simultaneously. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem planeNVB_selected_spatial_patch_perturbation_of_shapeBound
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ) (Cr : {c : ℝ // 0 < c}) (σ : ℝ) (hσ : 1≤σ) :
    let k : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0 < t}}
      (Q U : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q U)
      (Cg : {c : ℝ // 1 ≤ c}), U.IsAdmissibleInternal Cg Cr →
      ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))),
      let hxU := Q.first_fe_of_reachable_internal k reach p hx
      ∃ coarse : U.trialStageInternal p k, (U.trialStageAmbientInternal p k coarse).2 =
        planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f ∧
        ∀ S : Finset (Σ i : Fin U.time.slabCount, Fin (U.spatial i).val.leafNodes.length),
        |Real.sqrt (∑ b ∈ S, (planeNVBSpatialIndicatorSqInternal U.time U.spatial j p x hxU f b.1 b.2).val) -
          Real.sqrt (∑ b ∈ S, (planeNVBFEPrismSpatialIndicatorSqInternal U.time U.spatial p k b.1
            (U.trialStage_existsUnique_slabTrial_internal p k coarse b.1).choose f b.2).val)| ≤
          C * ‖planeNVBSelectedGraphPointInternal U.time U.spatial j p x hxU f -
            planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖ := by
  intro k
  obtain ⟨C,hC,bound⟩ := planeNVB_spatial_patch_perturbation_of_shapeBound p k Cr σ hσ
  refine ⟨C,hC,?_⟩
  intro Ω r a bounded shape T Q U reach Cg adm x hx f hxU
  let sol := (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose
  obtain ⟨coarse,ambient⟩ := Q.trialStage_refine_ambient_internal U p k reach sol
  have coarseEq := (congrArg Prod.snd ambient).trans
    (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1.2
  refine ⟨coarse,coarseEq,?_⟩
  intro S
  let fine := (U.selectedAmbient_existsUnique_fullTrial_internal p j x hxU f).choose
  have h := bound a shape U Cg adm fine coarse f S
  dsimp only at h
  have indicator (b : Σ i : Fin U.time.slabCount, Fin (U.spatial i).val.leafNodes.length) :
      planeNVBFEPrismSpatialIndicatorSqInternal U.time U.spatial p k b.1
        (U.trialStage_existsUnique_slabTrial_internal p k fine b.1).choose f b.2 =
        planeNVBSpatialIndicatorSqInternal U.time U.spatial j p x hxU f b.1 b.2 := by
    rw [U.selectedFullTrial_slabLift_eq_internal p j x hxU f b.1]
    exact planeNVBFEPrismSpatialIndicatorSq_selected_internal U.time U.spatial j p x hxU f b.1 b.2
  have fineEq : (U.trialStageAmbientInternal p k fine).2 =
      planeNVBSelectedAmbientXInternal U.time U.spatial j p x hxU f :=
    (U.selectedAmbient_existsUnique_fullTrial_internal p j x hxU f).choose_spec.1.2
  simpa only [indicator,coarseEq,fineEq,
    planeNVBSelectedGraphPointInternal] using h

/-- The perturbation term in Theorem 4.4 for the two selected Radau solutions.
The coarse solution has one representation on the refined mesh that works for
every subset of fine prisms simultaneously. -/
theorem planeNVB_selected_spatial_patch_perturbation
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) (j : ℕ) (Cr : {c : ℝ // 0 < c}) :
    let k : {q : ℕ // 2 ≤ q} := ⟨j+2,Nat.le_add_left 2 j⟩
    ∃ C : ℝ, 0 < C ∧ ∀ {T : {t : ℝ // 0 < t}}
      (Q U : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (reach : Relation.ReflTransGen (PlaneNVBSpaceTimeMeshV2.RefinementStepInternal k) Q U)
      (Cg : {c : ℝ // 1 ≤ c}), U.IsAdmissibleInternal Cg Cr →
      ∀ (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
        (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))),
      let hxU := Q.first_fe_of_reachable_internal k reach p hx
      ∃ coarse : U.trialStageInternal p k, (U.trialStageAmbientInternal p k coarse).2 =
        planeNVBSelectedAmbientXInternal Q.time Q.spatial j p x hx f ∧
        ∀ S : Finset (Σ i : Fin U.time.slabCount, Fin (U.spatial i).val.leafNodes.length),
        |Real.sqrt (∑ b ∈ S, (planeNVBSpatialIndicatorSqInternal U.time U.spatial j p x hxU f b.1 b.2).val) -
          Real.sqrt (∑ b ∈ S, (planeNVBFEPrismSpatialIndicatorSqInternal U.time U.spatial p k b.1
            (U.trialStage_existsUnique_slabTrial_internal p k coarse b.1).choose f b.2).val)| ≤
          C * ‖planeNVBSelectedGraphPointInternal U.time U.spatial j p x hxU f -
            planeNVBSelectedGraphPointInternal Q.time Q.spatial j p x hx f‖ := by
  let geometry := a.exists_shapeBound
  let bound := planeNVB_selected_spatial_patch_perturbation_of_shapeBound p j Cr geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality
