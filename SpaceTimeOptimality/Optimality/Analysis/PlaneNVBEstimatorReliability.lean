module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBResidualNodalDecomposition
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedNodalIndicator
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBSelectedTemporalIndicatorIdentification

/-! Recover the graph error of the selected planar solution from its physical
temporal and spatial indicators by summing the nodal residual estimates. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {d : ℕ // 0<d})

/-- Pool the estimates for the actual dual residual at each node, through the
paper's two original measured indicators. The coefficient is independent of
all local size ratios, and of the initial data and load. -/
theorem PlaneNVBSpaceTimeMeshV2.estimatorReliability_of_nodal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (I₀ : TimePartition T)
    (j : ℕ) (hI : I₀.IsEqualMSectionRefinement ⟨j+2,Nat.le_add_left 2 j⟩ Q.time)
    (p : {q : ℕ // 1≤q}) (x : SpatialH10 n₂ Ω)
    (hx : x ∈ planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (hf : HeatModelLoadHasInitialH1 n₂ Ω T I₀ f) (K : ℝ) (hK : 0≤K) :
    let I := Q.time
    let P := (planeNVB_projectedTime_existsUnique_internal I Q.spatial j p x hx f).choose
    let nodal (i : Fin I.slabCount) (l : Fin (j+2)) :=
      let t := I.rightRadauNode i j l
      let W := (heatTemporalProjectLoadOnSlab n₂ Ω T I (j+2) f i).val
      ‖planeNVBFacetDualResidualInternal Ω (PolynomialModule.eval t W)
        (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i))).value.val
        (PolynomialModule.eval t (P i))‖^2
    (∀ i l,nodal i l ≤ K*∑ n,Q.selectedNodalSpatialIndicatorSq p j x hx f i l n) →
      ‖heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f)-
        planeNVBSelectedGraphPointInternal I Q.spatial j p x hx f‖ ≤
        (Real.sqrt 75+Real.sqrt (3*K)*((j:ℝ)+3))*
          (Real.sqrt (∑ i : Fin I.slabCount,(Q.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i)).val) +
           Real.sqrt (∑ i,∑ n,(planeNVBSpatialIndicatorSqInternal I Q.spatial j p x hx f i n).val)) := by
  letI := spatialH10DualRieszInnerInternal n₂ Ω
  letI : CompleteSpace (SpatialH10Dual n₂ Ω) := by unfold SpatialH10Dual; infer_instance
  intro I P nodal bounds
  let S := (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose
  let v := planeNVBSelectedAmbientXInternal I Q.spatial j p x hx f
  let e := heatAmbientGraphPointInternal n₂ Ω T (heatActualSolutionInternal n₂ Ω T x f) -
    planeNVBSelectedGraphPointInternal I Q.spatial j p x hx f
  let residual (v : HeatAmbientXFTCIntersection n₂ Ω T) := (spatialGelfandPivotCLMInternal n₂ Ω).compLp f-
    ((show Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) from v.val.2.val.2)+
     (heatVariationalLaplacianInternal n₂ Ω).compLp v.val.1)
  let res := residual v
  let w i := (I.rightRadauSelectedPhysicalRuleAllInternal i j).weight
  let θ := ∑ i : Fin I.slabCount,(Q.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i)).val
  let η := ∑ i,∑ n,(planeNVBSpatialIndicatorSqInternal I Q.spatial j p x hx f i n).val
  have pooled : ∑ i,∑ l,w i l*nodal i l ≤ K*(((j:ℝ)+3)^2*η) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (Q.sum_selectedNodalSpatialIndicatorSq_le p j x hx f) hK)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro l _
    exact (mul_le_mul_of_nonneg_left (bounds i l) ((I.rightRadauSelectedPhysicalRuleAllInternal i j).weight_pos l).le).trans_eq
      (mul_left_comm ..)
  have dec := Q.originalResidual_sq_le_temporal_add_nodes p j S f (hf.of_refinement_internal hI)
  have spec := (Q.selectedAmbient_existsUnique_fullTrial_internal p j x hx f).choose_spec.1
  let k : {n : ℕ // 2≤n} := ⟨j+2,Nat.le_add_left 2 j⟩
  let W (i : Fin I.slabCount) := (⟨S.val i,S.property.1 i⟩ :
    {q : PolynomialModule ℝ (SpatialH10 n₂ Ω) // ∀ m,j+2<m → q.coeff m=0})
  let N (q : PolynomialModule ℝ (SpatialH10 n₂ Ω)) i l :=
    let t := I.rightRadauNode i j l
    let F := (heatTemporalProjectLoadOnSlab n₂ Ω T I (j+2) f i).val
    ‖planeNVBFacetDualResidualInternal Ω (PolynomialModule.eval t F)
      (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal q)).value.val (PolynomialModule.eval t q)‖^2
  have thetaEq (i) : (heatPhysicalSourceTemporalIndicatorSqInternal n₂ Ω I j i (W i) f (hf.of_refinement_internal hI)).val =
      (Q.measuredLocalSqInternal I₀ j hI p x hx f hf (.inl i)).val :=
    congrArg NNReal.toReal (Q.selected_temporalIndicatorSq_eq_measured I₀ j hI p x hx f hf i)
  change ‖residual (Q.trialStageAmbientInternal p k S).2‖^2 ≤
    75*(∑ i,(heatPhysicalSourceTemporalIndicatorSqInternal n₂ Ω I j i (W i) f (hf.of_refinement_internal hI)).val)+
    3*(∑ i,∑ l,w i l*N (S.val i) i l) at dec
  simp_rw [thetaEq] at dec
  rw [spec.2,spec.1] at dec
  change ‖res‖^2 ≤ 75*θ + 3*(∑ i,∑ l,w i l*nodal i l) at dec
  have hθ : 0≤θ := Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hη : 0≤η := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => NNReal.coe_nonneg _
  have hτ := Real.sq_sqrt hθ
  have hχ := Real.sq_sqrt hη
  have err : ‖e‖≤‖res‖ := (Q.originalResidual_error_bounds p j x hx f).1
  let A := Real.sqrt 75
  let B := Real.sqrt (3*K)*((j:ℝ)+3)
  have eqA : A^2=75 := Real.sq_sqrt (by norm_num)
  have eqB : B^2=3*K*((j:ℝ)+3)^2 := by
    dsimp only [B]
    rw [mul_pow,Real.sq_sqrt (by positivity : 0≤3*K)]
  have hA : 0≤A := Real.sqrt_nonneg _
  have hB : 0≤B := mul_nonneg (Real.sqrt_nonneg _) (by positivity)
  have sq : ‖res‖^2 ≤ (A*Real.sqrt θ)^2+(B*Real.sqrt η)^2 := by
    rw [mul_pow,mul_pow,eqA,eqB,hτ,hχ]
    linarith only [dec,pooled]
  have bound : ‖res‖ ≤ A*Real.sqrt θ+B*Real.sqrt η := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [sq,mul_nonneg (mul_nonneg hA (Real.sqrt_nonneg θ)) (mul_nonneg hB (Real.sqrt_nonneg η))]
  refine err.trans (bound.trans ?_)
  change _ ≤ (A+B)*(Real.sqrt θ+Real.sqrt η)
  nlinarith only [mul_nonneg hA (Real.sqrt_nonneg η),mul_nonneg hB (Real.sqrt_nonneg θ)]

end SpaceTimeOptimality.Optimality
