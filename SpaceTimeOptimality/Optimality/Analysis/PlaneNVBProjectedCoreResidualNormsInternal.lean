module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBProjectedResidualPriceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEResidualTimeFieldsInternal

/-! The broken core residual with both physical Bochner norms and the original spatial price. -/
public section

open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})

private theorem weighted_sq_energy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure ℝ} (w : ℝ) (v : Lp E 2 μ) (g : ℝ → E) (h : ⇑v =ᵐ[μ] g) :
    Integrable (fun t => w * ‖g t‖^2) μ ∧ w * ‖v‖^2 = ∫ t, w * ‖g t‖^2 ∂μ := by
  refine ⟨(((memLp_congr_ae h).mp (Lp.memLp v)).integrable_norm_pow (p := 2) (by decide)).const_mul w,?_⟩
  rw [integral_const_mul,← real_inner_self_eq_norm_sq v,L2.inner_def]
  apply congrArg (w * ·)
  apply integral_congr_ae
  filter_upwards [h] with t ht
  exact (real_inner_self_eq_norm_sq (v t)).trans (congrArg (fun e : E => ‖e‖^2) ht)

/-- On each projected core the physical cell residuals and directed facet jumps
are paid for by the local graph error and the original-load spatial price. -/
theorem planeNVBProjected_coreResidualNorms_price_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1 ≤ q}) :
    ∃ K : ℝ, 0 < K ∧ ∀ {T : {t : ℝ // 0 < t}} (F : TimePartition T)
      (MF : Fin F.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (j : ℕ) (x : SpatialH10 n₂ Ω)
      (hx : x ∈ planeNVBConformingFESpace p (MF ⟨0,F.slabCount_pos⟩))
      (I : TimePartition T) (i : Fin I.slabCount) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (W : PolynomialModule ℝ (SpatialH10 n₂ Ω))
      (f : Lp (SpatialL2 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val))),
      let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
      let D := heatPolynomialModuleDerivativeInternal B
      let size := fun n : Fin M.val.leafNodes.length =>
        (a.nodeTriangle (M.val.leafNodes.get n)).estimatorSizeInternal
      let u := heatActualSolutionInternal n₂ Ω T x f
      let y : Lp (SpatialH10 n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.1
      let dy : Lp (SpatialH10Dual n₂ Ω) 2 (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
      let J := spatialGelfandPivotCLMInternal n₂ Ω
      (∑ n, (size n)^2 * ‖planeNVBFECellResidualTimeInternal I M p B f i n‖^2) +
        (∑ e : M.directedFacetIndexInternal, size e.1 * ‖planeNVBFEFacetJumpTimeInternal I M p B i e‖^2) ≤
        K * ((∫ t in I.slab i, ‖dy t - J (PolynomialModule.eval t D).val.value.val‖^2 +
          ‖y t - (PolynomialModule.eval t B).val‖^2) +
          (planeNVBSearchCellForestPriceInternal F MF j p x hx f I i M : ℝ)) := by
  obtain ⟨K,hK,bound⟩ := planeNVBProjected_residualSearchPrice_internal (a:=a) p
  refine ⟨K,hK,?_⟩
  intro T F MF j x hx I i M W f B D size u y dy J
  let μ := volume.restrict (I.slab i)
  let cell (n : Fin M.val.leafNodes.length) (t : ℝ) :=
    size n ^ 2 * ‖M.facetCellResidualInternal p n (PolynomialModule.eval t B) (f t)
      (PolynomialModule.eval t D).val.value.val‖^2
  let face (e : M.directedFacetIndexInternal) (t : ℝ) :=
    size e.1 * ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (PolynomialModule.eval t B)‖^2
  have hc n : Integrable (cell n) μ ∧ size n ^ 2 * ‖planeNVBFECellResidualTimeInternal I M p B f i n‖^2 =
      ∫ t, cell n t ∂μ := weighted_sq_energy _ _ _ (planeNVBFECellResidualTime_ae_internal I M p B f i n)
  have he e : Integrable (face e) μ ∧ size e.1 * ‖planeNVBFEFacetJumpTimeInternal I M p B i e‖^2 =
      ∫ t, face e t ∂μ := weighted_sq_energy _ _ _ (planeNVBFEFacetJumpTime_ae_internal I M p B i e)
  have hsize (n : Fin M.val.leafNodes.length) : (size n)^2 =
      volume.real (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior :=
    Real.sq_sqrt ENNReal.toReal_nonneg
  have hsum : (∑ n, size n ^ 2 * ‖planeNVBFECellResidualTimeInternal I M p B f i n‖^2) +
      (∑ e : M.directedFacetIndexInternal, size e.1 * ‖planeNVBFEFacetJumpTimeInternal I M p B i e‖^2) =
      ∫ t, (∑ n, cell n t) + ∑ e, face e t ∂μ := by
    simp_rw [(hc _).2,(he _).2]
    rw [← integral_finsetSum _ (fun n _ => (hc n).1),← integral_finsetSum _ (fun e _ => (he e).1),
      ← integral_add (integrable_finsetSum _ (fun n _ => (hc n).1)) (integrable_finsetSum _ (fun e _ => (he e).1))]
  rw [hsum]
  dsimp only [cell,face]
  simp_rw [hsize]
  exact bound F MF j x hx I i M W f

end SpaceTimeOptimality.Optimality
