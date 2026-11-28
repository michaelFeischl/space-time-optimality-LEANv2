module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBProjectedResidualTimeFieldsInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatActualSolutionResidualInternal

/-! Time integration of the physical planar projected residual bound. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem planeNVBProjected_residualDensity_integrable_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (i : Fin I.slabCount)
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) :
    let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
    let D := heatPolynomialModuleDerivativeInternal B
    let C (n : Fin M.val.leafNodes.length) :=
      (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
    Integrable (fun s =>
      (∑ n : Fin M.val.leafNodes.length,
        volume.real (C n) *
          ‖M.facetCellResidualInternal p n (PolynomialModule.eval s B) (f s)
            (PolynomialModule.eval s D).val.value.val‖ ^ 2) +
      ∑ e : M.directedFacetIndexInternal,
        Real.sqrt (volume.real (C e.1)) *
          ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
            (PolynomialModule.eval s B)‖ ^ 2)
      (volume.restrict (I.slab i)) := by
  intro B D C
  let μ := volume.restrict (I.slab i)
  have hcell (n : Fin M.val.leafNodes.length) :
      Integrable (fun s => volume.real (C n) *
        ‖M.facetCellResidualInternal p n (PolynomialModule.eval s B) (f s)
          (PolynomialModule.eval s D).val.value.val‖ ^ 2) μ := by
    let Z := planeNVBProjectedCellResidualTimeInternal I M p W f i n
    have hZ : Integrable (fun s => ‖Z s‖ ^ 2) μ :=
      (Lp.memLp Z).integrable_norm_pow (by decide)
    have hAe := planeNVBProjectedCellResidualTime_ae_internal I M p W f i n
    change (Z : ℝ → _) =ᵐ[μ] (fun s =>
      M.facetCellResidualInternal p n (PolynomialModule.eval s B) (f s)
        (PolynomialModule.eval s D).val.value.val) at hAe
    have hAct : Integrable (fun s =>
        ‖M.facetCellResidualInternal p n (PolynomialModule.eval s B) (f s)
          (PolynomialModule.eval s D).val.value.val‖ ^ 2) μ :=
      hZ.congr (hAe.mono fun s hs => congrArg (fun q => ‖q‖ ^ 2) hs)
    exact hAct.const_mul _
  have hface (e : M.directedFacetIndexInternal) :
      Integrable (fun s => Real.sqrt (volume.real (C e.1)) *
        ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
          (PolynomialModule.eval s B)‖ ^ 2) μ := by
    let Z := planeNVBProjectedFacetJumpTimeInternal I M p W i e
    have hZ : Integrable (fun s => ‖Z s‖ ^ 2) μ :=
      (Lp.memLp Z).integrable_norm_pow (by decide)
    have hAe := planeNVBProjectedFacetJumpTime_ae_internal I M p W i e
    change (Z : ℝ → _) =ᵐ[μ] (fun s =>
      M.facetFluxJumpInternal p e.1 e.2.1 e.2.2 (PolynomialModule.eval s B)) at hAe
    have hAct : Integrable (fun s =>
        ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
          (PolynomialModule.eval s B)‖ ^ 2) μ :=
      hZ.congr (hAe.mono fun s hs => congrArg (fun q => ‖q‖ ^ 2) hs)
    exact hAct.const_mul _
  exact (integrable_finsetSum _ fun n _ => hcell n).add
    (integrable_finsetSum _ fun e _ => hface e)

theorem planeNVBProjected_errorOscDensity_integrable_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    {T : {t : ℝ // 0 < t}}
    (I : TimePartition T) (i : Fin I.slabCount)
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1 ≤ q})
    (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
    (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (u : Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val)))
    (du : Lp (SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
      (volume.restrict (Ioo 0 T.val))) :
    let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
    let D := heatPolynomialModuleDerivativeInternal B
    let C (n : Fin M.val.leafNodes.length) :=
      (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
    let J := spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
    Integrable (fun s => ‖du s - J (PolynomialModule.eval s D).val.value.val‖ ^ 2)
      (volume.restrict (I.slab i)) ∧
    Integrable (fun s => ‖u s - (PolynomialModule.eval s B).val‖ ^ 2)
      (volume.restrict (I.slab i)) ∧
    (∀ n : Fin M.val.leafNodes.length,
      Integrable (fun s => volume.real (C n) *
        ‖M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
          (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
            (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))‖ ^ 2)
        (volume.restrict (I.slab i))) ∧
    Integrable (fun s =>
      ‖du s - J (PolynomialModule.eval s D).val.value.val‖ ^ 2 +
      ‖u s - (PolynomialModule.eval s B).val‖ ^ 2 +
      ∑ n : Fin M.val.leafNodes.length,
        volume.real (C n) *
          ‖M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
            (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
              (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))‖ ^ 2)
      (volume.restrict (I.slab i)) := by
  intro B D C J
  let μ := volume.restrict (I.slab i)
  let S := planeNVBConformingFESubmoduleInternal p M
  let V := spatialH10ValueContinuousInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
  have hμ : μ ≤ volume.restrict (Ioo 0 T.val) := by
    change volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val)
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  have hB : MemLp (fun s => PolynomialModule.eval s B) 2 μ := by
    simpa only [μ, TimePartition.slab] using
      (heatPolynomialModule_eval_memLp_Ioc_internal B
        (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ))
  have hD : MemLp (fun s => PolynomialModule.eval s D) 2 μ := by
    simpa only [μ, TimePartition.slab] using
      (heatPolynomialModule_eval_memLp_Ioc_internal D
        (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ))
  have hVraw := ((Lp.memLp u).mono_measure hμ).sub (S.subtypeL.comp_memLp' hB)
  have hVint : Integrable (fun s => ‖u s - (PolynomialModule.eval s B).val‖ ^ 2) μ := by
    apply (hVraw.integrable_norm_pow (by decide)).congr
    exact .of_forall fun s => by
      change ‖u s - S.subtypeL (PolynomialModule.eval s B)‖ ^ 2 = _
      rfl
  let Q := (J.comp V).comp S.subtypeL
  have hDraw := ((Lp.memLp du).mono_measure hμ).sub (Q.comp_memLp' hD)
  have hDint : Integrable (fun s => ‖du s - J (PolynomialModule.eval s D).val.value.val‖ ^ 2) μ := by
    have hQ (s : ℝ) : Q (PolynomialModule.eval s D) =
        J (PolynomialModule.eval s D).val.value.val := by
      change J (V (PolynomialModule.eval s D).val) = _
      have hv : V (PolynomialModule.eval s D).val =
          (PolynomialModule.eval s D).val.value.val := by
        change spatialH10ValueLinear ⟨2, Nat.zero_lt_succ 1⟩ Ω
          (PolynomialModule.eval s D).val = _
        exact spatialH10ValueLinear_apply ..
      rw [hv]
    apply (hDraw.integrable_norm_pow (by decide)).congr
    exact .of_forall fun s => by
      change ‖du s - Q (PolynomialModule.eval s D)‖ ^ 2 = _
      rw [hQ s]
  have hOsc (n : Fin M.val.leafNodes.length) :
      Integrable (fun s => volume.real (C n) *
        ‖M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
          (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
            (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))‖ ^ 2) μ := by
    let Z := planeNVBProjectedCellOscillationTimeInternal I M p f i n
    have hZ : Integrable (fun s => ‖Z s‖ ^ 2) μ :=
      (Lp.memLp Z).integrable_norm_pow (by decide)
    have hAe := planeNVBProjectedCellOscillationTime_ae_internal I M p f i n
    change (Z : ℝ → _) =ᵐ[μ] (fun s =>
      M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
        (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
          (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))) at hAe
    have hAct : Integrable (fun s => ‖M.cellL2RestrictionInternal
        (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
          (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
            (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))‖ ^ 2) μ :=
      hZ.congr (hAe.mono fun s hs => congrArg (fun q => ‖q‖ ^ 2) hs)
    exact hAct.const_mul _
  exact ⟨hDint, hVint, hOsc,
    (hDint.add hVint).add (integrable_finsetSum _ fun n _ => hOsc n)⟩

/-- Physical slab integration of the fixed-time projected residual bound,
using the actual selected weak heat solution and its one common a.e. PDE
identity. -/
theorem exists_shape_uniform_projected_residualTimeEfficiency (p : {q : ℕ // 1 ≤ q}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ Ceff : ℝ, 0 < Ceff ∧
      ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ {T : {t : ℝ // 0 < t}}
        (I : TimePartition T) (i : Fin I.slabCount)
        (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val)))
        (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω),
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let D := heatPolynomialModuleDerivativeInternal B
        let Cell (n : Fin M.val.leafNodes.length) :=
          (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
        let R (n : Fin M.val.leafNodes.length) (s : ℝ) :=
          M.facetCellResidualInternal p n (PolynomialModule.eval s B) (f s)
            (PolynomialModule.eval s D).val.value.val
        let O (n : Fin M.val.leafNodes.length) (s : ℝ) :=
          M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
          (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
            (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))
        let u := heatActualSolutionInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T x f
        let y : Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val)) := u.val.1
        let du : Lp (SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
        let J := spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let cellMass (s : ℝ) := ∑ n : Fin M.val.leafNodes.length,
          volume.real (Cell n) * ‖R n s‖ ^ 2
        let faceMass (s : ℝ) := ∑ e : M.directedFacetIndexInternal,
          Real.sqrt (volume.real (Cell e.1)) *
            ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
              (PolynomialModule.eval s B)‖ ^ 2
        let err (s : ℝ) :=
          ‖du s - J (PolynomialModule.eval s D).val.value.val‖ ^ 2 +
          ‖y s - (PolynomialModule.eval s B).val‖ ^ 2
        let osc (s : ℝ) := ∑ n : Fin M.val.leafNodes.length,
          volume.real (Cell n) * ‖O n s‖ ^ 2
        (∫ s in I.slab i, cellMass s + faceMass s) ≤
          Ceff * ((∫ s in I.slab i, err s) +
            ∑ n : Fin M.val.leafNodes.length,
              volume.real (Cell n) * ∫ s in I.slab i, ‖O n s‖ ^ 2) := by
  obtain ⟨C0,hC0,hfixed⟩ := exists_shape_uniform_projected_residualEfficiency p σ hσ
  let Ceff := 2 * C0
  have hCeff : 0 < Ceff := by dsimp [Ceff]; positivity
  refine ⟨Ceff,hCeff,?_⟩
  intro Ω r a hb hshape
  specialize hfixed a hshape
  intro T I i M W f x B D Cell R O u y du J cellMass faceMass err osc
  let μ := volume.restrict (I.slab i)
  have hμ : μ ≤ volume.restrict (Ioo 0 T.val) := by
    change volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val)
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  have hSrc := heatActualSolution_residual_ae_internal
    ⟨2, Nat.zero_lt_succ 1⟩ Ω T x f
  change ∀ᵐ s ∂volume.restrict (Ioo 0 T.val),
    du s + heatVariationalLaplacianInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω (y s) = J (f s) ∧
      ∀ b : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω,
        ∀ d : SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω,
          let rr := J (f s) - J d -
            heatVariationalLaplacianInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω b
          rr = (du s - J d) +
            heatVariationalLaplacianInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω (y s - b) ∧
          ‖rr‖ ^ 2 ≤ 2 * (‖du s - J d‖ ^ 2 + ‖y s - b‖ ^ 2) at hSrc
  have hPoint : ∀ᵐ s ∂μ,
      cellMass s + faceMass s ≤ Ceff * (err s + osc s) := by
    filter_upwards [hSrc.filter_mono (ae_mono hμ)] with s hs
    let b := PolynomialModule.eval s B
    let d := PolynomialModule.eval s D
    let rr : SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
      planeNVBFacetDualResidualInternal Ω (f s) d.val.value.val b.val
    have hPDE := (hs.2 b.val d.val.value.val).2
    change ‖rr‖ ^ 2 ≤ 2 * (‖du s - J d.val.value.val‖ ^ 2 +
      ‖y s - b.val‖ ^ 2) at hPDE
    have hF := hfixed M W f s
    let G : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω :=
      (InnerProductSpace.toDual ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω)).symm rr
    let DG : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) :=
      SpatialH10.gradient ⟨2, Nat.zero_lt_succ 1⟩ Ω G
    change cellMass s + faceMass s ≤ C0 *
      ((∫ z, ‖DG z‖ ^ 2 ∂volume.restrict (Ω : Set NVBPlane)) + osc s) at hF
    have hRiesz := heatDualRiesz_gradientIntegral_eq_normSq_internal
      ⟨2, Nat.zero_lt_succ 1⟩ Ω rr
    change (∫ z, ‖DG z‖ ^ 2 ∂volume.restrict (Ω : Set NVBPlane)) =
      ‖rr‖ ^ 2 at hRiesz
    have ho : 0 ≤ osc s := Finset.sum_nonneg fun n _ =>
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
    calc
      cellMass s + faceMass s ≤ C0 * (‖rr‖ ^ 2 + osc s) := by rw [←hRiesz]; exact hF
      _ ≤ C0 * (2 * err s + osc s) :=
        mul_le_mul_of_nonneg_left (add_le_add_left hPDE _) hC0.le
      _ ≤ Ceff * (err s + osc s) := by
        dsimp [Ceff]
        nlinarith only [mul_nonneg hC0.le ho]
  have hLHS := planeNVBProjected_residualDensity_integrable_internal I i M p W f
  change Integrable (fun s => cellMass s + faceMass s) μ at hLHS
  have hRHS := planeNVBProjected_errorOscDensity_integrable_internal I i M p W f y du
  have hRHS' : Integrable (fun s => err s + osc s) μ := hRHS.2.2.2
  have hMain := integral_mono_ae hLHS (hRHS'.const_mul Ceff) hPoint
  change (∫ s in I.slab i, cellMass s + faceMass s) ≤
    ∫ s in I.slab i, Ceff * (err s + osc s) at hMain
  rw [integral_const_mul] at hMain
  have hErrInt : Integrable err μ := hRHS.1.add hRHS.2.1
  have hOscInt (n : Fin M.val.leafNodes.length) :
      Integrable (fun s => volume.real (Cell n) * ‖O n s‖ ^ 2) μ := hRHS.2.2.1 n
  have hOscSum : Integrable osc μ :=
    integrable_finsetSum _ fun n _ => hOscInt n
  have hsplit : (∫ s in I.slab i, err s + osc s) =
      (∫ s in I.slab i, err s) +
        ∑ n : Fin M.val.leafNodes.length,
          volume.real (Cell n) * ∫ s in I.slab i, ‖O n s‖ ^ 2 := by
    rw [integral_add hErrInt hOscSum]
    congr 1
    change (∫ s, ∑ n : Fin M.val.leafNodes.length,
      volume.real (Cell n) * ‖O n s‖ ^ 2 ∂μ) = _
    rw [integral_finsetSum _ (fun n _ => hOscInt n)]
    exact Finset.sum_congr rfl fun n _ => by rw [integral_const_mul]
  rw [hsplit] at hMain
  exact hMain

theorem planeNVBProjected_residualTimeEfficiency_internal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1 ≤ q}) :
    ∃ Ceff : ℝ, 0 < Ceff ∧
      ∀ {T : {t : ℝ // 0 < t}}
        (I : TimePartition T) (i : Fin I.slabCount)
        (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
        (W : PolynomialModule ℝ (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω))
        (f : Lp (SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val)))
        (x : SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω),
        let B := PolynomialModule.map ℝ (M.massProjectorInternal p).toLinearMap W
        let D := heatPolynomialModuleDerivativeInternal B
        let Cell (n : Fin M.val.leafNodes.length) :=
          (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior
        let R (n : Fin M.val.leafNodes.length) (s : ℝ) :=
          M.facetCellResidualInternal p n (PolynomialModule.eval s B) (f s)
            (PolynomialModule.eval s D).val.value.val
        let O (n : Fin M.val.leafNodes.length) (s : ℝ) :=
          M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s) -
          (a.nodeTriangle (M.val.leafNodes.get n)).searchValueProjectorInternal p.val
            (M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n) (f s))
        let u := heatActualSolutionInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω T x f
        let y : Lp (SpatialH10 ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val)) := u.val.1
        let du : Lp (SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2
          (volume.restrict (Ioo 0 T.val)) := u.val.2.val.2
        let J := spatialGelfandPivotCLMInternal ⟨2, Nat.zero_lt_succ 1⟩ Ω
        let cellMass (s : ℝ) := ∑ n : Fin M.val.leafNodes.length,
          volume.real (Cell n) * ‖R n s‖ ^ 2
        let faceMass (s : ℝ) := ∑ e : M.directedFacetIndexInternal,
          Real.sqrt (volume.real (Cell e.1)) *
            ‖M.facetFluxJumpInternal p e.1 e.2.1 e.2.2
              (PolynomialModule.eval s B)‖ ^ 2
        let err (s : ℝ) :=
          ‖du s - J (PolynomialModule.eval s D).val.value.val‖ ^ 2 +
          ‖y s - (PolynomialModule.eval s B).val‖ ^ 2
        let osc (s : ℝ) := ∑ n : Fin M.val.leafNodes.length,
          volume.real (Cell n) * ‖O n s‖ ^ 2
        (∫ s in I.slab i, cellMass s + faceMass s) ≤
          Ceff * ((∫ s in I.slab i, err s) +
            ∑ n : Fin M.val.leafNodes.length,
              volume.real (Cell n) * ∫ s in I.slab i, ‖O n s‖ ^ 2) := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_projected_residualTimeEfficiency p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
