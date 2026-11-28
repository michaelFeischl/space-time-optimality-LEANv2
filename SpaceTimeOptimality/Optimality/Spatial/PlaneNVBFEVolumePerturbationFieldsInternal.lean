module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEResidualTimeFieldsInternal

/-! The actual zero-load FE cell residual is its polynomial Laplacian
minus the physical restriction of the pivot-space time derivative. -/

public section

open Set TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- Bounded linear maps commute with the genuine Bochner L² realization
of a temporal polynomial on its physical half-open slab. -/
theorem heatVolumePerturbation_evalLp_map_internal {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (H : E →L[ℝ] F) (b c : ℝ) (h : b<c) (D : PolynomialModule ℝ E) :
    heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ H.toLinearMap D) =
      H.compLp (heatPolynomialModule_evalLp_Ioc_internal b c h D) := by
  let g := heatPolynomialModule_evalLp_Ioc_internal b c h D
  let Q := PolynomialModule.map ℝ H.toLinearMap D
  let v := heatPolynomialModule_evalLp_Ioc_internal b c h Q
  have hd : ⇑g =ᵐ[volume.restrict (Ioc b c)] fun t => PolynomialModule.eval t D :=
    (heatPolynomialModule_eval_memLp_Ioc_internal D b c h).coeFn_toLp
  have hv : ⇑v =ᵐ[volume.restrict (Ioc b c)] fun t => PolynomialModule.eval t Q :=
    (heatPolynomialModule_eval_memLp_Ioc_internal Q b c h).coeFn_toLp
  apply Lp.ext
  filter_upwards [H.coeFn_compLp g,hd,hv] with t he hD hV
  change v t=H.compLp g t
  rw [he,hD,hV]
  exact PolynomialModule.eval_map ℝ H.toLinearMap D t

private theorem derivativeEmbedded {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (A : E →L[ℝ] F) (B : PolynomialModule ℝ E) (t : ℝ) :
    A (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)) =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (PolynomialModule.map ℝ A.toLinearMap B)) := by
  have hd := A.hasFDerivAt.comp_hasDerivAt t (heatPolynomialModule_hasDerivAt_eval_internal B t)
  have he : (fun s => A (PolynomialModule.eval s B)) =
      (fun s => PolynomialModule.eval s (PolynomialModule.map ℝ A.toLinearMap B)) :=
    funext (fun s => (PolynomialModule.eval_map ℝ A.toLinearMap B s).symm)
  change HasDerivAt (fun s => A (PolynomialModule.eval s B))
    (A (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B))) t at hd
  rw [he] at hd
  exact hd.unique (heatPolynomialModule_hasDerivAt_eval_internal _ t)

/-- The zero load cancels as its genuine a.e. representative. The time
derivative is taken on the embedded V polynomial, then transported into H. -/
theorem planeNVBFEVolumePerturbation_zeroResidual_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (i : Fin I.slabCount) (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M))
    (n : Fin M.val.leafNodes.length) :
    let S := planeNVBConformingFESubmoduleInternal p M
    let H := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
    let P := PolynomialModule.map ℝ S.subtype B
    let V := PolynomialModule.map ℝ H.toLinearMap (heatPolynomialModuleDerivativeInternal P)
    let L := M.cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n)
    let R := M.cellL2RestrictionInternal _ (List.get_mem _ n)
    let e := I.cut_strictMono i.castSucc_lt_succ
    planeNVBFECellResidualTimeInternal I M p B 0 i n =
      heatPolynomialModule_evalLp_Ioc_internal _ _ e (PolynomialModule.map ℝ L B) -
        R.compLp (heatPolynomialModule_evalLp_Ioc_internal _ _ e V) := by
  intro S H P V L R e
  let μ := volume.restrict (I.slab i)
  let f0 : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)) := 0
  let w := heatPolynomialModule_evalLp_Ioc_internal _ _ e V
  let Δ := heatPolynomialModule_evalLp_Ioc_internal _ _ e (PolynomialModule.map ℝ L B)
  have hμ : μ ≤ volume.restrict (Ioo 0 T.val) := by
    rw [show μ=volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ)) from (heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i).symm]
    exact heatTimeSlabMeasure_le_global_internal T I i
  have hz : ⇑f0 =ᵐ[μ] (0 : ℝ → SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) :=
    (Lp.coeFn_zero _ _ _).filter_mono (ae_mono hμ)
  have hw : ⇑w =ᵐ[μ] fun t => PolynomialModule.eval t V := (heatPolynomialModule_eval_memLp_Ioc_internal V _ _ e).coeFn_toLp
  have hL : ⇑Δ =ᵐ[μ] fun t => PolynomialModule.eval t (PolynomialModule.map ℝ L B) :=
    (heatPolynomialModule_eval_memLp_Ioc_internal (PolynomialModule.map ℝ L B) _ _ e).coeFn_toLp
  apply Lp.ext
  filter_upwards [planeNVBFECellResidualTime_ae_internal I M p B f0 i n, Lp.coeFn_sub Δ (R.compLp w),
    R.coeFn_compLp w,hL,hw,hz] with t hR hs hrest hΔ hW hzero
  have hder : (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)).val =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P) := derivativeEmbedded S.subtypeL B t
  have hval : PolynomialModule.eval t V = (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)).val.value.val := by
    have hm := PolynomialModule.eval_map ℝ H.toLinearMap (heatPolynomialModuleDerivativeInternal P) t
    change PolynomialModule.eval t V=H (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)) at hm
    rw [←hder] at hm
    exact hm.trans (spatialH10ValueLinear_apply ..)
  have hLap : PolynomialModule.eval t (PolynomialModule.map ℝ L B)=L (PolynomialModule.eval t B) :=
    PolynomialModule.eval_map ℝ L B t
  change _ = (Δ-R.compLp w) t
  rw [hs,Pi.sub_apply,hΔ,hLap,hrest,hW,hval,hR]
  change R (f0 t)-R (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal B)).val.value.val +
    L (PolynomialModule.eval t B) = _
  change f0 t=0 at hzero
  rw [hzero,map_zero,zero_sub]
  abel

end SpaceTimeOptimality.Optimality
