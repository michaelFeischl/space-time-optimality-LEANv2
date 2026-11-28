module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialAdjointInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectLoadOnSlabProjectionInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ValueContinuous

/-! Physical adjoint identities for the unbroken polynomial Radau test,
including the actual projected H-valued datum used by the solver. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E Z H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private theorem spatial_image_eval_mem (L : E →L[ℝ] H) (k : ℕ) (a b : ℝ) (hab : a<b)
    (F : PolynomialModule ℝ E) (hF : ∀ n, k<n → F.coeff n=0) :
    L.compLp ((heatTemporalPolynomial_eval_memLp_internal F a b).toLp (fun t => PolynomialModule.eval t F)) ∈
    heatHilbertSlabPolynomialClosedSubmodule_internal k a b hab := by
  let c : Fin (k+1) → E := fun n => F.coeff n.val
  have hpoly : heatTemporalPolynomial_ofCoeffs k c=F := by
    apply PolynomialModule.ext
    ext n
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    by_cases hn : n<k+1
    · rw [dif_pos hn]
    · rw [dif_neg hn,hF n (by omega)]
  have hclass : heatHilbertSlabPolynomialEvalLp_internal k a b c =
      (heatTemporalPolynomial_eval_memLp_internal F a b).toLp (fun t => PolynomialModule.eval t F) := by
    apply Lp.ext
    exact (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs k c) a b).coeFn_toLp.trans
      (Filter.EventuallyEq.trans (Filter.Eventually.of_forall (fun t => congrArg (PolynomialModule.eval t) hpoly))
        (heatTemporalPolynomial_eval_memLp_internal F a b).coeFn_toLp.symm)
  rw [← hclass,heatHilbertSlabPolynomialEvalLp_compLp_internal]
  exact ⟨_,rfl⟩

/-- The polynomial adjoint transfers a degree-k trial from the interpolated
left side to its exact physical L² pairing. Independent fiber maps allow
simultaneous application to the pivot, spatial gradient and dual terms. -/
theorem TimePartition.radauPolynomialAdjoint_pairing_internal (L : E →L[ℝ] H) (K : Z →L[ℝ] H)
    (F : PolynomialModule ℝ E) (ψ : PolynomialModule ℝ Z)
    (hF : ∀ n, j+2<n → F.coeff n=0) (hψ : ∀ n, j+1<n → ψ.coeff n=0) :
    let a := P.cut i.castSucc
    let b := P.cut i.succ
    let G := (P.radauInterpolantPolynomialInternal i j F).val
    (∫ t in a..b, inner ℝ (L (PolynomialModule.eval t G)) (K (PolynomialModule.eval t ψ))) =
      inner ℝ (L.compLp ((heatTemporalPolynomial_eval_memLp_internal F a b).toLp (fun t => PolynomialModule.eval t F)))
        (K.compLp (P.radauPolynomialAdjointInternal i j ψ)) := by
  intro a b G
  have hab : a<b := P.cut_strictMono i.castSucc_lt_succ
  have ha : MemLp (P.radauAdjointLocalInternal i j ψ) 2 (volume.restrict (Ioo a b)) := by
    rw [heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P i]
    exact P.radauAdjointLocal_memLp_internal i j ψ
  let A := ha.toLp (P.radauAdjointLocalInternal i j ψ)
  let C := (heatTemporalPolynomial_eval_memLp_internal F a b).toLp (fun t => PolynomialModule.eval t F)
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E:=H) (j+2) a b hab
  have hproj : S.starProjection (K.compLp A) = K.compLp (P.radauPolynomialAdjointInternal i j ψ) :=
    heatHilbertSlabPolynomialProjection_compLp_internal K (j+2) a b hab A
  have hmem : L.compLp C ∈ S := spatial_image_eval_mem L (j+2) a b hab F hF
  rw [P.radauAdjointLocal_integral_internal i j L K F ψ hF hψ,← hproj,← S.inner_starProjection_left_eq_right,
    S.starProjection_eq_self_iff.mpr hmem,L2.inner_def,intervalIntegral.integral_of_le hab.le,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [L.coeFn_compLp C,K.coeFn_compLp A,(heatTemporalPolynomial_eval_memLp_internal F a b).coeFn_toLp,
    ha.coeFn_toLp] with t ht hs hc ha'
  change inner ℝ (L (PolynomialModule.eval t F)) (K (P.radauAdjointLocalInternal i j ψ t)) =
    inner ℝ (L.compLp C t) (K.compLp A t)
  rw [ht,hs,show C t=PolynomialModule.eval t F from hc,show A t=_ from ha']

/-- The actual solver right-hand side RΠᵏf against the ordinary spatial
H¹₀ test is exactly f against its polynomial adjoint. -/
theorem TimePartition.radauPolynomialAdjoint_modelLoad_internal
    (n : {d : ℕ // 0<d}) (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (ψ : PolynomialModule ℝ (SpatialH10 n Ω)) (hψ : ∀ m, j+1<m → ψ.coeff m=0) :
    let a := P.cut i.castSucc
    let b := P.cut i.succ
    let F := heatTemporalProjectLoadOnSlab n Ω T P (j+2) f i
    let G := (P.radauInterpolantPolynomialInternal i j F.val).val
    (∫ t in a..b, inner ℝ (PolynomialModule.eval t G) (PolynomialModule.eval t ψ).value.val) =
      inner ℝ (heatRestrictLoadToSlab n Ω T P f i)
        ((spatialH10ValueContinuousInternal n Ω).compLp (P.radauPolynomialAdjointInternal i j ψ)) := by
  let : InnerProductSpace ℝ (SpatialL2 n Ω) := by unfold SpatialL2; infer_instance
  let : CompleteSpace (SpatialL2 n Ω) := by unfold SpatialL2; infer_instance
  intro a b F G
  let K := spatialH10ValueContinuousInternal n Ω
  have h := P.radauPolynomialAdjoint_pairing_internal i j (ContinuousLinearMap.id ℝ (SpatialL2 n Ω)) K F.val ψ F.property hψ
  have hid : (ContinuousLinearMap.id ℝ (SpatialL2 n Ω)).compLp (F.evalLp a b) = F.evalLp a b := by
    apply Lp.ext
    exact (ContinuousLinearMap.id ℝ (SpatialL2 n Ω)).coeFn_compLp _
  change _ = inner ℝ ((ContinuousLinearMap.id ℝ (SpatialL2 n Ω)).compLp (F.evalLp a b)) _ at h
  rw [hid] at h
  apply h.trans
  have hp : F.evalLp a b = heatHilbertSlabPolynomialProjection_internal (j+2) a b
      (P.cut_strictMono i.castSucc_lt_succ) (heatRestrictLoadToSlab n Ω T P f i) :=
    heatTemporalProjectLoadOnSlab_evalLp_eq_projection_internal n Ω T P (j+2) f i
  rw [hp]
  exact P.radauPolynomialAdjoint_projected_load_internal i j K ψ _

end SpaceTimeOptimality.Optimality
