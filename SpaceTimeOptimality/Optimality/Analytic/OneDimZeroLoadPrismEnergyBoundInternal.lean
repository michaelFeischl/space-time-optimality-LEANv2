module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimZeroLoadPrismReducedEndpointInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimPrismEndpointEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialEndpointGraphEnergyInternal

/-! Separating the zero-load volume residual into its spatial and temporal derivatives,
and evaluating the signed face contribution with the reduced mesh at the actual endpoint. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem physical_norm {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z]
    (a b : ℝ) (hab : a<b) (F : PolynomialModule ℝ Z) :
    ‖heatPolynomialModule_evalLp_Ioc_internal a b hab F‖^2 =
      ∫ t in a..b, ‖PolynomialModule.eval t F‖^2 := by
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,intervalIntegral.integral_of_le hab.le]
  apply integral_congr_ae
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal F a b hab).coeFn_toLp] with t ht
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun z : Z => ‖z‖^2) ht

private theorem sub_sq {Z : Type*} [SeminormedAddCommGroup Z] (a b : Z) :
    ‖a-b‖^2 ≤ 2*(‖a‖^2+‖b‖^2) := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le a b) 2).trans
  nlinarith only [sq_nonneg (‖a‖-‖b‖)]

variable (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k) (i : Fin Q.time.slabCount)
    (T : {c : SpatialInterval // c ∈ (Q.spatial i).cells})

/-- On a single physical prism the weighted zero-load residual energy is controlled
by cellwise Laplacian and time-derivative energies. The endpoint Laplacian comes
from the unique containing reduced cell. -/
theorem oneDimZeroLoadPrism_weightedResidual_le_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let a := Q.time.cut i.castSucc
    let b := Q.time.cut i.succ
    let C := Q.reducedCellInternal i T
    let h := T.val.right-T.val.left
    let H := C.val.right-C.val.left
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
    let w := oneDimRadauSlabReducedEndpointInternal domain roots tEnd Q p k u i
    let lap := fun t => oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.spatial i) T (PolynomialModule.eval t W)
    let dt := fun t => oneDimCellL2RestrictionInternal (Q.spatial i) T (spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩
      domain.openDomain (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)))
    let lapEnd := oneDimSubcellL2RestrictionInternal C.val T.val ((Q.reducedCellInternal_iff i T C).mp rfl)
      (oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.reducedSpatial i) C w)
    Q.time.weightedEndpointEnergyInternal i k.val (h^2) (H^2)
        (oneDimRadauPrismResidualInternal domain roots tEnd Q p k u i T 0) ≤
      h^2 * (2*((∫ t in a..b, ‖lap t‖^2) + ∫ t in a..b, ‖dt t‖^2)) +
      H^2 * (Q.time.slabLength i / ((k.val:ℝ)+1)^2) * (2*(‖lapEnd‖^2 + ‖dt b‖^2)) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro a b C h H W P w lap dt lapEnd
  let r := oneDimRadauPrismResidualInternal domain roots tEnd Q p k u i T 0
  let E := Q.time.endpointComplementProjection i k.val (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell))
  let c := Q.time.slabLength i / ((k.val:ℝ)+1)^2
  have hab : a < b := Q.time.cut_strictMono i.castSucc_lt_succ
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg _)
  let hs := oneDimZeroLoadPrismResidual_polynomial_internal domain roots tEnd Q p k u i T
  let F := hs.choose
  have hLp : heatPolynomialModule_evalLp_Ioc_internal a b hab F = r := hs.choose_spec.2.1
  have he (t : ℝ) : PolynomialModule.eval t F = lap t - dt t := hs.choose_spec.2.2 t
  have hnorm : ‖r‖^2 = ∫ t in a..b, ‖PolynomialModule.eval t F‖^2 :=
    (congrArg (fun z => ‖z‖^2) hLp.symm).trans (physical_norm a b hab F)
  have hLap : Continuous lap := (oneDimFECellLaplacianContinuousLinearInternal domain roots p _ T).continuous.comp
    (heatTemporalPolynomial_eval_continuous_internal W)
  have hDt : Continuous dt := (oneDimCellL2RestrictionInternal (Q.spatial i) T).continuous.comp
    ((spatialH10ValueContinuousInternal _ _).continuous.comp (heatTemporalPolynomial_eval_continuous_internal _))
  have hint : ‖r‖^2 ≤ 2*((∫ t in a..b, ‖lap t‖^2) + ∫ t in a..b, ‖dt t‖^2) := by
    rw [hnorm]
    have hle := intervalIntegral.integral_mono_on (μ := volume) hab.le
      ((heatTemporalPolynomial_eval_continuous_internal F).norm.pow 2 |>.intervalIntegrable ..)
      ((continuous_const.mul ((hLap.norm.pow 2).add (hDt.norm.pow 2))).intervalIntegrable (μ := volume) a b)
      (fun t _ => show ‖PolynomialModule.eval t F‖^2 ≤ 2*(‖lap t‖^2+‖dt t‖^2) by rw [he]; exact sub_sq _ _)
    change (∫ t in a..b, ‖PolynomialModule.eval t F‖^2) ≤ ∫ t in a..b, 2*(‖lap t‖^2 + ‖dt t‖^2) at hle
    have hadd := intervalIntegral.integral_add (f := fun t => ‖lap t‖^2) (g := fun t => ‖dt t‖^2)
      ((hLap.norm.pow 2).intervalIntegrable (μ := volume) a b) ((hDt.norm.pow 2).intervalIntegrable (μ := volume) a b)
    rw [intervalIntegral.integral_const_mul,hadd] at hle
    exact hle
  have hend : ‖E r‖^2 = c*‖lap b-dt b‖^2 :=
    oneDimZeroLoadPrismResidual_endpoint_energy_internal domain roots tEnd Q p k u i T
  have hRed : lap b = lapEnd := oneDimRadauPrism_endpointLaplacian_eq_reduced_internal domain roots tEnd Q p k u i T
  have hH : H^2-h^2 ≤ H^2 := sub_le_self _ (sq_nonneg _)
  change h^2*‖r‖^2 + (H^2-h^2)*‖E r‖^2 ≤ _
  apply add_le_add (mul_le_mul_of_nonneg_left hint (sq_nonneg _))
  calc
    _ ≤ H^2*‖E r‖^2 := mul_le_mul_of_nonneg_right hH (sq_nonneg _)
    _ = H^2*c*‖lapEnd-dt b‖^2 := by rw [hend,hRed,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sub_sq _ _) (mul_nonneg (sq_nonneg _) hc)

/-- Exact face energy with the signed fine jump in the slab integral and the reduced
jump at its physical right cut. The latter vanishes on a face inside a reduced cell. -/
theorem oneDimZeroLoadPrism_weightedFace_eq_internal
    (x : {y : ℝ // y ∈ (Q.spatial i).interiorFaceCoordinates}) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI := Classical.propDecidable
    let a := Q.time.cut i.castSucc
    let b := Q.time.cut i.succ
    let C := Q.reducedCellInternal i T
    let h := T.val.right-T.val.left
    let H := C.val.right-C.val.left
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let w := oneDimRadauSlabReducedEndpointInternal domain roots tEnd Q p k u i
    let jump := oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.spatial i) x
    let jumpEnd := if hx : x.val ∈ (Q.reducedSpatial i).interiorFaceCoordinates then
      oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.reducedSpatial i) ⟨x.val,hx⟩ w else 0
    Q.time.weightedEndpointEnergyInternal i k.val h H (oneDimRadauFaceJumpOnSlabInternal domain roots tEnd Q p k u i x) =
      h * (∫ t in a..b, ‖jump (PolynomialModule.eval t W)‖^2) +
      (H-h) * (Q.time.slabLength i / ((k.val:ℝ)+1)^2) * ‖jumpEnd‖^2 := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro a b C h H W w jump jumpEnd
  let J := oneDimRadauFaceJumpOnSlabInternal domain roots tEnd Q p k u i x
  let E := Q.time.endpointComplementProjection i k.val ℝ
  let c := Q.time.slabLength i / ((k.val:ℝ)+1)^2
  have hab : a < b := Q.time.cut_strictMono i.castSucc_lt_succ
  let hs := oneDimRadauFaceJump_polynomial_internal domain roots tEnd Q p k u i x
  let F := hs.choose
  have hLp : heatPolynomialModule_evalLp_Ioc_internal a b hab F = J := hs.choose_spec.2.1
  have he (t : ℝ) : PolynomialModule.eval t F = jump (PolynomialModule.eval t W) := hs.choose_spec.2.2 t
  have hnorm : ‖J‖^2 = ∫ t in a..b, ‖PolynomialModule.eval t F‖^2 :=
    (congrArg (fun z => ‖z‖^2) hLp.symm).trans (physical_norm a b hab F)
  have hend : ‖E J‖^2 = c*‖jump (PolynomialModule.eval b W)‖^2 :=
    oneDimRadauFaceJump_endpoint_energy_internal domain roots tEnd Q p k u i x
  have hRed : jump (PolynomialModule.eval b W) = jumpEnd :=
    oneDimRadauPrism_endpointJump_eq_reduced_internal domain roots tEnd Q p k u i x
  change h*‖J‖^2+(H-h)*‖E J‖^2 = _
  simp only [hnorm,he,hend,hRed,mul_assoc,c]

/-- The actual nonnegative squared spatial indicator on one fine prism is bounded
by its fine and reduced physical fields with all eligible incident faces counted. -/
theorem oneDimZeroLoadPrism_spatialIndicator_le_physical_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI := Classical.propDecidable
    let a := Q.time.cut i.castSucc
    let b := Q.time.cut i.succ
    let C := Q.reducedCellInternal i T
    let h := T.val.right-T.val.left
    let H := C.val.right-C.val.left
    let c := Q.time.slabLength i / ((k.val:ℝ)+1)^2
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
    let w := oneDimRadauSlabReducedEndpointInternal domain roots tEnd Q p k u i
    let lap := fun t => oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.spatial i) T (PolynomialModule.eval t W)
    let dt := fun t => oneDimCellL2RestrictionInternal (Q.spatial i) T (spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩
      domain.openDomain (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)))
    let lapEnd := oneDimSubcellL2RestrictionInternal C.val T.val ((Q.reducedCellInternal_iff i T C).mp rfl)
      (oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.reducedSpatial i) C w)
    let X := (Q.spatial i).cellInteriorFaceCoordinates T
    let face := fun x : X => (⟨x.val,((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots _ T x.val).mp x.property).1⟩ :
      {y : ℝ // y ∈ (Q.spatial i).interiorFaceCoordinates})
    let jump := fun (x : X) t => oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.spatial i) (face x) (PolynomialModule.eval t W)
    let jumpEnd := fun x : X => if hx : x.val ∈ (Q.reducedSpatial i).interiorFaceCoordinates then
      oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.reducedSpatial i) ⟨x.val,hx⟩ w else 0
    (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd Q p k u i T 0).val ≤
      (h^2 * (2*((∫ t in a..b, ‖lap t‖^2) + ∫ t in a..b, ‖dt t‖^2)) +
       H^2 * c * (2*(‖lapEnd‖^2 + ‖dt b‖^2))) +
      ∑ x : X, (h*(∫ t in a..b, ‖jump x t‖^2) + (H-h)*c*‖jumpEnd x‖^2) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro a b C h H c W P w lap dt lapEnd X face jump jumpEnd
  apply le_trans (oneDimRadauSpatialIndicatorSq_eq_weighted_internal Q p k u i T 0).le
  apply add_le_add (oneDimZeroLoadPrism_weightedResidual_le_internal domain roots tEnd Q p k u i T)
  exact Finset.sum_le_sum (fun x _ => (oneDimZeroLoadPrism_weightedFace_eq_internal domain roots tEnd Q p k u i T (face x)).le)

end SpaceTimeOptimality.Optimality
