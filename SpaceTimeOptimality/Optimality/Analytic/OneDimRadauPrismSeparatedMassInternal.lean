module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimReducedInverseMassInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimZeroLoadPrismEnergyBoundInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCellDerivativeWeightsInternal

/-! Separate the three contributions of a true zero-load spatial indicator:
the spatial slice on the active mesh, its reduced endpoint, and the physical
time derivative measured with the two source mesh weights. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {tEnd : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots tEnd) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k)
    (i : Fin Q.time.slabCount) (T : {z : SpatialInterval // z ∈ (Q.spatial i).cells})

/-- Energy of the actual outgoing slab derivative in the physical fine cell
with both the fine-volume and reduced-endpoint multipliers. -/
noncomputable def oneDimRadauCellTimeDerivativeMassInternal : ℝ := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let C := Q.reducedCellInternal i T
  let h := T.val.right-T.val.left
  let H := C.val.right-C.val.left
  let c := Q.time.slabLength i/((k.val:ℝ)+1)^2
  let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
  let D := heatPolynomialModuleDerivativeInternal P
  let dt := fun t => oneDimCellL2RestrictionInternal (Q.spatial i) T (spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (PolynomialModule.eval t D))
  exact h^2*(∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, ‖dt t‖^2)+H^2*c*‖dt (Q.time.cut i.succ)‖^2

/-- The source zero-load spatial indicator of one physical prism decomposes
into the actual active and reduced inverse masses and the time-derivative contribution. -/
theorem oneDimRadauPrism_spatialSq_le_separated_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let v := oneDimRadauSlabReducedEndpointInternal domain roots tEnd Q p k u i
    (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd Q p k u i T 0).val ≤
      2*((∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, oneDimFEInverseCellMassInternal p (Q.spatial i) (PolynomialModule.eval t W) T) +
        Q.time.slabLength i/((k.val:ℝ)+1)^2*oneDimReducedInverseCellMassInternal Q i p v T +
        oneDimRadauCellTimeDerivativeMassInternal Q p k u i T) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  letI := Classical.propDecidable
  intro W v
  let a := Q.time.cut i.castSucc
  let b := Q.time.cut i.succ
  let c := Q.time.slabLength i/((k.val:ℝ)+1)^2
  let F := fun t => PolynomialModule.eval t W
  let C := Q.reducedCellInternal i T
  let h := T.val.right-T.val.left
  let H := C.val.right-C.val.left
  let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
  let dt := fun t => oneDimCellL2RestrictionInternal (Q.spatial i) T (spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)))
  let L := fun t => oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.spatial i) T (F t)
  let l := oneDimSubcellL2RestrictionInternal C.val T.val ((Q.reducedCellInternal_iff i T C).mp rfl)
    (oneDimFECellLaplacianContinuousLinearInternal domain roots p (Q.reducedSpatial i) C v)
  let X := (Q.spatial i).cellInteriorFaceCoordinates T
  let J := fun (x : X) t => oneDimFECoordinateJumpInternal p (Q.spatial i) (F t) x.val
  let K := fun (x : X) => oneDimFECoordinateJumpInternal p (Q.reducedSpatial i) v x.val
  let Ksrc (x : X) := if hx : x.val ∈ (Q.reducedSpatial i).interiorFaceCoordinates then
    oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.reducedSpatial i) ⟨x.val,hx⟩ v else 0
  have hk (x : X) : Ksrc x = K x := by
    by_cases hx : x.val ∈ (Q.reducedSpatial i).interiorFaceCoordinates <;> simp [Ksrc,K,oneDimFECoordinateJumpInternal,hx]
  let face (x : X) := (⟨x.val,((oneDimCellInteriorFaceCoordinates_iff_global_internal domain roots _ T x.val).mp x.property).1⟩ : (Q.spatial i).interiorFaceCoordinates)
  have hj (x : X) (t : ℝ) : oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.spatial i) (face x) (F t) = J x t := by
    have hx : x.val ∈ (Q.spatial i).interiorFaceCoordinates := (face x).property
    simp only [J,oneDimFECoordinateJumpInternal,dite_eq_left hx,face]
  have hF : Continuous F := heatTemporalPolynomial_eval_continuous_internal _
  have hf := oneDimFEInverseCellMass_integral_formula_internal p (Q.spatial i) T a b F hF
  have hs := oneDimZeroLoadPrism_spatialIndicator_le_physical_internal domain roots tEnd Q p k u i T
  change _ ≤ (h^2*(2*((∫ t in a..b, ‖L t‖^2)+∫ t in a..b, ‖dt t‖^2)) + H^2*c*(2*(‖l‖^2+‖dt b‖^2))) +
    ∑ x : X, (h*(∫ t in a..b, ‖oneDimFEFaceJumpContinuousLinearInternal domain roots p (Q.spatial i) (face x) (F t)‖^2) +
      (H-h)*c*‖Ksrc x‖^2) at hs
  simp_rw [hj,hk,Real.norm_eq_abs,sq_abs] at hs
  have hpos := sub_nonneg.mpr T.val.left_lt_right.le
  have hH := sub_nonneg.mpr C.val.left_lt_right.le
  have hc : 0 ≤ c := div_nonneg (Q.time.slabLength_pos i).le (sq_nonneg _)
  have hpair (x : X) :
      h*(∫ t in a..b, (J x t)^2)+(H-h)*c*(K x)^2 ≤
      2*(h*(∫ t in a..b, (J x t)^2))+2*c*(H*(K x)^2) := by
    have ht : 0 ≤ h*(∫ t in a..b, (J x t)^2) := mul_nonneg hpos
      (intervalIntegral.integral_nonneg (Q.time.cut_strictMono i.castSucc_lt_succ).le fun _ _ => sq_nonneg _)
    have hl := mul_nonneg hpos (mul_nonneg hc (sq_nonneg (K x)))
    have hr := mul_nonneg hH (mul_nonneg hc (sq_nonneg (K x)))
    linarith only [ht,hl,hr]
  have hz := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpair x
  conv_rhs at hz => rw [Finset.sum_add_distrib,← Finset.mul_sum (a := 2),← Finset.mul_sum (a := 2*c)]
  apply hs.trans
  rw [hf]
  change _ ≤ 2*((h^2*(∫ t in a..b, ‖L t‖^2)+∑ x : X, h*(∫ t in a..b, (J x t)^2)) +
    c*(H^2*‖l‖^2+∑ x : X, H*(K x)^2) + (h^2*(∫ t in a..b, ‖dt t‖^2)+H^2*c*‖dt b‖^2))
  linarith only [hz]

end SpaceTimeOptimality.Optimality
