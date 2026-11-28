module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPrismSeparatedMassInternal

/-! Whole-slab spatial perturbation reduced to the physical spatial inverse
mass of the active and outgoing FE functions, and the true H derivative. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {tEnd : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots tEnd) {Cgrad : {c : ℝ // 1≤c}} {CrCFL : {c : ℝ // 0<c}}
    (hA : Q.IsAdmissible Cgrad CrCFL) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k) (i : Fin Q.time.slabCount)

include hA

open Classical in
/-- Every actual zero-load spatial prism indicator of a slab is included in
the bound. Neither the initial mesh nor either spatial mesh must be graded
for this reduction to spatial inverse masses. -/
theorem oneDimRadauSlab_spatialSq_le_separated_internal :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u i
    let v := oneDimRadauSlabReducedEndpointInternal domain roots tEnd Q p k u i
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
    let D := fun t => spatialH10ValueContinuousInternal ⟨1,by decide⟩ domain.openDomain (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P))
    let a := Q.time.cut i.castSucc
    let b := Q.time.cut i.succ
    let len := Q.time.slabLength i
    (∑ T : (Q.spatial i).cells.toFinset, (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd Q p k u i ⟨T.val,List.mem_toFinset.mp T.property⟩ 0).val) ≤
      2*((∫ t in a..b, oneDimFEInverseMassInternal p (Q.spatial i) (PolynomialModule.eval t W)) +
        len/((k.val:ℝ)+1)^2 * oneDimFEInverseMassInternal p (Q.reducedSpatial i) v +
        2*CrCFL.val*len*(∫ t in a..b, ‖D t‖^2)) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro W v P D a b len
  let F := fun t => PolynomialModule.eval t W
  let c := len/((k.val:ℝ)+1)^2
  let cell := fun T : (Q.spatial i).cells.toFinset => (⟨T.val,List.mem_toFinset.mp T.property⟩ : {z // z ∈ (Q.spatial i).cells})
  let S := fun T => ∫ t in a..b, oneDimFEInverseCellMassInternal p (Q.spatial i) (F t) (cell T)
  let R := fun T => oneDimReducedInverseCellMassInternal Q i p v (cell T)
  let H := fun T => oneDimRadauCellTimeDerivativeMassInternal Q p k u i (cell T)
  have h (T : (Q.spatial i).cells.toFinset) :=
    oneDimRadauPrism_spatialSq_le_separated_internal Q p k u i (cell T)
  have hs := Finset.sum_le_sum (s := Finset.univ) fun T _ => h T
  change _ ≤ ∑ T, 2*(S T+c*R T+H T) at hs
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hs
  have hm : (∑ T, S T) = ∫ t in a..b, oneDimFEInverseMassInternal p (Q.spatial i) (F t) :=
    oneDimFEInverseMass_integral_internal p (Q.spatial i) a b F (heatTemporalPolynomial_eval_continuous_internal W)
  have hr := oneDimReducedInverseCellMass_sum_le_internal Q i p v
  have hd := oneDimRadauTrial_cellDerivativeWeights_le_slab_internal Q hA p k u i
  have hc : 0 ≤ c := div_nonneg (Q.time.slabLength_pos i).le (sq_nonneg _)
  exact hs.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hm.le (mul_le_mul_of_nonneg_left hr hc)) hd) (by norm_num))

end SpaceTimeOptimality.Optimality
