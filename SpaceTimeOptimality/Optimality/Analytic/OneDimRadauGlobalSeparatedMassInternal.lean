module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabSeparatedMassInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPrismParentSumsInternal

/-! Sum the separated spatial estimate on every actual prism of the
space-time mesh, with the temporal derivative controlled in ambient X. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {tEnd : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots tEnd)

open Classical in
/-- Exact reindexing from the source prism tags to the distinct physical
leaves of each slab. The finite leaf list has no repetitions. -/
theorem OneDimSpaceTimeMesh.sum_prismTags_eq_cellSum_internal
    (G : (i : Fin Q.time.slabCount) → {z : SpatialInterval // z ∈ (Q.spatial i).cells} → ℝ) :
    (∑ q : Q.PrismTag, G q.1 (Q.cellAtPrismTagInternal q)) =
      ∑ i, ∑ T : (Q.spatial i).cells.toFinset, G i ⟨T.val,List.mem_toFinset.mp T.property⟩ := by
  classical
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro i _
  let l := (Q.spatial i).cells
  let E : Fin l.length ≃ ↥l.toFinset :=
    (List.Nodup.getEquiv l (Q.spatial i).cells_nodup).trans (Equiv.subtypeEquivRight (fun _ => List.mem_toFinset.symm))
  exact Fintype.sum_equiv E _ _ fun _ => rfl

open Classical in
/-- The physical zero-load spatial remainder on an arbitrary admissible mesh.
All derivative charges, including outgoing values, are bounded in the actual
ambient norm. Only the spatial slice masses remain to be estimated. -/
theorem oneDimRadauTrial_spatialSq_le_separated_graph_internal
    {Cgrad : {c : ℝ // 1≤c}} {CrCFL : {c : ℝ // 0<c}} (hA : Q.IsAdmissible Cgrad CrCFL)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u
    let v := oneDimRadauSlabReducedEndpointInternal domain roots tEnd Q p k u
    let x := oneDimRadauTrialAmbientX_internal domain roots tEnd Q p k u
    (∑ q : Q.PrismTag, oneDimRadauPrismTagSqInternal Q p k u 0 q) ≤
      2*((∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, oneDimFEInverseMassInternal p (Q.spatial i) (PolynomialModule.eval t (W i))) +
        (∑ i, Q.time.slabLength i/((k.val:ℝ)+1)^2 * oneDimFEInverseMassInternal p (Q.reducedSpatial i) (v i)) +
        CrCFL.val * max 1 (heatTemporalInverseSquaredConstantInternal k.val) *
          heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd x) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro W v x
  let S := fun i => ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
    oneDimFEInverseMassInternal p (Q.spatial i) (PolynomialModule.eval t (W i))
  let R := fun i => Q.time.slabLength i/((k.val:ℝ)+1)^2 * oneDimFEInverseMassInternal p (Q.reducedSpatial i) (v i)
  let P := fun i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
  let D := fun i t => spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)))
  let H := fun i => Q.time.slabLength i*(∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, ‖D i t‖^2)
  let G := fun i T => (oneDimRadauSpatialIndicatorSqInternal domain roots tEnd Q p k u i T 0).val
  have h (i : Fin Q.time.slabCount) :
      (∑ T : (Q.spatial i).cells.toFinset, G i ⟨T.val,List.mem_toFinset.mp T.property⟩) ≤
        2*(S i+R i+(2*CrCFL.val)*H i) := by
    apply (oneDimRadauSlab_spatialSq_le_separated_internal Q hA p k u i).trans_eq
    dsimp only [S,R,H,D,P]
    ring
  have hs := Finset.sum_le_sum (s := Finset.univ) fun i _ => h i
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hs
  let E := heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd x
  let C := max 1 (heatTemporalInverseSquaredConstantInternal k.val)
  have hd : (∑ i, H i) ≤ C/2*E := oneDimRadauTrial_weightedHDerivative_le_ambientX_internal domain roots tEnd Q p k u
  have hlast : (2*CrCFL.val)*(∑ i,H i) ≤ CrCFL.val*C*E :=
    (mul_le_mul_of_nonneg_left hd (mul_nonneg (by norm_num) CrCFL.property.le)).trans_eq (by ring)
  exact ((Q.sum_prismTags_eq_cellSum_internal G).le.trans hs).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hlast) (by norm_num))

end SpaceTimeOptimality.Optimality
