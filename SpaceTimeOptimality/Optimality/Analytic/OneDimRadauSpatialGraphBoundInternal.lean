module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauGlobalSeparatedMassInternal

/-! Transfer inverse estimates from actual active and reduced spatial meshes
to the weak-time graph norm of the full interval solution-change trial. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {tEnd : {t : ℝ // 0<t}}
    (Q : OneDimSpaceTimeMesh domain roots tEnd) {Cgrad : {c : ℝ // 1≤c}} {CrCFL : {c : ℝ // 0<c}}
    (hA : Q.IsAdmissible Cgrad CrCFL) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})

include hA

/-- A common spatial inverse estimate on the finitely many actual slab and
outgoing meshes gives the perturbation estimate for every trial on Q. -/
theorem oneDimRadauTrial_spatialSq_le_graph_of_inverseMass_internal
    (K : ℝ) (hK : 0≤K)
    (hf : letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
      ∀ i (v : oneDimConformingFESpaceSubmodule domain roots p (Q.spatial i)), oneDimFEInverseMassInternal p (Q.spatial i) v ≤ K*‖v.val‖^2)
    (hr : letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
      ∀ i (v : oneDimConformingFESpaceSubmodule domain roots p (Q.reducedSpatial i)), oneDimFEInverseMassInternal p (Q.reducedSpatial i) v ≤ K*‖v.val‖^2)
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let x := oneDimRadauTrialAmbientX_internal domain roots tEnd Q p k u
    (∑ q : Q.PrismTag, oneDimRadauPrismTagSqInternal Q p k u 0 q) ≤
      2*(2*K+CrCFL.val*max 1 (heatTemporalInverseSquaredConstantInternal k.val))*
        heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd x := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro x
  let E := heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd x
  let P := fun i => (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
  let W := oneDimRadauSlabFEPolynomialInternal domain roots tEnd Q p k u
  let F := fun i t => PolynomialModule.eval t (W i)
  let A := fun i t => PolynomialModule.eval t (P i)
  let v := oneDimRadauSlabReducedEndpointInternal domain roots tEnd Q p k u
  let a := fun i : Fin Q.time.slabCount => Q.time.cut i.castSucc
  let b := fun i : Fin Q.time.slabCount => Q.time.cut i.succ
  let c := fun i => Q.time.slabLength i/((k.val:ℝ)+1)^2
  have hF (i t) : (F i t).val=A i t := (oneDimRadauSlabFEPolynomial_spec_internal domain roots tEnd Q p k u i).2 t
  have hv (i) : (v i).val=A i (b i) := hF i (b i)
  have hfcont (i) : Continuous (fun t => oneDimFEInverseMassInternal p (Q.spatial i) (F i t)) := by
    apply continuous_finsetSum
    intro T _
    exact (oneDimFEInverseCellMass_continuous_internal p (Q.spatial i) _).comp (heatTemporalPolynomial_eval_continuous_internal _)
  have hl (i) : (∫ t in a i..b i, oneDimFEInverseMassInternal p (Q.spatial i) (F i t)) ≤
      K*(∫ t in a i..b i, ‖A i t‖^2) := by
    rw [← intervalIntegral.integral_const_mul]
    apply intervalIntegral.integral_mono_on (Q.time.cut_strictMono i.castSucc_lt_succ).le ((hfcont i).intervalIntegrable ..)
      ((continuous_const.mul ((heatTemporalPolynomial_eval_continuous_internal (P i)).norm.pow 2)).intervalIntegrable ..)
    intro t _
    exact (hf i _).trans_eq (congrArg (fun z => K*‖z‖^2) (hF i t))
  have hvol : (∑ i, ∫ t in a i..b i, ‖A i t‖^2) ≤ E := by
    dsimp only [E,x]
    rw [oneDimRadauTrialAmbientX_energy_eq_internal]
    apply (le_add_of_nonneg_left (Finset.sum_nonneg (fun (i : Fin Q.time.slabCount) _ => intervalIntegral.integral_nonneg
      (Q.time.cut_strictMono i.castSucc_lt_succ).le (fun _ _ => sq_nonneg _)))).trans
    exact le_add_of_nonneg_right (sq_nonneg _)
  have hactive := Finset.sum_le_sum (s := Finset.univ) (fun i _ => hl i)
  rw [← Finset.mul_sum] at hactive
  have hred (i) : c i*oneDimFEInverseMassInternal p (Q.reducedSpatial i) (v i) ≤ K*(c i*‖A i (b i)‖^2) := by
    calc
      _ ≤ c i*(K*‖(v i).val‖^2) := mul_le_mul_of_nonneg_left (hr i _) (div_nonneg (Q.time.slabLength_pos i).le (sq_nonneg _))
      _ = _ := by rw [hv]; ring
  have hend := Finset.sum_le_sum (s := Finset.univ) fun i _ => hred i
  rw [← Finset.mul_sum] at hend
  have hEndX : (∑ i, c i*‖A i (b i)‖^2) ≤ E := oneDimRadauTrial_weightedEndpointSpatial_le_ambientX_internal domain roots tEnd Q p k u
  have hboth := add_le_add (hactive.trans (mul_le_mul_of_nonneg_left hvol hK)) (hend.trans (mul_le_mul_of_nonneg_left hEndX hK))
  apply (oneDimRadauTrial_spatialSq_le_separated_graph_internal Q hA p k u).trans
  exact (mul_le_mul_of_nonneg_left (add_le_add hboth le_rfl) (by norm_num : (0:ℝ)≤2)).trans_eq (by ring)

end SpaceTimeOptimality.Optimality
