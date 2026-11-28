module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestSpatialEnergyPartitionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedCellGeometryInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIsAdmissibleAnchor
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellVolume
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialEndpointGraphEnergyInternal

/-! Reverse-CFL control of the fine-volume and reduced-endpoint weights on
the actual physical time derivative, summed over the leaves of every slab. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (Q : OneDimSpaceTimeMesh domain roots tEnd) {Cgrad : {c : ℝ // 1 ≤ c}} {CrCFL : {c : ℝ // 0 < c}}
    (hA : Q.IsAdmissible Cgrad CrCFL)

include hA

open Classical in
/-- Both physical cell sizes are bounded by the same slab reverse-CFL
factor, and cellwise restriction accounts for the full spatial H norm. -/
theorem oneDimRadau_cellWeights_le_slab_internal (i : Fin Q.time.slabCount)
    (f : SpatialL2 ⟨1,by decide⟩ domain.openDomain) :
    let cell := fun T : (Q.spatial i).cells.toFinset => (⟨T.val,List.mem_toFinset.mp T.property⟩ : {c // c ∈ (Q.spatial i).cells})
    let H := fun T => (Q.reducedCellInternal i (cell T)).val
    let r := fun T => ‖oneDimCellL2RestrictionInternal (Q.spatial i) (cell T) f‖^2
    (∑ T, (T.val.right-T.val.left)^2*r T) ≤ CrCFL.val*Q.time.slabLength i*‖f‖^2 ∧
    (∑ T, ((H T).right-(H T).left)^2*r T) ≤ CrCFL.val*Q.time.slabLength i*‖f‖^2 := by
  classical
  intro cell H r
  have h (T) : ((H T).right-(H T).left)^2 ≤ CrCFL.val*Q.time.slabLength i := by
    simpa only [SpatialInterval.oneDimClosedCell_diam] using hA.2 i _ (Q.reducedCellInternal i (cell T)).property
  have hf (T : (Q.spatial i).cells.toFinset) : (T.val.right-T.val.left)^2 ≤ CrCFL.val*Q.time.slabLength i :=
    (pow_le_pow_left₀ (sub_nonneg.mpr T.val.left_lt_right.le) (Q.length_le_reducedCellInternal i (cell T)) 2).trans (h T)
  have L (s : (Q.spatial i).cells.toFinset → ℝ) (hs : ∀ T, s T ≤ CrCFL.val*Q.time.slabLength i) :
      (∑ T, s T*r T) ≤ CrCFL.val*Q.time.slabLength i*‖f‖^2 := by
    rw [← (Q.spatial i).sum_cell_restriction_sq_internal f,Finset.mul_sum]
    exact Finset.sum_le_sum fun T _ => mul_le_mul_of_nonneg_right (hs T) (sq_nonneg _)
  exact ⟨L _ hf,L _ h⟩

open Classical in
/-- The source zero-load volume perturbation uses one fine-weighted squared
H derivative inside the slab and one reduced-weighted outgoing H derivative.
Their combined charge is at most twice the reverse-CFL constant times the
slab length times the true H derivative integral. -/
theorem oneDimRadauTrial_cellDerivativeWeights_le_slab_internal
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd Q p k) (i : Fin Q.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let a := Q.time.cut i.castSucc
    let b := Q.time.cut i.succ
    let len := Q.time.slabLength i
    let c := len/((k.val:ℝ)+1)^2
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots tEnd Q p k u i).choose
    let dt := fun t => spatialH10ValueContinuousInternal ⟨1,by decide⟩ domain.openDomain (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P))
    let cell := fun T : (Q.spatial i).cells.toFinset => (⟨T.val,List.mem_toFinset.mp T.property⟩ : {z // z ∈ (Q.spatial i).cells})
    let H := fun T => (Q.reducedCellInternal i (cell T)).val
    let r := fun T t => ‖oneDimCellL2RestrictionInternal (Q.spatial i) (cell T) (dt t)‖^2
    (∑ T, ((T.val.right-T.val.left)^2*(∫ t in a..b, r T t) + ((H T).right-(H T).left)^2*c*r T b)) ≤
      2*CrCFL.val*len*(∫ t in a..b, ‖dt t‖^2) := by
  classical
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro a b len c P dt cell H r
  let w := fun T : (Q.spatial i).cells.toFinset => (T.val.right-T.val.left)^2
  let v := fun T => ((H T).right-(H T).left)^2
  have hab : a < b := Q.time.cut_strictMono i.castSucc_lt_succ
  have hc : 0 ≤ c := div_nonneg (sub_nonneg.mpr hab.le) (sq_nonneg _)
  have hdt : Continuous dt := (spatialH10ValueContinuousInternal _ _).continuous.comp (heatTemporalPolynomial_eval_continuous_internal _)
  have hr (T) : Continuous (r T) := ((oneDimCellL2RestrictionInternal (Q.spatial i) (cell T)).continuous.comp hdt).norm.pow 2
  have hsum : Continuous (fun t => ∑ T, w T*r T t) := by fun_prop (disch := assumption)
  have hind (t) := oneDimRadau_cellWeights_le_slab_internal Q hA i (dt t)
  have hInt := intervalIntegral.integral_mono_on (μ := volume) hab.le (hsum.intervalIntegrable ..)
    ((continuous_const.mul (hdt.norm.pow 2)).intervalIntegrable (μ := volume) a b)
    (fun t _ => (hind t).1)
  change (∫ t in a..b, ∑ T, w T*r T t) ≤ ∫ t in a..b, (CrCFL.val*len)*‖dt t‖^2 at hInt
  rw [intervalIntegral.integral_finsetSum (s := Finset.univ) (f := fun T t => w T*r T t)
    (fun T _ => (continuous_const.mul (hr T)).intervalIntegrable ..)] at hInt
  simp_rw [intervalIntegral.integral_const_mul] at hInt
  have hEnd := mul_le_mul_of_nonneg_left (hind b).2 hc
  change c*(∑ T, v T*r T b) ≤ c*(CrCFL.val*len*‖dt b‖^2) at hEnd
  have htrace := oneDimRadauTrial_endpointHDerivative_le_slab_internal domain roots tEnd Q p k u i
  change len^2/((k.val:ℝ)+1)^2*‖dt b‖^2 ≤ len*(∫ t in a..b, ‖dt t‖^2) at htrace
  have hend' : (∑ T, v T*c*r T b) ≤ CrCFL.val*len*(∫ t in a..b, ‖dt t‖^2) := by
    calc
      _ = c*∑ T, v T*r T b := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ _ := hEnd
      _ = CrCFL.val*(len^2/((k.val:ℝ)+1)^2*‖dt b‖^2) := by dsimp only [c]; ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left htrace CrCFL.property.le).trans_eq (mul_assoc _ _ _).symm
  rw [Finset.sum_add_distrib]
  exact (add_le_add hInt hend').trans_eq (by ring)

end SpaceTimeOptimality.Optimality
