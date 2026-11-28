module

public import SpaceTimeOptimality.Optimality.Analytic.HeatResolvedEnergyDataSolutionInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientFunctionalPairingInternal

/-! The selected physical weak solution satisfies the dual-space heat
equation in time L² and on a common full-measure set of times. -/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (T : {s : ℝ // 0<s})

local notation "V" => SpatialH10 n Ω
local notation "H" => SpatialL2 n Ω
local notation "D" => SpatialH10Dual n Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)

/-- The unique physical graph solution with the prescribed energy-space
initial value and the pivot of the original time-dependent spatial load. -/
noncomputable def heatActualSolutionInternal (x : V) (f : Lp H 2 μT) : HeatAmbientXFTCIntersection n Ω T :=
  (heatAmbientGraph_energyData_existsUnique_internal n Ω T x ((spatialGelfandPivotCLMInternal n Ω).compLp f)).choose

/-- Both defining physical properties of the selected solution. -/
theorem heatActualSolution_spec_internal (x : V) (f : Lp H 2 μT) :
    let u := heatActualSolutionInternal n Ω T x f
    (heatAmbientGraphPointInternal n Ω T u).snd=x.value.val ∧
      ∀ z : Lp V 2 μT, heatAmbientGraphBilinearInternal n Ω T (heatAmbientGraphPointInternal n Ω T u) z=
        heatTimeDualPairingInternal n Ω T ((spatialGelfandPivotCLMInternal n Ω).compLp f) z :=
  (heatAmbientGraph_energyData_existsUnique_internal n Ω T x ((spatialGelfandPivotCLMInternal n Ω).compLp f)).choose_spec.1

/-- Universal physical L²(V) testing determines the full L²(V*) heat
equation for the actual solution and its actual FTC derivative. -/
theorem heatActualSolution_Lp_equation_internal (x : V) (f : Lp H 2 μT) :
    let u := heatActualSolutionInternal n Ω T x f
    let du : Lp D 2 μT := u.val.2.val.2
    du+(heatVariationalLaplacianInternal n Ω).compLp u.val.1=(spatialGelfandPivotCLMInternal n Ω).compLp f := by
  intro u du
  let R := heatTimeRieszInverseInternal n Ω T
  let q := du+(heatVariationalLaplacianInternal n Ω).compLp u.val.1
  let g := (spatialGelfandPivotCLMInternal n Ω).compLp f
  have he : R q=R g := by
    apply ext_inner_right ℝ
    intro v
    rw [heatTimeRieszInverse_pair_internal,heatTimeRieszInverse_pair_internal]
    exact (heatAmbientGraph_functional_pair_internal n Ω T u v).symm.trans
      ((heatActualSolution_spec_internal n Ω T x f).2 v)
  change q=g
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  calc
    ‖q-g‖ = ‖R (q-g)‖ := (heatTimeRieszInverse_norm_eq_internal n Ω T _).symm
    _ = 0 := by rw [map_sub,he,sub_self,norm_zero]

/-- The positive variational heat operator is the spatial energy Riesz
isometry from the Dirichlet space to its strong dual. -/
theorem heatVariationalLaplacian_norm_eq_internal (v : V) :
    ‖heatVariationalLaplacianInternal n Ω v‖=‖v‖ := (InnerProductSpace.toDual ℝ V).norm_map v

/-- The actual gradient energy of a physical dual Riesz representative
is exactly the squared dual norm, including on arbitrary bounded domains. -/
theorem heatDualRiesz_gradientIntegral_eq_normSq_internal (r : D) :
    let U := (InnerProductSpace.toDual ℝ V).symm (show StrongDual ℝ V from r)
    let G : Lp (EuclideanSpace ℝ (Fin n.val)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n.val)))) := U.gradient n Ω
    (∫ y,‖G y‖^2 ∂volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n.val))))=‖r‖^2 := by
  intro U G
  have hG : ‖G‖=‖U‖ := (spatialH10_norm_eq_gradientNorm n Ω U).symm
  have hU : ‖U‖=‖r‖ := (InnerProductSpace.toDual ℝ V).symm.norm_map _
  rw [←hU,←hG,←real_inner_self_eq_norm_sq G,L2.inner_def]
  exact integral_congr_ae (.of_forall fun y => (real_inner_self_eq_norm_sq (G y)).symm)

/-- One full-measure set works for all spatial comparison states and all
pivot derivative values. The two error components use the actual FTC
derivative and the exact V norm of the state error. -/
theorem heatActualSolution_residual_ae_internal (x : V) (f : Lp H 2 μT) :
    let u := heatActualSolutionInternal n Ω T x f
    let y : Lp V 2 μT := u.val.1
    let du : Lp D 2 μT := u.val.2.val.2
    let J := spatialGelfandPivotCLMInternal n Ω
    let A := heatVariationalLaplacianInternal n Ω
    ∀ᵐ t ∂μT,du t+A (y t)=J (f t) ∧ ∀ (b : V) (d : H),
      let r := J (f t)-J d-A b
      r=(du t-J d)+A (y t-b) ∧ ‖r‖^2≤2*(‖du t-J d‖^2+‖y t-b‖^2) := by
  intro u y du J A
  have h := heatActualSolution_Lp_equation_internal n Ω T x f
  change du+A.compLp y=J.compLp f at h
  filter_upwards [Lp.coeFn_add du (A.compLp y),A.coeFn_compLp y,J.coeFn_compLp f] with t hadd hA hJ
  have hpt : du t+A (y t)=J (f t) := by
    change (du+A.compLp y) t=du t+A.compLp y t at hadd
    rw [h,hJ,hA] at hadd
    exact hadd.symm
  refine ⟨hpt,?_⟩
  intro b d r
  have eqv : r=(du t-J d)+A (y t-b) := by
    change J (f t)-J d-A b=_
    rw [←hpt,map_sub]
    abel
  refine ⟨eqv,?_⟩
  have han : ‖A (y t-b)‖=‖y t-b‖ := heatVariationalLaplacian_norm_eq_internal n Ω _
  have hu := norm_add_le (du t-J d) (A (y t-b))
  rw [han] at hu
  rw [eqv]
  exact (pow_le_pow_left₀ (norm_nonneg _) hu 2).trans (by nlinarith only [sq_nonneg (‖du t-J d‖-‖y t-b‖)])

end SpaceTimeOptimality.Optimality
