module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationPolynomialEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationCorrectionEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatDualRieszInnerInternal

/-! Graph energy of the difference between the actual corrected overlay
polynomial and the continuous temporal candidate on each physical slab. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain

/-- A common squared graph-energy transfer constant for all core
slabs and endpoint joins with a single spatial stability bound. -/
noncomputable def oneDimDirichletTransferSquaredConstantInternal (k : ℕ) (Cr C : ℝ) : ℝ :=
  2*((2*(1+(4*Cr)^2))*(2*C^2*((k:ℝ)+1)^2)+(1+(4*Cr)^2*heatTemporalInverseSquaredConstantInternal k))

theorem oneDimDirichletTransferSquaredConstant_nonneg_internal (k : ℕ) (Cr C : ℝ) :
    0≤oneDimDirichletTransferSquaredConstantInternal k Cr C := by
  unfold oneDimDirichletTransferSquaredConstantInternal
  have := heatTemporalInverseSquaredConstantInternal_pos k
  positivity

/-- Squared physical graph distance on one physical core slab. Both
test-site assumptions name the genuine lifted L² projector. -/
theorem OneDimSpaceTimeMesh.dirichletCorrectedPolynomial_energy_internal (M : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1 ≤ q}) (k : ℕ) (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (i : Fin M.time.slabCount)
    (hf : (OneDimUniformFloor.mesh D roots gStar Cg Cr ⟨M.time.slabLength i,M.time.slabLength_pos i⟩).Refines (M.spatial i))
    (C : ℝ) (hcore : ∀ z : V,‖oneDimSpatialH10Projection D roots p (M.spatial i) z‖≤C*‖z‖)
    (hends : ∀ (s : Bool) (z : V),‖oneDimSpatialH10Projection D roots p (M.dirichletEndpointCoreInternal i s) z‖≤C*‖z‖)
    (W : PolynomialModule ℝ V) (hW : ∀ n,k<n → W.coeff n=0) :
    let a := M.time.cut i.castSucc
    let b := M.time.cut i.succ
    let J := (spatialGelfandPivotCLMInternal n₁ D.openDomain).comp (spatialH10ValueContinuousInternal n₁ D.openDomain)
    let P := (M.spatial i).dirichletSpatialProjectorLinearInternal p
    let A := PolynomialModule.map ℝ ((LinearMap.id : V →ₗ[ℝ] V)-P) W
    oneDimDirichletPolynomialEnergyInternal a b J (M.dirichletCorrectedPolynomialInternal p i W-W) ≤
      oneDimDirichletTransferSquaredConstantInternal k Cr.val C * ‖heatPolynomialModule_evalLp_Ioc_internal a b (M.time.cut_strictMono i.castSucc_lt_succ) A‖^2 := by
  letI : InnerProductSpace ℝ (SpatialH10Dual n₁ D.openDomain) := spatialH10DualRieszInnerInternal _ _
  intro a b J P A
  have hab := M.time.cut_strictMono i.castSucc_lt_succ
  let Q := fun s => (M.dirichletEndpointCoreInternal i s).dirichletSpatialProjectorLinearInternal p
  let c := oneDimDirichletAffineCorrectionInternal a b
    (Q false (PolynomialModule.eval a W)-P (PolynomialModule.eval a W))
    (Q true (PolynomialModule.eval b W)-P (PolynomialModule.eval b W))
  let Z := ‖heatPolynomialModule_evalLp_Ioc_internal a b hab A‖^2
  let B := (2*(1+(4*Cr.val)^2))*(2*C^2*((k:ℝ)+1)^2)
  let N := (4*Cr.val)^2*heatTemporalInverseSquaredConstantInternal k
  have hcor : oneDimDirichletPolynomialEnergyInternal a b J c≤B*Z :=
    M.dirichletCorrectionEnergy_internal p k gStar Cg Cr i hf C hends W hW
  have hbulk : oneDimDirichletPolynomialEnergyInternal a b J A ≤ (1+N)*Z := by
    unfold oneDimDirichletPolynomialEnergyInternal
    have e := congrArg₂ (·+·) (oneDimDirichletPolynomial_evalLp_sq_internal a b hab A)
      (oneDimDirichletPolynomial_compLp_sq_internal a b hab J (heatPolynomialModuleDerivativeInternal A))
    apply e.symm.le.trans
    have hder := (M.spatial i).dirichletCoreDerivative_of_floor_internal p k gStar Cg Cr a b hab hf C hcore W hW
    change Z+_≤(1+N)*Z
    exact (add_le_add (le_refl Z) hder).trans_eq (by change Z+N*Z=(1+N)*Z; ring)
  have he (t : ℝ) : PolynomialModule.eval t (M.dirichletCorrectedPolynomialInternal p i W-W) =
      PolynomialModule.eval t c-PolynomialModule.eval t A := by
    change PolynomialModule.eval t ((PolynomialModule.map ℝ P W+c)-W)=_
    rw [map_sub,map_add,show PolynomialModule.eval t (PolynomialModule.map ℝ P W)=_ from PolynomialModule.eval_map ℝ P W t,
      show PolynomialModule.eval t A=_ from PolynomialModule.eval_map ℝ _ W t]
    change P (PolynomialModule.eval t W)+PolynomialModule.eval t c-PolynomialModule.eval t W=
      PolynomialModule.eval t c-(PolynomialModule.eval t W-P (PolynomialModule.eval t W))
    abel
  have hr := oneDimDirichletPolynomialEnergy_sub_le_internal a b hab J c A _ he
  exact hr.trans ((mul_le_mul_of_nonneg_left (add_le_add hcor hbulk) (by norm_num : (0:ℝ)≤2)).trans_eq (by
    change 2*(B*Z+(1+N)*Z)=2*(B+(1+N))*Z
    ring))

end SpaceTimeOptimality.Optimality
