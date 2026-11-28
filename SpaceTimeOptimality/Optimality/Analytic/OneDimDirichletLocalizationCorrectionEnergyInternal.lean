module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationCorePolynomialInternal

/-! Energy bound for the exact affine correction used on a physical
three-neighbor slab of the trial. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
    [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain

/-- Direct energy bound on the exact correction polynomial that is
added to the bulk projection in the constructed trial. The outgoing
and incoming projector-stability assumptions refer to the two actual
adjacent-core joins. -/
theorem OneDimSpaceTimeMesh.dirichletCorrectionEnergy_internal (M : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1 ≤ q}) (k : ℕ) (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (i : Fin M.time.slabCount)
    (hf : (OneDimUniformFloor.mesh D roots gStar Cg Cr ⟨M.time.slabLength i,M.time.slabLength_pos i⟩).Refines (M.spatial i))
    (C : ℝ) (hs : ∀ (s : Bool) (z : V),‖oneDimSpatialH10Projection D roots p (M.dirichletEndpointCoreInternal i s) z‖≤C*‖z‖)
    (W : PolynomialModule ℝ V) (hW : ∀ n,k<n → W.coeff n=0) :
    let a := M.time.cut i.castSucc
    let b := M.time.cut i.succ
    let P := (M.spatial i).dirichletSpatialProjectorLinearInternal p
    let Q := fun s => (M.dirichletEndpointCoreInternal i s).dirichletSpatialProjectorLinearInternal p
    let A := PolynomialModule.map ℝ ((LinearMap.id : V →ₗ[ℝ] V)-P) W
    let dL := Q false (PolynomialModule.eval a W)-P (PolynomialModule.eval a W)
    let dR := Q true (PolynomialModule.eval b W)-P (PolynomialModule.eval b W)
    let c := oneDimDirichletAffineCorrectionInternal a b dL dR
    let J := (spatialGelfandPivotCLMInternal n₁ D.openDomain).comp (spatialH10ValueContinuousInternal n₁ D.openDomain)
    (∫ t in a..b,‖PolynomialModule.eval t c‖^2)+(∫ t in a..b,‖J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal c))‖^2) ≤
      (2*(1+(4*Cr.val)^2))*(2*C^2*((k:ℝ)+1)^2)*‖heatPolynomialModule_evalLp_Ioc_internal a b (M.time.cut_strictMono i.castSucc_lt_succ) A‖^2 := by
  intro a b P Q A dL dR c J
  have hab := M.time.cut_strictMono i.castSucc_lt_succ
  have e := (M.spatial i).dirichletCoreEndpoint_energy_internal (M.dirichletEndpointCoreInternal i false)
    (M.dirichletEndpointCoreInternal i true) (M.dirichletEndpointCore_refinements_internal i false).1
    (M.dirichletEndpointCore_refinements_internal i true).1 p k gStar Cg Cr a b hab hf C (hs false) (hs true) W hW
  exact (oneDimDirichletAffineCorrection_energy_internal a b hab dL dR J (4*Cr.val) e.2).trans
    ((mul_le_mul_of_nonneg_left e.1 (show 0≤2*(1+(4*Cr.val)^2) by positivity)).trans_eq (mul_assoc _ _ _).symm)

end SpaceTimeOptimality.Optimality
