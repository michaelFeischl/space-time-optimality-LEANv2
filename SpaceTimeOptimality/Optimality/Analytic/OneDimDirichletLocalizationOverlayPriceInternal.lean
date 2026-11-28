module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationOverlayEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationSlabPriceInternal

/-! Summed graph-energy transfer to the full physical per-core prices,
using the same selected spatial projectors and temporal candidate. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0 < m}} {T : {t : ℝ // 0 < t}}
  [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- The total physical graph energy of the polynomial correction error
is controlled by the actual comparison path and full per-core price.
The constant depends only on the nominal degree, reverse-CFL constant
and common H¹ stability on the indicated cores and endpoint joins. -/
theorem OneDimSpaceTimeMesh.dirichletCorrectedPolynomial_price_internal (M : OneDimSpaceTimeMesh D roots T)
    (p : {q : ℕ // 1 ≤ q}) (k : ℕ) (gStar : ℕ) (Cg : {c : ℝ // 1 ≤ c}) (Cr : {c : ℝ // 0 < c})
    (hf : ∀ i,(OneDimUniformFloor.mesh D roots gStar Cg Cr ⟨M.time.slabLength i,M.time.slabLength_pos i⟩).Refines (M.spatial i))
    (C : ℝ) (hC : 0≤C)
    (hcore : ∀ i (z : V),‖oneDimSpatialH10Projection D roots p (M.spatial i) z‖≤C*‖z‖)
    (hends : ∀ i (s : Bool) (z : V),‖oneDimSpatialH10Projection D roots p (M.dirichletEndpointCoreInternal i s) z‖≤C*‖z‖)
    (w z : Lp V 2 μT) (f : Lp (SpatialL2 n₁ D.openDomain) 2 μT)
    (W : Fin M.time.slabCount → PolynomialModule ℝ V) (hW : ∀ i n,k<n → (W i).coeff n=0)
    (hw : ∀ i,⇑w=ᵐ[volume.restrict (M.time.slab i)] fun t => PolynomialModule.eval t (W i)) :
    let J := (spatialGelfandPivotCLMInternal n₁ D.openDomain).comp (spatialH10ValueContinuousInternal n₁ D.openDomain)
    (∑ i,oneDimDirichletPolynomialEnergyInternal (M.time.cut i.castSucc) (M.time.cut i.succ) J
      (M.dirichletCorrectedPolynomialInternal p i (W i)-W i)) ≤
      (oneDimDirichletTransferSquaredConstantInternal k Cr.val C*(2*(1+C)^2))*
      (‖w-z‖^2+∑ i,oneDimSearchForestPriceInternal p z f (M.time.slab i) (M.spatial i)) := by
  intro J
  let K := oneDimDirichletTransferSquaredConstantInternal k Cr.val C
  have h (i) : oneDimDirichletPolynomialEnergyInternal (M.time.cut i.castSucc) (M.time.cut i.succ) J
      (M.dirichletCorrectedPolynomialInternal p i (W i)-W i)≤
      K*∫ t in M.time.slab i,‖w t-oneDimSpatialH10Projection D roots p (M.spatial i) (w t)‖^2 := by
    let P := (M.spatial i).dirichletSpatialProjectorLinearInternal p
    let A := PolynomialModule.map ℝ ((LinearMap.id : V →ₗ[ℝ] V)-P) (W i)
    have hterm := M.dirichletCorrectedPolynomial_energy_internal p k gStar Cg Cr i (hf i) C (hcore i) (hends i) (W i) (hW i)
    apply hterm.trans_eq
    apply congrArg (fun e => K*e)
    rw [oneDimDirichletPolynomial_evalLp_sq_internal,intervalIntegral.integral_of_le (M.time.cut_strictMono i.castSucc_lt_succ).le]
    apply integral_congr_ae
    filter_upwards [hw i] with t ht
    rw [ht,show PolynomialModule.eval t A=_ from PolynomialModule.eval_map ℝ _ (W i) t]
    rfl
  have hs := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => h i)
  rw [← Finset.mul_sum] at hs
  exact hs.trans ((mul_le_mul_of_nonneg_left (oneDimDirichletProjector_slabPrice_internal M.time M.spatial p C hC hcore w z f)
    (oneDimDirichletTransferSquaredConstant_nonneg_internal k Cr.val C)).trans_eq (mul_assoc _ _ _).symm)

end SpaceTimeOptimality.Optimality
