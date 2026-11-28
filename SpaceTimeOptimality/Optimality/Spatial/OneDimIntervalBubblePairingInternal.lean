module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleTestInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10NodalStiffnessInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadProjectionOscillationNormInternal

/-! The actual residual's Riesz representative and its single-cell
pairings after zero extension of real-coordinate test functions. -/

public section

open Set MeasureTheory
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable (D : SpatialInterval) [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μD" => volume.restrict (Ioo D.left D.right)
local notation "L" => Lp ℝ 2 μD

/-- Actual spatial energy Riesz representative of the instantaneous
volume functional minus the discrete stiffness action. -/
noncomputable def SpatialInterval.cellResidualRieszInternal (F : L) (b : V) : V :=
  (InnerProductSpace.toDual ℝ V).symm ((innerSL ℝ F).comp D.h10CoordinateValueInternal)-b

theorem SpatialInterval.cellResidualRiesz_pair_internal (F : L) (b v : V) :
    ⟪D.cellResidualRieszInternal F b,v⟫_ℝ=⟪F,D.h10CoordinateValueInternal v⟫_ℝ-⟪b,v⟫_ℝ := by
  rw [SpatialInterval.cellResidualRieszInternal,inner_sub_left]
  congr 1
  exact congrArg (fun l : StrongDual ℝ V => l v) ((InnerProductSpace.toDual ℝ V).apply_symm_apply _)

theorem SpatialInterval.cellGradientInner_eq_internal (v w : V) :
    ⟪v,w⟫_ℝ=⟪D.h10CoordinateDerivativeInternal v,D.h10CoordinateDerivativeInternal w⟫_ℝ := by
  let I : V →ₗᵢ[ℝ] L := {toLinearMap:=D.h10CoordinateDerivativeInternal.toLinearMap,norm_map':=D.dirichletCoordinateGradient_norm_internal}
  exact (I.inner_map_map v w).symm

/-- A zero-extended scalar test has the true scalar pairing with the
first factor restricted to the very same physical cell. -/
theorem SpatialInterval.cellZeroPair_internal (c : SpatialInterval) (ha : D.left≤c.left) (hb : c.right≤D.right)
    (u v : L) (f : ℝ → ℝ) (hv : ⇑v=ᵐ[μD] (Ioc c.left c.right).indicator f) :
    ⟪u,v⟫_ℝ=∫ x in c.left..c.right,(u x:ℝ)*f x := by
  rw [L2.inner_def,intervalIntegral.integral_of_le c.left_lt_right.le]
  have hs : (∫ x in Ioo D.left D.right,inner ℝ (u x) (v x))=
      ∫ x in Ioo D.left D.right,(Ioc c.left c.right).indicator (fun y => (u y:ℝ)*f y) x := by
    apply integral_congr_ae
    filter_upwards [hv] with t h
    rw [h,Real.inner_apply]
    by_cases ht : t∈Ioc c.left c.right
    · simp [ht,mul_comm]
    · simp [ht]
  rw [hs,← integral_Ioc_eq_integral_Ioo,setIntegral_indicator measurableSet_Ioc,inter_eq_right.mpr (Ioc_subset_Ioc ha hb)]

end SpaceTimeOptimality.Optimality
