module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubblePairingInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleInverseInternal

/-! Exact integration of the instantaneous broken cell residual against
a genuine zero-boundary cell-polynomial test. -/

public section

open MeasureTheory Set Polynomial Classical
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})
variable {D : SpatialInterval} {roots : {n : ℕ // 0<n}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "μD" => volume.restrict (Ioo D.left D.right)
local notation "L" => Lp ℝ 2 μD

private theorem clamped_eq_zeroExtension (c : SpatialInterval) (q : ℝ[X])
    (hl : q.eval c.left=0) (hr : q.eval c.right=0) (x : ℝ) :
    c.cellClampedPrimitiveInternal q x=(Ioc c.left c.right).indicator q.eval x := by
  unfold SpatialInterval.cellClampedPrimitiveInternal
  by_cases hx : x≤c.left
  · have h := hx.trans c.left_lt_right.le
    simp [min_eq_left h,max_eq_left hx,not_lt.mpr hx]
  by_cases h : x≤c.right
  · simp [min_eq_left h,max_eq_right (le_of_not_ge hx),hl,lt_of_not_ge hx,h]
  · simp [min_eq_right (le_of_not_ge h),max_eq_right c.left_lt_right.le,hl,hr,h]

/-- Each polynomial that vanishes at both physical cell endpoints,
zero-extended to the full domain, gives a nominal H¹₀ test with that
same scalar value and polynomial derivative almost everywhere. -/
theorem SpatialInterval.exists_zeroCellPolynomialTest_internal (c : SpatialInterval) (q : ℝ[X])
    (hD : D.left≤c.left ∧ c.right≤D.right) (hl : q.eval c.left=0) (hr : q.eval c.right=0) :
    ∃ v : V,⇑(D.h10CoordinateValueInternal v)=ᵐ[μD] (Ioc c.left c.right).indicator q.eval ∧
      ⇑(D.h10CoordinateDerivativeInternal v)=ᵐ[μD] (Ioc c.left c.right).indicator q.derivative.eval := by
  obtain ⟨v,hder,hval⟩ := D.exists_cellPolynomialTest_internal (ι:=Unit) (fun _ => c) (fun _ => q)
    (fun _ => hD) (by simp [hl,hr])
  refine ⟨v,?_,?_⟩
  · exact hval.trans (Filter.Eventually.of_forall fun t => by simpa using clamped_eq_zeroExtension c q hl hr t)
  · simpa only [Fintype.sum_unique,SpatialInterval.cellZeroDerivativeInternal] using hder

private theorem cell_IBP (c : SpatialInterval) (w v : ℝ[X]) (hl : v.eval c.left=0) (hr : v.eval c.right=0) :
    (∫ t in c.left..c.right,w.eval t*v.derivative.eval t)=
      -(∫ t in c.left..c.right,w.derivative.eval t*v.eval t) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=c.left) (b:=c.right)
    (f:=fun t => w.eval t*v.eval t) (f':=fun t => w.derivative.eval t*v.eval t+w.eval t*v.derivative.eval t)
    (fun t _ => (w.hasDerivAt t).mul (v.hasDerivAt t))
    (((w.derivative.continuous.mul v.continuous).add (w.continuous.mul v.derivative.continuous)).intervalIntegrable _ _)
  rw [hl,hr,mul_zero,mul_zero,sub_zero,intervalIntegral.integral_add
    (f:=fun t => w.derivative.eval t*v.eval t) (g:=fun t => w.eval t*v.derivative.eval t)
    ((w.derivative.continuous.mul v.continuous).intervalIntegrable _ _) ((w.continuous.mul v.derivative.continuous).intervalIntegrable _ _)] at h
  linarith only [h]

/-- With F=f−b′, testing the actual weak residual on a cell gives
F+Δb with the source sign. The comparison residual is the actual
energy Riesz representative of that same functional. -/
theorem OneDimForestMesh.cellBubble_volumeAction_internal (M : OneDimForestMesh D roots)
    (p : {j : ℕ // 1≤j}) (b : V) (hb : b∈oneDimConformingFESpace D roots p M) (F : L)
    (c : M.cells.toFinset) (v : ℝ[X]) (hl : v.eval c.val.left=0) (hr : v.eval c.val.right=0) :
    let q := (oneDimFECellPolynomial D roots p M b hb ⟨c.val,List.mem_toFinset.mp c.property⟩).val
    let Z := D.h10CoordinateDerivativeInternal (D.cellResidualRieszInternal F b)
    (∫ x in c.val.left..c.val.right,(F x:ℝ)*v.eval x)+(∫ x in c.val.left..c.val.right,q.derivative.derivative.eval x*v.eval x)=
      ∫ x in c.val.left..c.val.right,(Z x:ℝ)*v.derivative.eval x := by
  intro q Z
  have hD := M.cell_inside c.val (List.mem_toFinset.mp c.property)
  obtain ⟨z,hv,hd⟩ := SpatialInterval.exists_zeroCellPolynomialTest_internal (D:=D) c.val v hD hl hr
  have h := D.cellResidualRiesz_pair_internal F b z
  rw [D.cellGradientInner_eq_internal (D.cellResidualRieszInternal F b) z,D.cellGradientInner_eq_internal b z,
    D.cellZeroPair_internal c.val hD.1 hD.2 _ _ _ hd,D.cellZeroPair_internal c.val hD.1 hD.2 _ _ _ hv,
    D.cellZeroPair_internal c.val hD.1 hD.2 _ _ _ hd] at h
  have hB : (∫ t in c.val.left..c.val.right,(D.h10CoordinateDerivativeInternal b t:ℝ)*v.derivative.eval t)=
      ∫ t in c.val.left..c.val.right,q.derivative.eval t*v.derivative.eval t := by
    rw [intervalIntegral.integral_of_le c.val.left_lt_right.le,intervalIntegral.integral_of_le c.val.left_lt_right.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((M.coordinateDerivative_cellPolynomial_internal p b hb c).mono fun t ht => congrArg (· * v.derivative.eval t) ht)
  rw [hB,cell_IBP c.val q.derivative v hl hr,sub_neg_eq_add] at h
  exact h.symm

end SpaceTimeOptimality.Optimality
