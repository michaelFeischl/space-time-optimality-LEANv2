module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleFaceBoundsInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleVolumeEfficiencyInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEInteriorDerivativeJumpInternal

/-! The exact two-cell residual balance for a physical left-minus-right
normal derivative jump tested by the genuine two-sided nodal hat. -/

public section

open Set MeasureTheory Polynomial Classical
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {j : ℕ // 0<j})
local notation "X₁" => EuclideanSpace ℝ (Fin 1)
variable {D : SpatialInterval} {roots : {m : ℕ // 0<m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
local notation "μD" => volume.restrict (Ioo D.left D.right)
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "L" => Lp ℝ 2 μD

private theorem two_zero_pair (l r : SpatialInterval) (hl : D.left≤l.left ∧ l.right≤D.right)
    (hr : D.left≤r.left ∧ r.right≤D.right) (f v : L) (q s : ℝ[X])
    (hv : ⇑v=ᵐ[μD] fun t => (Ioc l.left l.right).indicator q.eval t+(Ioc r.left r.right).indicator s.eval t) :
    ⟪f,v⟫_ℝ=(∫ t in l.left..l.right,(f t:ℝ)*q.eval t)+(∫ t in r.left..r.right,(f t:ℝ)*s.eval t) := by
  have extLp (c : SpatialInterval) (q : ℝ[X]) : MemLp ((Ioc c.left c.right).indicator q.eval) 2 μD := by
    apply MemLp.mono_measure (μ:=volume) Measure.restrict_le_self
    apply (memLp_indicator_iff_restrict (s:=Ioc c.left c.right) (f:=q.eval) (μ:=volume) measurableSet_Ioc.nullMeasurableSet).mpr
    apply (memLp_two_iff_integrable_sq q.continuous.aestronglyMeasurable).mpr
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le c.left_lt_right.le).mp ((q.continuous.pow 2).intervalIntegrable _ _)
  let A := (extLp l q).toLp _
  let B := (extLp r s).toLp _
  have he : v=A+B := Lp.ext (hv.trans (((Lp.coeFn_add A B).trans ((extLp l q).coeFn_toLp.add (extLp r s).coeFn_toLp)).symm))
  rw [he,inner_add_right,D.cellZeroPair_internal l hl.1 hl.2 f A q.eval (extLp l q).coeFn_toLp,
    D.cellZeroPair_internal r hr.1 hr.2 f B s.eval (extLp r s).coeFn_toLp]

private theorem flux_IBP (c : SpatialInterval) (q v : ℝ[X]) :
    (∫ t in c.left..c.right,q.eval t*v.derivative.eval t) =
      q.eval c.right*v.eval c.right-q.eval c.left*v.eval c.left-
        (∫ t in c.left..c.right,q.derivative.eval t*v.eval t) := by
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=c.left) (b:=c.right)
    (f:=fun t => q.eval t*v.eval t) (f':=fun t => q.derivative.eval t*v.eval t+q.eval t*v.derivative.eval t)
    (fun t _ => (q.hasDerivAt t).mul (v.hasDerivAt t))
    (((q.derivative.continuous.mul v.continuous).add (q.continuous.mul v.derivative.continuous)).intervalIntegrable _ _)
  rw [intervalIntegral.integral_add (f:=fun t => q.derivative.eval t*v.eval t) (g:=fun t => q.eval t*v.derivative.eval t)
    ((q.derivative.continuous.mul v.continuous).intervalIntegrable _ _) ((q.continuous.mul v.derivative.continuous).intervalIntegrable _ _)] at h
  linarith only [h]

/-- Testing the true Riesz residual on a two-cell hat of central
value m yields exactly m times the left-minus-right FE derivative
jump. The two broken volume residuals and the two true local Riesz
gradients occur with their physical cell coordinates. -/
theorem OneDimForestMesh.cellBubble_faceAction_internal (M : OneDimForestMesh D roots)
    (p : {j : ℕ // 1≤j}) (b : V) (hb : b∈oneDimConformingFESpace D roots p M) (F : L)
    (l r : M.cells.toFinset) (hm : l.val.right=r.val.left) (m : ℝ) :
    let hD := fun c : M.cells.toFinset => M.cell_inside c.val (List.mem_toFinset.mp c.property)
    let q := fun c : M.cells.toFinset => (oneDimFECellPolynomial D roots p M b hb ⟨c.val,List.mem_toFinset.mp c.property⟩).val
    let Z := fun c : M.cells.toFinset => SpatialInterval.cellScalarRestrictionInternal (D:=D) c.val (hD c).1 (hD c).2 (D.h10CoordinateDerivativeInternal (D.cellResidualRieszInternal F b))
    let R := fun c : M.cells.toFinset => SpatialInterval.cellScalarRestrictionInternal (D:=D) c.val (hD c).1 (hD c).2 F+c.val.cellScalarPolynomialLpInternal (q c).derivative.derivative
    let v := l.val.faceHatBranchPolynomialInternal m true
    let w := r.val.faceHatBranchPolynomialInternal m false
    ((q l).derivative.eval l.val.right-(q r).derivative.eval r.val.left)*m =
      (⟪R l,l.val.cellScalarPolynomialLpInternal v⟫_ℝ+⟪R r,r.val.cellScalarPolynomialLpInternal w⟫_ℝ)-
      (⟪Z l,l.val.cellScalarPolynomialLpInternal v.derivative⟫_ℝ+⟪Z r,r.val.cellScalarPolynomialLpInternal w.derivative⟫_ℝ) := by
  intro hD q Z R v w
  obtain ⟨u,hu,hd⟩ := SpatialInterval.exists_faceHatTest_internal (D:=D) l.val r.val ⟨(hD l).1,(hD r).2⟩ hm m
  have act := D.cellResidualRiesz_pair_internal F b u
  rw [D.cellGradientInner_eq_internal (D.cellResidualRieszInternal F b) u,D.cellGradientInner_eq_internal b u,
    two_zero_pair l.val r.val (hD l) (hD r) _ _ _ _ hd,two_zero_pair l.val r.val (hD l) (hD r) _ _ _ _ hu,
    two_zero_pair l.val r.val (hD l) (hD r) _ _ _ _ hd] at act
  have hb' (s : M.cells.toFinset) (P : ℝ[X]) :
      (∫ t in s.val.left..s.val.right,(D.h10CoordinateDerivativeInternal b t:ℝ)*P.derivative.eval t)=
        ∫ t in s.val.left..s.val.right,(q s).derivative.eval t*P.derivative.eval t := by
    rw [intervalIntegral.integral_of_le s.val.left_lt_right.le,intervalIntegral.integral_of_le s.val.left_lt_right.le,
      integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
    exact integral_congr_ae ((M.coordinateDerivative_cellPolynomial_internal p b hb s).mono fun t ht => congrArg (· * P.derivative.eval t) ht)
  obtain ⟨hl₁,hl₂,_,_⟩ := l.val.faceHatBranch_endpoints_internal m
  obtain ⟨_,_,hr₁,hr₂⟩ := r.val.faceHatBranch_endpoints_internal m
  rw [hb' l v,hb' r w,flux_IBP l.val (q l).derivative v,flux_IBP r.val (q r).derivative w,
    show v.eval l.val.left=0 from hl₁,show v.eval l.val.right=m from hl₂,
    show w.eval r.val.left=m from hr₁,show w.eval r.val.right=0 from hr₂,mul_zero,mul_zero] at act
  change _=(⟪_+_,_⟫_ℝ+⟪_+_,_⟫_ℝ)-(⟪_,_⟫_ℝ+⟪_,_⟫_ℝ)
  rw [inner_add_left,inner_add_left,SpatialInterval.cellRestrictPolyInner_internal (D:=D) l.val,SpatialInterval.cellRestrictPolyInner_internal (D:=D) r.val,
    l.val.cellTwoPolyInner_internal,r.val.cellTwoPolyInner_internal,SpatialInterval.cellRestrictPolyInner_internal (D:=D) l.val,SpatialInterval.cellRestrictPolyInner_internal (D:=D) r.val]
  linarith only [act]

end SpaceTimeOptimality.Optimality
