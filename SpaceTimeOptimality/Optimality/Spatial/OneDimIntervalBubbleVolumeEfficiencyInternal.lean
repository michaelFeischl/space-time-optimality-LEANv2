module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleVolumeActionInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimIntervalBubbleLocalL2Internal

/-! Genuine width-weighted efficiency of the broken volume residual on
one physical cell, with degree-only constants and the actual H¹₀
residual Riesz field. -/

@[expose] public section

open Set MeasureTheory Polynomial Classical
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {j : ℕ // 0<j})
local notation "X₁" => EuclideanSpace ℝ (Fin 1)
variable {D : SpatialInterval} {roots : {m : ℕ // 0<m}}
local notation "μD" => volume.restrict (Ioo D.left D.right)
local notation "V" => SpatialH10 n₁ D.openDomain

/-- The physical open-leaf restriction of an actual global scalar L²
field in interval coordinates. -/
noncomputable def SpatialInterval.cellScalarRestrictionInternal (c : SpatialInterval)
    (ha : D.left≤c.left) (hb : c.right≤D.right) (F : Lp ℝ 2 μD) : Lp ℝ 2 (volume.restrict (Ioo c.left c.right)) :=
  ((Lp.memLp F).mono_measure (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb))).toLp F

theorem SpatialInterval.cellScalarRestriction_ae_internal (c : SpatialInterval) (ha : D.left≤c.left) (hb : c.right≤D.right)
    (F : Lp ℝ 2 μD) : ⇑(SpatialInterval.cellScalarRestrictionInternal (D:=D) c ha hb F)=ᵐ[volume.restrict (Ioo c.left c.right)] F := by
  unfold SpatialInterval.cellScalarRestrictionInternal
  exact MemLp.coeFn_toLp _

theorem SpatialInterval.cellRestrictPolyInner_internal (c : SpatialInterval) (ha : D.left≤c.left) (hb : c.right≤D.right)
    (F : Lp ℝ 2 μD) (q : ℝ[X]) :
    ⟪SpatialInterval.cellScalarRestrictionInternal (D:=D) c ha hb F,c.cellScalarPolynomialLpInternal q⟫_ℝ=∫ x in c.left..c.right,(F x:ℝ)*q.eval x := by
  rw [c.cellScalarPolyInner_eq_internal,intervalIntegral.integral_of_le c.left_lt_right.le,intervalIntegral.integral_of_le c.left_lt_right.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae ((SpatialInterval.cellScalarRestriction_ae_internal (D:=D) c ha hb F).mono fun t ht => congrArg (· * q.eval t) ht)

theorem SpatialInterval.cellTwoPolyInner_internal (c : SpatialInterval) (q v : ℝ[X]) :
    ⟪c.cellScalarPolynomialLpInternal q,c.cellScalarPolynomialLpInternal v⟫_ℝ=
      ∫ t in c.left..c.right,q.eval t*v.eval t := by
  rw [c.cellScalarPolyInner_eq_internal,intervalIntegral.integral_of_le c.left_lt_right.le,intervalIntegral.integral_of_le c.left_lt_right.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
  exact integral_congr_ae ((c.cellScalarPolynomialLp_ae_internal q).mono fun t ht => congrArg (· * v.eval t) ht)

/-- The energy residual tested on a volume bubble controls the actual
weighted L² residual. The polynomial surrogate is arbitrary, permitting
the projected load minus the discrete time derivative plus the broken
Laplacian as the manuscript's choice. -/
theorem OneDimForestMesh.cellBubble_volumeEfficiency_internal [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (M : OneDimForestMesh D roots) (p : {j : ℕ // 1≤j}) (b : V) (hb : b∈oneDimConformingFESpace D roots p M)
    (F : Lp ℝ 2 μD) (s : M.cells.toFinset) (ρ : ℝ[X]) (hρ : ρ.natDegree≤p.val) :
    let c := s.val
    let hD := M.cell_inside c (List.mem_toFinset.mp s.property)
    let h := c.right-c.left
    let q := (oneDimFECellPolynomial D roots p M b hb ⟨c,List.mem_toFinset.mp s.property⟩).val
    let R := SpatialInterval.cellScalarRestrictionInternal (D:=D) c hD.1 hD.2 F+c.cellScalarPolynomialLpInternal q.derivative.derivative
    let Z := SpatialInterval.cellScalarRestrictionInternal (D:=D) c hD.1 hD.2 (D.h10CoordinateDerivativeInternal (D.cellResidualRieszInternal F b))
    let α := oneDimBubbleMassConstantInternal p.val
    α*(h*‖R‖) ≤ Real.sqrt (heatTemporalInverseSquaredConstantInternal (p.val+2))*‖Z‖+
      (1+α)*(h*‖R-c.cellScalarPolynomialLpInternal ρ‖) := by
  intro c hD h q R Z α
  let v := c.cellBubblePolynomialInternal*ρ
  let u := c.cellScalarPolynomialLpInternal ρ
  let y := c.cellScalarPolynomialLpInternal v
  let d := c.cellScalarPolynomialLpInternal v.derivative
  let H := Real.sqrt (heatTemporalInverseSquaredConstantInternal (p.val+2))
  obtain ⟨hends,_,_,_⟩ := c.cellBubble_testBounds_internal p.val ρ hρ
  have hact : ⟪R,y⟫_ℝ=⟪Z,d⟫_ℝ := by
    change ⟪_+_,c.cellScalarPolynomialLpInternal v⟫_ℝ=⟪_,c.cellScalarPolynomialLpInternal v.derivative⟫_ℝ
    rw [inner_add_left,SpatialInterval.cellRestrictPolyInner_internal (D:=D) c,c.cellTwoPolyInner_internal,SpatialInterval.cellRestrictPolyInner_internal (D:=D) c]
    exact M.cellBubble_volumeAction_internal p b hb F s v hends.1 hends.2
  obtain ⟨hM,hy,hd⟩ := c.cellBubble_hilbertBounds_internal p.val ρ hρ
  have h0 : 0≤h := sub_nonneg.mpr c.left_lt_right.le
  have hα : 0≤α := (oneDimBubbleMassConstant_pos_internal p.val).le
  have hm : α*‖u‖^2≤‖Z‖*‖d‖ + ‖R-u‖*‖u‖ := by
    have eqn : ⟪u,y⟫_ℝ=⟪Z,d⟫_ℝ-⟪R-u,y⟫_ℝ := by rw [inner_sub_left,← hact]; ring
    apply hM.trans
    rw [eqn]
    have hneg : -⟪R-u,y⟫_ℝ≤‖R-u‖*‖u‖ := (neg_le_abs _).trans
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hy (norm_nonneg _)))
    exact (sub_eq_add_neg _ _).le.trans (add_le_add (real_inner_le_norm _ _) hneg)
  have hu : α*(h*‖u‖) ≤ H*‖Z‖+h*‖R-u‖ := by
    by_cases hz : ‖u‖=0
    · rw [hz,mul_zero,mul_zero]
      exact add_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (mul_nonneg h0 (norm_nonneg _))
    apply (le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)))
    calc
      _ = h*(α*‖u‖^2) := by ring
      _ ≤ h*(‖Z‖*‖d‖+‖R-u‖*‖u‖) := mul_le_mul_of_nonneg_left hm h0
      _ = ‖Z‖*(h*‖d‖)+(h*‖R-u‖)*‖u‖ := by ring
      _ ≤ ‖Z‖*(H*‖u‖)+(h*‖R-u‖)*‖u‖ := add_le_add (mul_le_mul_of_nonneg_left hd (norm_nonneg _)) (le_refl _)
      _ = _ := by ring
  have ht := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_le_norm_add_norm_sub' R u) h0) hα
  exact ht.trans ((show α*(h*(‖u‖+‖R-u‖))=α*(h*‖u‖)+α*(h*‖R-u‖) by ring).le.trans
    ((add_le_add hu (le_refl _)).trans_eq (by ring)))

end SpaceTimeOptimality.Optimality
