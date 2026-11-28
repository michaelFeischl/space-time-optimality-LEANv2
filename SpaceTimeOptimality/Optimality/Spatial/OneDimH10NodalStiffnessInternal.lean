module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10CellPolynomialIBPInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchCellGalerkinComparisonInternal

/-! A conforming interval FE field paired with a test vanishing at the
spatial nodes has precisely the broken polynomial Laplacian as its volume term. -/

public section

open Set MeasureTheory Polynomial Classical
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0<n})
variable {D : SpatialInterval} {roots : {m : ℕ // 0<m}}
  [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

theorem OneDimForestMesh.coordinateDerivative_cellPolynomial_internal
    (M : OneDimForestMesh D roots) (p : {q : ℕ // 1≤q}) (W : SpatialH10 n₁ D.openDomain)
    (hW : W∈oneDimConformingFESpace D roots p M) (c : M.cells.toFinset) :
    let s := (⟨c.val,List.mem_toFinset.mp c.property⟩ : {z // z∈M.cells})
    let q := (oneDimFECellPolynomial D roots p M W hW s).val
    ⇑(D.h10CoordinateDerivativeInternal W) =ᵐ[volume.restrict (Ioo c.val.left c.val.right)] q.derivative.eval := by
  intro s q
  let G : Lp ℝ 2 (volume.restrict (D.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := oneDimSearchGlobalGradientInternal (domain:=D) W
  have hR : ⇑(oneDimSearchGradientRestrictionInternal M s W) =ᵐ[volume.restrict c.val.oneDimClosedCell] G :=
    oneDimCellL2RestrictionInternal_ae M s G
  rw [oneDimSearchGradientRestriction_apply_internal,oneDimFECellGradientCoordinate_eq_polynomialDerivativeLp_internal D roots p M W hW s] at hR
  have hpoly := oneDimFECellPolynomialDerivativeLpInternal_ae D roots p M W hW s
  have he := (c.val.dirichletCell_ae_coordinate_iff_internal _).mp (hR.symm.trans hpoly)
  obtain ⟨hl,hr⟩ := M.cell_inside c.val s.property
  have h := (D.coordinatePullback_ae_internal G).filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hl hr)))
  refine h.trans ?_
  filter_upwards [he] with t ht
  simpa [EuclideanSpace.single,q] using ht

/-- The Laplacian is the selected FE polynomial's actual second derivative
on each leaf. It represents the negative stiffness form against all nodal
error tests, independently of the neighboring element widths. -/
theorem OneDimForestMesh.exists_brokenLaplacian_nodalStiffness_internal
    (M : OneDimForestMesh D roots) (p : {q : ℕ // 1≤q}) (W : SpatialH10 n₁ D.openDomain)
    (hW : W∈oneDimConformingFESpace D roots p M) :
    let q := fun c : M.cells.toFinset => (oneDimFECellPolynomial D roots p M W hW ⟨c.val,List.mem_toFinset.mp c.property⟩).val
    ∃ l : Lp ℝ 2 (volume.restrict (Ioo D.left D.right)),
      (∀ c : M.cells.toFinset,⇑l =ᵐ[volume.restrict (Ioo c.val.left c.val.right)] (q c).derivative.derivative.eval) ∧
      ∀ (v : SpatialH10 n₁ D.openDomain) (e : ℝ→ℝ),ContinuousOn e (Icc D.left D.right) →
        D.h10CoordinateValueInternal v =ᵐ[volume.restrict (Ioo D.left D.right)] e →
        (∀ c : M.cells.toFinset,e c.val.left=0 ∧ e c.val.right=0) →
        ⟪W,v⟫_ℝ= -⟪l,D.h10CoordinateValueInternal v⟫_ℝ := by
  intro q
  obtain ⟨l,hl⟩ := M.exists_piecewisePolynomialLp_internal fun c => (q c).derivative.derivative
  refine ⟨l,hl,?_⟩
  intro v e hc he hz
  let DW := D.h10CoordinateDerivativeInternal W
  let DV := D.h10CoordinateDerivativeInternal v
  let V := D.h10CoordinateValueInternal v
  let L : SpatialH10 n₁ D.openDomain →ₗᵢ[ℝ] Lp ℝ 2 (volume.restrict (Ioo D.left D.right)) :=
    {toLinearMap:=D.h10CoordinateDerivativeInternal.toLinearMap,norm_map':=D.dirichletCoordinateGradient_norm_internal}
  rw [← L.inner_map_map W v,L2.inner_def,L2.inner_def]
  have hleft : (∫ t in Ioo D.left D.right,inner ℝ (L W t) (L v t))=∫ t in Ioo D.left D.right,DW t*DV t := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by change DV t*DW t=DW t*DV t; exact mul_comm _ _
  have hright : (∫ t in Ioo D.left D.right,inner ℝ (l t) (V t))=∫ t in Ioo D.left D.right,l t*V t := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t => by change V t*l t=l t*V t; exact mul_comm _ _
  rw [hleft,hright,← M.sum_realCellIntegral_internal (fun t => DW t*DV t) ((Lp.memLp DW).integrable_mul (Lp.memLp DV)),
    ← M.sum_realCellIntegral_internal (fun t => l t*V t) ((Lp.memLp l).integrable_mul (Lp.memLp V)),← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro c _
  obtain ⟨ha,hb⟩ := M.cell_inside c.val (List.mem_toFinset.mp c.property)
  have left := M.coordinateDerivative_cellPolynomial_internal p W hW c
  have val := he.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb)))
  have ibp := SpatialInterval.h10_polynomial_cellIBP_internal v e hc he c.val.left c.val.right ha c.val.left_lt_right hb (hz c).1 (hz c).2 (q c).derivative
  rw [intervalIntegral.integral_of_le c.val.left_lt_right.le,intervalIntegral.integral_of_le c.val.left_lt_right.le,
    integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo] at ibp
  refine (integral_congr_ae (left.mono fun t ht => congrArg (· * DV t) ht)).trans (ibp.trans ?_)
  exact congrArg Neg.neg (integral_congr_ae (((hl c).mul val).symm))

end SpaceTimeOptimality.Optimality
