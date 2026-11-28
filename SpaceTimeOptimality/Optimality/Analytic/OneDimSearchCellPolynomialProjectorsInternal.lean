module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellLaplacianInternal
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.RingTheory.Polynomial.DegreeLT

/-! The physical scalar polynomial and gradient spaces for interval search weights. -/

public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

namespace SpatialInterval

/-- Evaluate a real polynomial in the physical coordinate and take its L² class. -/
noncomputable def searchPolynomialEvalInternal (T : SpatialInterval) :
    ℝ[X] →ₗ[ℝ] Lp ℝ 2 (volume.restrict T.oneDimClosedCell) where
  toFun q := (T.polynomial_memLp_closedCell q).toLp _
  map_add' q r := by
    apply Lp.ext
    filter_upwards [(T.polynomial_memLp_closedCell (q+r)).coeFn_toLp,
      (T.polynomial_memLp_closedCell q).coeFn_toLp,
      (T.polynomial_memLp_closedCell r).coeFn_toLp,
      Lp.coeFn_add ((T.polynomial_memLp_closedCell q).toLp _) ((T.polynomial_memLp_closedCell r).toLp _)]
      with x h hq hr ha
    exact h.trans (by rw [Polynomial.eval_add,ha,Pi.add_apply,hq,hr])
  map_smul' c q := by
    apply Lp.ext
    filter_upwards [(T.polynomial_memLp_closedCell (c • q)).coeFn_toLp,
      (T.polynomial_memLp_closedCell q).coeFn_toLp,
      Lp.coeFn_smul c ((T.polynomial_memLp_closedCell q).toLp _)] with x h hq hc
    exact h.trans (by rw [RingHom.id_apply,Polynomial.eval_smul,hc,Pi.smul_apply,hq])

theorem searchPolynomialEvalInternal_ae (T : SpatialInterval) (q : ℝ[X]) :
    ⇑(T.searchPolynomialEvalInternal q) =ᵐ[volume.restrict T.oneDimClosedCell] fun y => q.eval (y 0) :=
  (T.polynomial_memLp_closedCell q).coeFn_toLp

/-- The image of degree-at-most-p values or first derivatives, in physical coordinates. -/
noncomputable def searchCellPolynomialMapInternal (T : SpatialInterval) (p : ℕ) (gradient : Bool) :
    degreeLT ℝ (p+1) →ₗ[ℝ] Lp ℝ 2 (volume.restrict T.oneDimClosedCell) :=
  if gradient then T.searchPolynomialEvalInternal.comp (Polynomial.derivative.comp (degreeLT ℝ (p+1)).subtype)
  else T.searchPolynomialEvalInternal.comp (degreeLT ℝ (p+1)).subtype

/-- The value-space range is made of the physical coordinate polynomial evaluations. -/
theorem searchCellPolynomialMapInternal_value_ae (T : SpatialInterval) (p : ℕ) (q : degreeLT ℝ (p+1)) :
    ⇑(T.searchCellPolynomialMapInternal p false q) =ᵐ[volume.restrict T.oneDimClosedCell]
      fun y => q.val.eval (y 0) :=
  T.searchPolynomialEvalInternal_ae q.val

/-- The gradient-space range consists of the classical first derivatives in the physical coordinate. -/
theorem searchCellPolynomialMapInternal_gradient_ae (T : SpatialInterval) (p : ℕ) (q : degreeLT ℝ (p+1)) :
    ⇑(T.searchCellPolynomialMapInternal p true q) =ᵐ[volume.restrict T.oneDimClosedCell]
      fun y => deriv (fun x : ℝ => q.val.eval x) (y 0) := by
  change ⇑(T.searchPolynomialEvalInternal q.val.derivative) =ᵐ[volume.restrict T.oneDimClosedCell] _
  simpa only [Polynomial.deriv] using T.searchPolynomialEvalInternal_ae q.val.derivative

/-- The pointwise spatial orthogonal projection used by the interval coarsening score. -/
noncomputable def searchCellProjectorInternal (T : SpatialInterval) (p : ℕ) (gradient : Bool) :
    Lp ℝ 2 (volume.restrict T.oneDimClosedCell) →L[ℝ] Lp ℝ 2 (volume.restrict T.oneDimClosedCell) :=
  (T.searchCellPolynomialMapInternal p gradient).range.starProjection

theorem searchCellProjectorInternal_spec (T : SpatialInterval) (p : ℕ) (gradient : Bool)
    (f : Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) :
    T.searchCellProjectorInternal p gradient f ∈ (T.searchCellPolynomialMapInternal p gradient).range ∧
    f - T.searchCellProjectorInternal p gradient f ∈ (T.searchCellPolynomialMapInternal p gradient).rangeᗮ :=
  ⟨Submodule.starProjection_apply_mem _ _,Submodule.sub_starProjection_mem_orthogonal _⟩

theorem searchCellProjectorInternal_fixes (T : SpatialInterval) (p : ℕ) (gradient : Bool)
    (q : degreeLT ℝ (p+1)) :
    T.searchCellProjectorInternal p gradient (T.searchCellPolynomialMapInternal p gradient q) =
      T.searchCellPolynomialMapInternal p gradient q :=
  Submodule.starProjection_eq_self_iff.mpr ⟨q,rfl⟩

/-- Comparison with any physical value or gradient polynomial of the given degree. -/
theorem searchCellProjector_error_le_internal (T : SpatialInterval) (p : ℕ) (d : Bool)
    (f : Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) (q : degreeLT ℝ (p+1)) :
    ‖f-T.searchCellProjectorInternal p d f‖ ≤ ‖f-T.searchCellPolynomialMapInternal p d q‖ := by
  let S := (T.searchCellPolynomialMapInternal p d).range
  let a : S := ⟨T.searchCellPolynomialMapInternal p d q,⟨q,rfl⟩⟩
  have hb : BddBelow (Set.range (fun z : S => ‖f-z.val‖)) := ⟨0,by
    rintro _ ⟨z,rfl⟩
    exact norm_nonneg _⟩
  exact (Submodule.starProjection_minimal (U:=S) f).le.trans (ciInf_le hb a)

end SpatialInterval

end SpaceTimeOptimality.Optimality
