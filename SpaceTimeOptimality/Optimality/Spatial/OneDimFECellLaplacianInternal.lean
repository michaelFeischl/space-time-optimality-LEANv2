module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellPolynomialCharacterization
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellCompact
public import Mathlib.Analysis.Calculus.Deriv.Polynomial
public import Mathlib.MeasureTheory.Function.L2Space

/-! Spatial Laplacian of a conforming finite element on one physical interval leaf. -/

@[expose] public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M)
    (T : {c : SpatialInterval // c ∈ M.cells})

/-- The second derivative in the physical coordinate of the FE cell polynomial. -/
noncomputable def oneDimFECellLaplacianPolynomialInternal : ℝ[X] :=
  (oneDimFECellPolynomial domain rootCount p M u hu T).val.derivative.derivative

private theorem natDegree_le_of_degreeLT_succ {d : ℕ} (q : degreeLT ℝ (d + 1)) :
    q.val.natDegree ≤ d := by
  by_cases hz : q.val = 0
  · simp [hz]
  · exact Nat.le_of_lt_succ ((natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp q.property))

theorem oneDimFECellLaplacianPolynomialInternal_natDegree :
    (oneDimFECellLaplacianPolynomialInternal domain rootCount p M u hu T).natDegree ≤ p.val - 2 := by
  let q := oneDimFECellPolynomial domain rootCount p M u hu T
  change q.val.derivative.derivative.natDegree ≤ p.val - 2
  have hq := natDegree_le_of_degreeLT_succ q
  have hd := natDegree_derivative_le q.val
  have hdd := natDegree_derivative_le q.val.derivative
  omega

theorem SpatialInterval.polynomial_memLp_closedCell (T : SpatialInterval) (q : ℝ[X]) :
    MemLp (fun y : EuclideanSpace ℝ (Fin 1) => q.eval (y 0)) 2
      (volume.restrict T.oneDimClosedCell) := by
  have hcont : Continuous (fun y : EuclideanSpace ℝ (Fin 1) => q.eval (y 0)) :=
    q.continuous.comp (PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 => ℝ) 0)
  exact (memLp_two_iff_integrable_sq hcont.aestronglyMeasurable).mpr
    ((hcont.pow 2).continuousOn.integrableOn_compact T.oneDimClosedCell_isCompact)

/-- The elementwise Laplacian as a scalar L² class on the physical closed cell. -/
noncomputable def oneDimFECellLaplacianLpInternal :
    Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell) :=
  (T.val.polynomial_memLp_closedCell
    (oneDimFECellLaplacianPolynomialInternal domain rootCount p M u hu T)).toLp _

theorem oneDimFECellLaplacianLpInternal_ae :
    ⇑(oneDimFECellLaplacianLpInternal domain rootCount p M u hu T)
      =ᵐ[volume.restrict T.val.oneDimClosedCell] fun y =>
      (oneDimFECellLaplacianPolynomialInternal domain rootCount p M u hu T).eval (y 0) :=
  MemLp.coeFn_toLp _

/-- Any actual FE polynomial representative gives the same cellwise second
classical derivative, evaluated on the physical cell measure. -/
theorem oneDimFECellLaplacianInternal_eq_of_rep
    (q : degreeLT ℝ (p.val + 1))
    (hq : ∀ᵐ y ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict T.val.oneDimClosedCell),
        (let f : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
         f y) = q.val.eval (y 0)) :
    oneDimFECellLaplacianPolynomialInternal domain rootCount p M u hu T = q.val.derivative.derivative ∧
    (⇑(oneDimFECellLaplacianLpInternal domain rootCount p M u hu T)
      =ᵐ[volume.restrict T.val.oneDimClosedCell] fun y =>
        deriv (fun x : ℝ => deriv (fun s : ℝ => q.val.eval s) x) (y 0)) := by
  rw [(oneDimFECellPolynomial_iff domain rootCount p M u hu T q).mpr hq]
  refine ⟨rfl, ?_⟩
  simpa only [Polynomial.deriv, oneDimFECellLaplacianPolynomialInternal] using
    (oneDimFECellLaplacianLpInternal_ae domain rootCount p M u hu T)

theorem oneDimFECellLaplacianPolynomialInternal_eq_zero_of_degree_one (hp : p.val = 1) :
    oneDimFECellLaplacianPolynomialInternal domain rootCount p M u hu T = 0 := by
  let q := oneDimFECellPolynomial domain rootCount p M u hu T
  have hq := natDegree_le_of_degreeLT_succ q
  exact iterate_derivative_eq_zero (p := q.val) (x := 2) (by omega)

theorem oneDimFECellLaplacianLpInternal_eq_zero_of_degree_one (hp : p.val = 1) :
    oneDimFECellLaplacianLpInternal domain rootCount p M u hu T = 0 := by
  apply Lp.ext
  refine (oneDimFECellLaplacianLpInternal_ae domain rootCount p M u hu T).trans ?_
  rw [oneDimFECellLaplacianPolynomialInternal_eq_zero_of_degree_one domain rootCount p M u hu T hp]
  filter_upwards [Lp.coeFn_zero ℝ 2 (volume.restrict T.val.oneDimClosedCell)] with y hy
  simpa only [eval_zero, Pi.zero_apply] using hy.symm

end SpaceTimeOptimality.Optimality
