module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSearchPolynomialInverseInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestTwoToOneGraded
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauFaceJumpOnSlabInternal

/-! Inverse estimates for the actual FE Laplacian and signed jump. At an interior
face the sum of both estimator weights depends on the ratio of the incident
physical lengths. The bound is uniform on two-to-one graded interval forests. -/

@[expose] public section

open MeasureTheory Set Polynomial
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (p : {n : ℕ // 1 ≤ n}) (M : OneDimForestMesh domain roots)
    (u : oneDimConformingFESpaceSubmodule domain roots p M)

/-- Integral of the squared physical derivative of the selected cell polynomial. -/
noncomputable def oneDimFECellDerivativeEnergyInternal
    (T : {c : SpatialInterval // c ∈ M.cells}) : ℝ :=
  let q := oneDimFECellPolynomialLinearInternal domain roots p M T u
  ∫ x in T.val.oneDimClosedCell, (q.val.derivative.eval (x 0))^2 ∂volume

private theorem derivative_degree (q : degreeLT ℝ (p.val + 1)) :
    q.val.derivative.natDegree ≤ p.val - 1 := by
  by_cases hz : q.val = 0
  · simp [hz]
  have hd := (natDegree_lt_iff_degree_lt hz).mpr (mem_degreeLT.mp q.property)
  have h := natDegree_derivative_le q.val
  omega

/-- The true FE Laplacian has the physical cell inverse estimate. -/
theorem oneDimFECellLaplacian_sq_le_derivativeEnergy_internal
    (T : {c : SpatialInterval // c ∈ M.cells}) :
    (T.val.right - T.val.left)^2 * ‖oneDimFECellLaplacianContinuousLinearInternal domain roots p M T u‖^2 ≤
      heatTemporalInverseSquaredConstantInternal (p.val - 1) * oneDimFECellDerivativeEnergyInternal p M u T := by
  let q := oneDimFECellPolynomialLinearInternal domain roots p M T u
  let A := oneDimFECellLaplacianContinuousLinearInternal domain roots p M T u
  have he : ⇑A =ᵐ[volume.restrict T.val.oneDimClosedCell] fun y => q.val.derivative.derivative.eval (y 0) :=
    oneDimFECellLaplacianLpInternal_ae domain roots p M u.val _ T
  have hn : ‖A‖^2 = ∫ x in T.val.oneDimClosedCell, (q.val.derivative.derivative.eval (x 0))^2 ∂volume := by
    rw [← real_inner_self_eq_norm_sq A,L2.inner_def]
    apply integral_congr_ae
    filter_upwards [he] with x hx
    rw [real_inner_self_eq_norm_sq,hx,Real.norm_eq_abs,sq_abs]
  exact (congrArg ((T.val.right - T.val.left)^2 * ·) hn).le.trans
    (T.val.polynomial_derivative_sq_integral_le_cell_energy (p.val-1) q.val.derivative (derivative_degree p q))

/-- Both cell weights at a common face are charged to the actual adjacent
polynomials. The ratio bound may be chosen separately for every face. -/
theorem oneDimFEFaceJump_pairWeight_le_derivativeEnergy_internal
    (x : {y : ℝ // y ∈ M.interiorFaceCoordinates})
    (L R : {c : SpatialInterval // c ∈ M.cells}) (hL : L.val.right = x.val) (hR : R.val.left = x.val)
    (ρ : ℝ) (hρ : 0 ≤ ρ) (hLR : L.val.right-L.val.left ≤ ρ*(R.val.right-R.val.left))
    (hRL : R.val.right-R.val.left ≤ ρ*(L.val.right-L.val.left)) :
    ((L.val.right-L.val.left)+(R.val.right-R.val.left)) *
      (oneDimFEFaceJumpContinuousLinearInternal domain roots p M x u)^2 ≤
      2*(1+ρ)*(p.val:ℝ)^2*(oneDimFECellDerivativeEnergyInternal p M u L + oneDimFECellDerivativeEnergyInternal p M u R) := by
  let l := L.val.right-L.val.left
  let r := R.val.right-R.val.left
  let q := (oneDimFECellPolynomialLinearInternal domain roots p M L u).val.derivative
  let s := (oneDimFECellPolynomialLinearInternal domain roots p M R u).val.derivative
  have htL := L.val.polynomial_right_trace_sq_le_cell_energy (p.val-1) q (derivative_degree p _)
  have htR := R.val.polynomial_left_trace_sq_le_cell_energy (p.val-1) s (derivative_degree p _)
  have hp : ((p.val-1:ℕ):ℝ)+1 = p.val := by rw [Nat.cast_sub p.property]; simp
  rw [show q.eval L.val.right = q.eval x.val from congrArg q.eval hL,hp] at htL
  rw [show s.eval R.val.left = s.eval x.val from congrArg s.eval hR,hp] at htR
  change l*(q.eval x.val)^2 ≤ (p.val:ℝ)^2 * oneDimFECellDerivativeEnergyInternal p M u L at htL
  change r*(s.eval x.val)^2 ≤ (p.val:ℝ)^2 * oneDimFECellDerivativeEnergyInternal p M u R at htR
  have hsum : 0 ≤ l+r := add_nonneg (sub_nonneg.mpr L.val.left_lt_right.le) (sub_nonneg.mpr R.val.left_lt_right.le)
  have hcoef : 0 ≤ 1+ρ := add_nonneg zero_le_one hρ
  have hleft : l+r ≤ (1+ρ)*l := by linarith only [show r ≤ ρ*l from hRL]
  have hright : l+r ≤ (1+ρ)*r := by linarith only [show l ≤ ρ*r from hLR]
  have hcharge {w z E : ℝ} (hw : l+r ≤ (1+ρ)*w) (ht : w*z^2 ≤ (p.val:ℝ)^2*E) :
      (l+r)*z^2 ≤ (1+ρ)*((p.val:ℝ)^2*E) := by
    calc
      _ ≤ ((1+ρ)*w)*z^2 := mul_le_mul_of_nonneg_right hw (sq_nonneg _)
      _ = (1+ρ)*(w*z^2) := mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left ht hcoef
  have htri : (q.eval x.val-s.eval x.val)^2 ≤ 2*((q.eval x.val)^2+(s.eval x.val)^2) := by
    nlinarith only [sq_nonneg (q.eval x.val+s.eval x.val)]
  rw [oneDimFEFaceJumpContinuousLinearInternal_apply domain roots p M x u L R hL hR]
  calc
    (l+r)*(q.eval x.val-s.eval x.val)^2 ≤ (l+r)*(2*((q.eval x.val)^2+(s.eval x.val)^2)) :=
      mul_le_mul_of_nonneg_left htri hsum
    _ = 2*((l+r)*(q.eval x.val)^2+(l+r)*(s.eval x.val)^2) := by ring
    _ ≤ _ := by
      have h := add_le_add (hcharge hleft htL) (hcharge hright htR)
      linarith only [h]

/-- On a two-to-one graded mesh the two-sided face charge is bounded by six
times the squared spatial degree times the two incident derivative energies. -/
theorem oneDimFEFaceJump_graded_pairWeight_le_internal
    (hG : M.IsTwoToOneGraded) (x : {y : ℝ // y ∈ M.interiorFaceCoordinates})
    (L R : {c : SpatialInterval // c ∈ M.cells}) (hL : L.val.right = x.val) (hR : R.val.left = x.val) :
    ((L.val.right-L.val.left)+(R.val.right-R.val.left)) *
      (oneDimFEFaceJumpContinuousLinearInternal domain roots p M x u)^2 ≤
      6*(p.val:ℝ)^2*(oneDimFECellDerivativeEnergyInternal p M u L + oneDimFECellDerivativeEnergyInternal p M u R) := by
  obtain ⟨hl,hr⟩ := hG L.val R.val ⟨L.property,R.property,Or.inl (hL.trans hR.symm)⟩
  simpa only [show 2*(1+(2:ℝ))=6 by norm_num] using
    oneDimFEFaceJump_pairWeight_le_derivativeEnergy_internal p M u x L R hL hR 2 (by norm_num) hl hr

end SpaceTimeOptimality.Optimality
