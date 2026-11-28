module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleRadialSamplingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleZeroExtensionTestInternal

/-! The physical bubble times a degree-p bivariate polynomial restricts
to degree at most p+3 on every affine ray in the plane. -/

public section

open Set Polynomial
open scoped ContDiff

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem cellBubble_eval_smooth_internal (q : MvPolynomial (Fin 2) ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q) := by
  induction q using MvPolynomial.induction_on with
  | C c => simpa using (contDiff_const : ContDiff ℝ (⊤ : ℕ∞) (fun _ : NVBPlane => c))
  | add q r hq hr => simpa only [map_add] using hq.add hr
  | mul_X q i hq =>
    have h : ContDiff ℝ (⊤ : ℕ∞) (fun x : NVBPlane => x i) := (EuclideanSpace.proj i : NVBPlane →L[ℝ] ℝ).contDiff
    simpa only [map_mul,MvPolynomial.eval_X] using hq.mul h

theorem cellBubble_mul_linePolynomial_internal (t : TwoDimNVBTriangle) (q : MvPolynomial (Fin 2) ℝ)
    (c x : NVBPlane) :
    ∃ P : ℝ[X], P.natDegree≤q.totalDegree+3 ∧ ∀ s,
      P.eval s=t.cellBubbleInternal (AffineMap.lineMap c x s) *
        MvPolynomial.eval (fun j => AffineMap.lineMap c x s j) q := by
  obtain ⟨Q,hQ,eQ⟩ := planeNVBCellBubble_exists_linePolynomial_internal c x q
  let b := t.facetBasisInternal
  let F := fun i => C (b.coord i c)+C (b.coord i x - b.coord i c)*X
  have deg (i) : (F i).natDegree≤1 :=
    natDegree_add_le_of_le (show (C (b.coord i c)).natDegree≤1 by simp)
      ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  have eqv (i s) : (F i).eval s=b.coord i (AffineMap.lineMap c x s) := by
    rw [(b.coord i).apply_lineMap,AffineMap.lineMap_apply_module']
    simp [F,smul_eq_mul]
    ring
  refine ⟨(∏ i,F i)*Q, (natDegree_mul_le ..).trans ?_,?_⟩
  · have hb : (∏ i,F i).natDegree≤3 := (natDegree_prod_le ..).trans
      ((Finset.sum_le_sum (fun i _ => deg i)).trans_eq (by simp))
    omega
  · intro s
    rw [eval_mul,eval_prod,eQ]
    simp only [eqv,cellBubbleInternal,b]

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
