module

public import SpaceTimeOptimality.Optimality.Spatial.NVBPlane
public import Mathlib.Algebra.Polynomial.BigOperators
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-! A scalar physical bivariate polynomial can be recovered from a
fixed finite family of contractions about any point, uniformly in its cell. -/

@[expose] public section

open Set Polynomial

namespace SpaceTimeOptimality.Optimality

private noncomputable def radialLine (c x : NVBPlane) (q : MvPolynomial (Fin 2) ℝ) : ℝ[X] :=
  q.eval₂ C (fun j => C (c j)+C (x j-c j)*X)

private theorem radialLine_eval (c x : NVBPlane) (q : MvPolynomial (Fin 2) ℝ) (s : ℝ) :
    (radialLine c x q).eval s=MvPolynomial.eval (fun j => AffineMap.lineMap c x s j) q := by
  unfold radialLine
  change (evalRingHom s) _=_
  rw [MvPolynomial.eval₂_comp_left,show (evalRingHom s).comp C=RingHom.id ℝ from RingHom.ext (by simp)]
  change MvPolynomial.eval _ q=_
  apply congrArg (fun g : Fin 2 → ℝ => MvPolynomial.eval g q)
  funext j
  rw [AffineMap.lineMap_apply_module']
  simp [Function.comp_apply,PiLp.add_apply,PiLp.smul_apply,PiLp.sub_apply,smul_eq_mul]
  ring

private theorem radialLine_degree (c x : NVBPlane) (q : MvPolynomial (Fin 2) ℝ) :
    (radialLine c x q).natDegree≤q.totalDegree := by
  let P := fun j : Fin 2 => C (c j)+C (x j-c j)*X
  have hd (j) : (P j).natDegree≤1 :=
    natDegree_add_le_of_le (show (C (c j)).natDegree≤1 by simp) ((natDegree_C_mul_le _ _).trans natDegree_X_le)
  change (q.eval₂ C P).natDegree≤_
  rw [MvPolynomial.eval₂_eq]
  apply natDegree_sum_le_of_forall_le
  intro m hm
  apply (natDegree_C_mul_le _ _).trans
  apply (natDegree_prod_le ..).trans
  exact (Finset.sum_le_sum (fun j _ => (natDegree_pow_le_of_le (m j) (hd j)).trans_eq (Nat.mul_one _))).trans
    (MvPolynomial.le_totalDegree hm)

/-- Fixed sample points strictly inside the concentric half triangle.
The weights reproduce all physical bivariate polynomials of degree ≤p. -/
theorem planeNVBCellBubble_radialSampling_internal (p : ℕ) :
    ∃ (s w : Fin (p+1) → ℝ),(∀ i,0<s i ∧ s i≤1/2) ∧
      ∀ (q : MvPolynomial (Fin 2) ℝ),q.totalDegree≤p → ∀ c x : NVBPlane,
      MvPolynomial.eval (fun j => x j) q=
        ∑ i,w i*MvPolynomial.eval (fun j => AffineMap.lineMap c x (s i) j) q := by
  classical
  let d : ℝ := 2*((p:ℝ)+1)
  have hd : 0<d := by dsimp [d]; positivity
  let s := fun i : Fin (p+1) => ((i.val:ℝ)+1)/d
  have hs (i) : 0<s i ∧ s i≤1/2 := by
    refine ⟨div_pos (by positivity) hd,(div_le_iff₀ hd).mpr ?_⟩
    have hle : (i.val:ℝ)≤p := by exact_mod_cast (show i.val≤p from Nat.le_of_lt_succ i.isLt)
    dsimp [d]
    linarith
  have inj : Function.Injective s := by
    intro i l hil
    have h := (div_left_inj₀ hd.ne').mp hil
    apply Fin.ext
    exact_mod_cast (add_right_cancel h : (i.val:ℝ)=l.val)
  let w := fun i => (Lagrange.basis Finset.univ s i).eval 1
  refine ⟨s,w,hs,?_⟩
  intro q hq c x
  let P := radialLine c x q
  have hdeg : P.degree<((p+1:ℕ):WithBot ℕ) :=
    degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr (Nat.lt_succ_of_le ((radialLine_degree c x q).trans hq)))
  have hI : P=Lagrange.interpolate Finset.univ s (fun i => P.eval (s i)) :=
    Lagrange.eq_interpolate inj.injOn (by simpa using hdeg)
  have he : P.eval 1=∑ i,w i*P.eval (s i) := by
    conv_lhs => rw [hI]
    simp only [Lagrange.interpolate_apply,eval_finsetSum,eval_mul,eval_C,w,mul_comm]
  calc
    _ = P.eval 1 := by rw [show P.eval 1=_ from radialLine_eval c x q 1,AffineMap.lineMap_apply_one]
    _ = _ := he.trans (Finset.sum_congr rfl fun i _ => congrArg (w i*·) (radialLine_eval c x q (s i)))

/-- Restrict the physical polynomial to any affine line with its degree preserved. -/
theorem planeNVBCellBubble_exists_linePolynomial_internal (c x : NVBPlane) (q : MvPolynomial (Fin 2) ℝ) :
    ∃ P : ℝ[X],P.natDegree≤q.totalDegree ∧ ∀ s,P.eval s=MvPolynomial.eval (fun j => AffineMap.lineMap c x s j) q :=
  ⟨radialLine c x q,radialLine_degree c x q,radialLine_eval c x q⟩

end SpaceTimeOptimality.Optimality
