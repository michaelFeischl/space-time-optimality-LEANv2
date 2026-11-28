module

public import SpaceTimeOptimality.Optimality.Semantics.TimeSlabLength
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Analysis.Normed.Operator.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-! Conditional comparison of the same spectral and literal practical penalties. -/
public section
open Set Polynomial
namespace SpaceTimeOptimality.Optimality

private theorem scalarPolynomial_eval
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L : E →L[ℝ] ℝ) (P : PolynomialModule ℝ E) (t : ℝ) :
    (PolynomialModule.equivPolynomial (PolynomialModule.map ℝ L.toLinearMap P)).eval t =
      L (PolynomialModule.eval t P) := by
  have h (Q : PolynomialModule ℝ ℝ) :
      (PolynomialModule.equivPolynomial Q).eval t = PolynomialModule.eval t Q := by
    simp only [Polynomial.eval_eq_sum,PolynomialModule.eval]
    change Q.coeff.sum (fun n z => z*t^n) = Q.coeff.sum (fun n z => t^n • z)
    simp only [smul_eq_mul,mul_comm]
  exact (h _).trans (PolynomialModule.eval_map ℝ L.toLinearMap P t)

private theorem filtered_coordinates_le
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    (eig : ι → ℝ) (heig : ∀ m, 0 ≤ eig m) (c : ι → E →L[ℝ] ℝ)
    (hnorm : ∀ z : E, ‖z‖^2 = ∑ m, eig m * (c m z)^2)
    (l : ℝ) (hl : 0 ≤ l) (z : E) (keep : ι → Prop) [DecidablePred keep] :
    (∑ m, if keep m then eig m*l*(c m z)^2 else 0) ≤ l*‖z‖^2 := by
  calc
    _ ≤ ∑ m, eig m*l*(c m z)^2 := by
      apply Finset.sum_le_sum
      intro m _
      split
      · exact le_rfl
      · exact mul_nonneg (mul_nonneg (heig m) hl) (sq_nonneg _)
    _ = _ := by
      rw [hnorm,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro m _
      ring

/-- Conditional internal helper for the actual existing basis characterization.
The same modal penalties are bounded by the literal initial/adjacent norm terms,
without a dimension, eigenvalue, interval-count or grading factor. -/
theorem heatSpectral_penalty_practical_le_internal
    {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [Fintype ι]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T)
    (eig : ι → ℝ) (heig : ∀ m, 0 ≤ eig m) (c : ι → E →L[ℝ] ℝ)
    (hnorm : ∀ z : E, ‖z‖^2 = ∑ m, eig m * (c m z)^2)
    (B : Fin I.slabCount → PolynomialModule ℝ E) (x : E) :
    let b := fun m i => PolynomialModule.equivPolynomial
      (PolynomialModule.map ℝ (c m).toLinearMap (B i))
    let sL : Fin (I.slabCount+1) → ℝ := Fin.cases 0 I.slabLength
    let sR : Fin (I.slabCount+1) → ℝ := Fin.lastCases 0 I.slabLength
    let bL := fun m => (Fin.cases (c m x)
      (fun i => (b m i).eval (I.cut i.succ)) : Fin (I.slabCount+1) → ℝ)
    let bR := fun m => (Fin.lastCases 0
      (fun i => (b m i).eval (I.cut i.castSucc)) : Fin (I.slabCount+1) → ℝ)
    let penalty := fun m =>
      (if 1 ≤ (eig m) * I.slabLength ⟨0,I.slabCount_pos⟩ then
        (eig m) * I.slabLength ⟨0,I.slabCount_pos⟩ *
          (c m x - (b m ⟨0,I.slabCount_pos⟩).eval 0)^2 else 0) +
      ∑ z : Fin (I.slabCount+1),
        if 1 ≤ (eig m)*sL z ∧ 1 ≤ (eig m)*sR z then
          (eig m) * min (sL z) (sR z) * (bL m z - bR m z)^2 else 0
    (∑ m, penalty m) ≤
      I.slabLength ⟨0,I.slabCount_pos⟩ *
        ‖x - PolynomialModule.eval 0 (B ⟨0,I.slabCount_pos⟩)‖^2 +
      ∑ i : Fin I.slabCount,
        if hi : i.val+1 < I.slabCount then
          min (I.slabLength i) (I.slabLength ⟨i.val+1,hi⟩) *
            ‖PolynomialModule.eval (I.cut i.succ) (B i) -
              PolynomialModule.eval (I.cut i.succ) (B ⟨i.val+1,hi⟩)‖^2
        else 0 := by
  classical
  intro b sL sR bL bR penalty
  let initial := fun m =>
    if 1 ≤ eig m*I.slabLength ⟨0,I.slabCount_pos⟩ then
      eig m*I.slabLength ⟨0,I.slabCount_pos⟩ *
        (c m x-(b m ⟨0,I.slabCount_pos⟩).eval 0)^2 else 0
  let jump := fun m (z : Fin (I.slabCount+1)) =>
    if 1 ≤ eig m*sL z ∧ 1 ≤ eig m*sR z then
      eig m*min (sL z) (sR z)*(bL m z-bR m z)^2 else 0
  let practical := fun i : Fin I.slabCount =>
    if hi : i.val+1 < I.slabCount then
      min (I.slabLength i) (I.slabLength ⟨i.val+1,hi⟩) *
        ‖PolynomialModule.eval (I.cut i.succ) (B i) -
          PolynomialModule.eval (I.cut i.succ) (B ⟨i.val+1,hi⟩)‖^2
    else 0
  have hlen (i : Fin I.slabCount) : 0 ≤ I.slabLength i := by
    change 0 ≤ I.cut i.succ-I.cut i.castSucc
    exact sub_nonneg.mpr (I.cut_strictMono i.castSucc_lt_succ).le
  have hfirst : (∑ m, initial m) ≤ I.slabLength ⟨0,I.slabCount_pos⟩ *
      ‖x-PolynomialModule.eval 0 (B ⟨0,I.slabCount_pos⟩)‖^2 := by
    simpa only [initial,b,scalarPolynomial_eval,map_sub] using
      filtered_coordinates_le eig heig c hnorm (I.slabLength ⟨0,I.slabCount_pos⟩)
        (hlen _) (x-PolynomialModule.eval 0 (B ⟨0,I.slabCount_pos⟩))
        (fun m => 1 ≤ eig m*I.slabLength ⟨0,I.slabCount_pos⟩)
  have h10 : ¬ (1 : ℝ) ≤ 0 := not_le_of_gt zero_lt_one
  have hleft (m : ι) : jump m 0 = 0 := by
    simp only [jump,sL,Fin.cases_zero,mul_zero,h10,false_and,ite_false]
  have hright (m : ι) : jump m (Fin.last I.slabCount) = 0 := by
    simp only [jump,sR,Fin.lastCases_last,mul_zero,h10,and_false,ite_false]
  have hinterior (i : Fin I.slabCount) : (∑ m, jump m i.succ) ≤ practical i := by
    by_cases hi : i.val+1 < I.slabCount
    · let next : Fin I.slabCount := ⟨i.val+1,hi⟩
      have hij : i.succ = next.castSucc := Fin.ext rfl
      have hsL : sL i.succ = I.slabLength i := rfl
      have hsR : sR i.succ = I.slabLength next := by
        rw [hij]
        simp only [sR,Fin.lastCases_castSucc]
      have hbL (m : ι) : bL m i.succ = (b m i).eval (I.cut i.succ) := rfl
      have hbR (m : ι) : bR m i.succ = (b m next).eval (I.cut i.succ) := by
        rw [hij]
        simp only [bR,Fin.lastCases_castSucc]
      dsimp only [practical]
      rw [dite_eq_left hi]
      change (∑ m, jump m i.succ) ≤ min (I.slabLength i) (I.slabLength next) *
        ‖PolynomialModule.eval (I.cut i.succ) (B i) -
          PolynomialModule.eval (I.cut i.succ) (B next)‖^2
      simpa only [jump,hsL,hsR,hbL,hbR,b,scalarPolynomial_eval,map_sub] using
        filtered_coordinates_le eig heig c hnorm
          (min (I.slabLength i) (I.slabLength next)) (le_min (hlen i) (hlen next))
          (PolynomialModule.eval (I.cut i.succ) (B i)-PolynomialModule.eval (I.cut i.succ) (B next))
          (fun m => 1 ≤ eig m*I.slabLength i ∧ 1 ≤ eig m*I.slabLength next)
    · have hilast : i.succ = Fin.last I.slabCount := by
        apply Fin.ext
        have hilt := i.isLt
        simp only [Fin.val_succ,Fin.val_last]
        omega
      simp only [practical,dite_eq_right hi,hilast,hright,Finset.sum_const_zero,le_refl]
  change (∑ m, (initial m + ∑ z, jump m z)) ≤
    I.slabLength ⟨0,I.slabCount_pos⟩ *
      ‖x-PolynomialModule.eval 0 (B ⟨0,I.slabCount_pos⟩)‖^2 + ∑ i, practical i
  rw [Finset.sum_add_distrib]
  apply add_le_add hfirst
  rw [Finset.sum_comm,Fin.sum_univ_succ]
  simp only [hleft,Finset.sum_const_zero,zero_add]
  exact Finset.sum_le_sum (fun i _ => hinterior i)

end SpaceTimeOptimality.Optimality
