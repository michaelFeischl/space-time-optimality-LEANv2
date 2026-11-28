module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointEndpointRootsInternal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! Injectivity of the transpose of the piecewise polynomial moment and
outgoing trace map in the construction of the alternative Radau tests. -/

public section

open Set MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem sum_roots_on_children_le (s : ℕ) (c : Fin (s+2) → ℝ) (hc : StrictMono c) (r : Multiset ℝ) :
    (∑ i : Fin (s+1), (r.filter (fun t => t∈Ioo (c i.castSucc) (c i.succ))).card) ≤ r.card := by
  classical
  let inside (i : Fin (s+1)) (t : ℝ) := t∈Ioo (c i.castSucc) (c i.succ)
  have dis (x : ℝ) (i j : Fin (s+1)) (hi : inside i x) (hj : inside j x) : i=j := by
    rcases lt_trichotomy i j with h | h | h
    · have hidx : i.succ ≤ j.castSucc := h
      exact False.elim (not_lt_of_ge (hc.monotone hidx) (hj.1.trans hi.2))
    · exact h
    · have hidx : j.succ ≤ i.castSucc := h
      exact False.elim (not_lt_of_ge (hc.monotone hidx) (hi.1.trans hj.2))
  have one (x : ℝ) : (∑ i : Fin (s+1), if inside i x then 1 else 0) ≤ (1 : ℕ) := by
    rw [Finset.sum_boole]
    exact Finset.card_le_one.mpr (fun i hi j hj => dis x i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
  induction r using Multiset.induction_on with
  | empty => simp
  | cons x r ih =>
    have h (i : Fin (s+1)) :
        ((x::ₘr).filter (inside i)).card = (if inside i x then 1 else 0) + (r.filter (inside i)).card := by
      by_cases h : inside i x <;> simp [h,Nat.add_comm]
    change (∑ i, ((x::ₘr).filter (inside i)).card) ≤ _
    simp_rw [h]
    rw [Finset.sum_add_distrib,Multiset.card_cons]
    exact (Nat.add_le_add (one x) ih).trans_eq (Nat.add_comm _ _)

/-- If a degree-k polynomial and scalar annihilate every piecewise degree-
(k−2) test moment plus the outgoing trace, both vanish. The number of
children is the only numerical constraint. -/
theorem heatRadauAdjointEndpoint_annihilator_internal (k s : ℕ) (hk : 2≤k)
    (hcount : k<s*(k-1)+(k-2)) (c : Fin (s+2) → ℝ) (hc : StrictMono c)
    (p : ℝ[X]) (hp : p.natDegree≤k) (α : ℝ)
    (h : ∀ q : Fin (s+1) → ℝ[X], (∀ i, (q i).natDegree≤k-2) →
      (∑ i : Fin (s+1), ∫ t in c i.castSucc..c i.succ, p.eval t*(q i).eval t) +
        α*(q (Fin.last s)).eval (c (Fin.last s).succ) = 0) : p=0 ∧ α=0 := by
  classical
  let endI := Fin.last s
  let endT := c endI.succ
  have hlocal (i : Fin (s+1)) (q : ℝ[X]) (hq : q.natDegree≤k-2) :
      (∫ t in c i.castSucc..c i.succ, p.eval t*q.eval t) + (if i=endI then α*q.eval endT else 0)=0 := by
    let F (l : Fin (s+1)) : ℝ[X] := if l=i then q else 0
    have hd (l) : (F l).natDegree≤k-2 := by by_cases hl : l=i <;> simp [F,hl,hq]
    have H := h F hd
    have hf (l : Fin (s+1)) : (∫ t in c l.castSucc..c l.succ, p.eval t*(F l).eval t) =
        if l=i then (∫ t in c i.castSucc..c i.succ, p.eval t*q.eval t) else 0 := by
      by_cases hl : l=i <;> simp [F,hl]
    simp_rw [hf] at H
    by_cases hi : i=endI
    · subst i; simpa [F,endI,endT] using H
    · simpa [F,hi,endI,endT,Ne.symm hi] using H
  have hpzero : p=0 := by
    by_contra hpne
    let num (i : Fin (s+1)) := (p.roots.filter (fun t => t∈Ioo (c i.castSucc) (c i.succ))).card
    have bound (i : Fin (s+1)) : (if i=endI then k-2 else k-1) ≤ num i := by
      have hab := hc i.castSucc_lt_succ
      by_cases hlast : i=endI
      · rw [if_pos hlast]
        subst i
        let W : ℝ[X] := C endT-X
        have hW (t) (ht : t∈Ioo (c endI.castSucc) (c endI.succ)) : 0<W.eval t := by
          simpa [W,endT] using sub_pos.mpr ht.2
        apply heatRadauAdjointEndpoint_root_count_internal _ _ hab W p hW hpne
        intro q hq
        have dW : W.natDegree≤1 :=
          (natDegree_sub_le _ _).trans (max_le (by simp) (by simp))
        have dq : (W*q).natDegree≤k-2 := (natDegree_mul_le.trans (Nat.add_le_add_right dW _)).trans (by omega)
        have z := hlocal endI (W*q) dq
        have he (t : ℝ) : W.eval t*p.eval t*q.eval t = p.eval t*(W*q).eval t := by rw [eval_mul]; ring
        simp_rw [he]
        simpa [W,endT] using z
      · rw [if_neg hlast]
        apply heatRadauAdjointEndpoint_root_count_internal _ _ hab 1 p (by simp) hpne
        intro q hq
        simpa [hlast] using hlocal i q (by omega)
    have hsum := Finset.sum_le_sum (s := Finset.univ) (fun i _ => bound i)
    have hleft : (∑ i : Fin (s+1), if i=endI then k-2 else k-1) = s*(k-1)+(k-2) := by
      rw [Fin.sum_univ_castSucc]; simp [endI,Fin.castSucc_ne_last]
    rw [hleft] at hsum
    have hfinal := (hsum.trans (sum_roots_on_children_le s c hc p.roots)).trans (p.card_roots'.trans hp)
    omega
  refine ⟨hpzero,?_⟩
  have z := h (fun _ => (1:ℝ[X])) (by simp)
  simpa [hpzero] using z

end SpaceTimeOptimality.Optimality
