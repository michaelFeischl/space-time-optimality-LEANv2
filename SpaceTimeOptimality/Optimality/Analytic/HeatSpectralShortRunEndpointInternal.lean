module

public import SpaceTimeOptimality.Optimality.Analytic.HeatSpectralShortRunTaperInternal
public import Mathlib.Data.Fin.Rev

/-! Both physical endpoint corrections on a run of short intervals. -/

public section

open MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}}

/-- Ordered physical partition obtained by reflection of the actual cuts. -/
private def reversePartition (I : TimePartition T) : TimePartition T where
  slabCount := I.slabCount
  slabCount_pos := I.slabCount_pos
  cut := fun i => T.val-I.cut i.rev
  cut_strictMono := fun _ _ hij => sub_lt_sub_left (I.cut_strictMono (Fin.rev_lt_rev.mpr hij)) _
  cut_zero := by
    change T.val-I.cut (0 : Fin (I.slabCount+1)).rev=0
    rw [Fin.rev_zero,show I.cut (Fin.last _)=T.val from I.cut_last,sub_self]
  cut_last := by
    change T.val-I.cut (Fin.last I.slabCount).rev=T.val
    rw [Fin.rev_last,show I.cut 0=0 from I.cut_zero,sub_zero]

private theorem reflectedEnergy (a b t eig : ℝ) (P : ℝ[X]) :
    let Q := P.comp (C t-X)
    eig*(∫ x in a..b, (Q.eval x)^2)+eig⁻¹*(∫ x in a..b, (Q.derivative.eval x)^2) =
      eig*(∫ x in t-b..t-a, (P.eval x)^2)+eig⁻¹*(∫ x in t-b..t-a, (P.derivative.eval x)^2) := by
  intro Q
  have he (x : ℝ) : Q.eval x=P.eval (t-x) := by simp [Q]
  have hd (x : ℝ) : Q.derivative.eval x= -P.derivative.eval (t-x) := by simp [Q,derivative_comp]
  simp_rw [he,hd,neg_sq]
  rw [intervalIntegral.integral_comp_sub_left (fun x => (P.eval x)^2) t,
    intervalIntegral.integral_comp_sub_left (fun x => (P.derivative.eval x)^2) t]

/-- Independent corrections at the right endpoint enjoy the same uniform
bound. Reflection preserves the squared derivative and reverses the
order of the physical cuts. -/
theorem heatSpectralShortRun_rightTaper_internal (I : TimePartition T)
    {eig Cg : ℝ} (heig : 0<eig) (hCg : 1≤Cg) (hT : (Cg*eig)⁻¹≤T.val)
    (hshort : ∀ i : Fin I.slabCount, I.cut i.succ-I.cut i.castSucc≤eig⁻¹) :
    ∃ (v : Fin (I.slabCount+1) → ℝ) (P : Fin I.slabCount → ℝ[X]),
      v 0=0 ∧ v (Fin.last I.slabCount)=1 ∧
      (∀ i, (P i).natDegree≤1 ∧ (P i).eval (I.cut i.castSucc)=v i.castSucc ∧ (P i).eval (I.cut i.succ)=v i.succ) ∧
      (∑ i, (eig*(∫ t in I.cut i.castSucc..I.cut i.succ, ((P i).eval t)^2)+
        eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ, ((P i).derivative.eval t)^2))) ≤ 2*(1+Cg^2) := by
  let J := reversePartition I
  have hlen (i : Fin I.slabCount) : J.cut i.succ-J.cut i.castSucc=I.cut i.rev.succ-I.cut i.rev.castSucc := by
    change (T.val-I.cut i.succ.rev)-(T.val-I.cut i.castSucc.rev)=_
    rw [Fin.rev_succ,Fin.rev_castSucc]
    ring
  obtain ⟨v,P,hv,hv',hend,he⟩ := heatSpectralShortRun_leftTaper_internal J heig hCg hT
    (fun i => (hlen i).trans_le (hshort i.rev))
  let Q := fun i : Fin I.slabCount => (P i.rev).comp (C T.val-X)
  refine ⟨fun i => v i.rev,Q,?_,?_,?_,?_⟩
  · change v (0 : Fin (I.slabCount+1)).rev=0
    rw [Fin.rev_zero]
    exact hv'
  · change v (Fin.last I.slabCount).rev=1
    rw [Fin.rev_last]
    exact hv
  · intro i
    have hd := hend i.rev
    have hl : J.cut i.rev.succ=T.val-I.cut i.castSucc := by change T.val-I.cut i.rev.succ.rev=_; rw [Fin.rev_succ,Fin.rev_rev]
    have hr : J.cut i.rev.castSucc=T.val-I.cut i.succ := by change T.val-I.cut i.rev.castSucc.rev=_; rw [Fin.rev_castSucc,Fin.rev_rev]
    have hp : (C T.val-X).natDegree≤1 := by compute_degree
    refine ⟨?_,?_,?_⟩
    · rw [show (Q i).natDegree=(P i.rev).natDegree*(C T.val-X).natDegree from natDegree_comp ..]
      exact (Nat.mul_le_mul hd.1 hp).trans (by decide)
    · change ((P i.rev).comp (C T.val-X)).eval (I.cut i.castSucc)=v i.castSucc.rev
      rw [eval_comp,eval_sub,eval_C,eval_X,← hl,Fin.rev_castSucc]
      exact hd.2.2
    · change ((P i.rev).comp (C T.val-X)).eval (I.cut i.succ)=v i.succ.rev
      rw [eval_comp,eval_sub,eval_C,eval_X,← hr,Fin.rev_succ]
      exact hd.2.1
  · let E := fun i : Fin I.slabCount => eig*(∫ t in J.cut i.castSucc..J.cut i.succ, ((P i).eval t)^2)+
        eig⁻¹*(∫ t in J.cut i.castSucc..J.cut i.succ, ((P i).derivative.eval t)^2)
    have hE (i : Fin I.slabCount) : eig*(∫ t in I.cut i.castSucc..I.cut i.succ, ((Q i).eval t)^2)+
        eig⁻¹*(∫ t in I.cut i.castSucc..I.cut i.succ, ((Q i).derivative.eval t)^2)=E i.rev := by
      have hl : J.cut i.rev.succ=T.val-I.cut i.castSucc := by change T.val-I.cut i.rev.succ.rev=_; rw [Fin.rev_succ,Fin.rev_rev]
      have hr : J.cut i.rev.castSucc=T.val-I.cut i.succ := by change T.val-I.cut i.rev.castSucc.rev=_; rw [Fin.rev_castSucc,Fin.rev_rev]
      dsimp only [E]
      rw [hl,hr]
      exact reflectedEnergy (I.cut i.castSucc) (I.cut i.succ) T.val eig (P i.rev)
    simp_rw [hE]
    exact ((Equiv.sum_comp Fin.revPerm E).trans_le he)

/-- A terminal short run with no right neighbor admits the constant
extension of its left discrepancy with energy eig S times its square. -/
theorem heatSpectralShortRun_constant_energy_internal {eig s : ℝ} (h : eig*s≤1) (a : ℝ) :
    eig*(∫ _ in (0:ℝ)..s, a^2)+eig⁻¹*(∫ t in (0:ℝ)..s, ((C a).derivative.eval t)^2)≤a^2 := by
  simpa [intervalIntegral.integral_const,smul_eq_mul,mul_assoc] using mul_le_mul_of_nonneg_right h (sq_nonneg a)

end SpaceTimeOptimality.Optimality
