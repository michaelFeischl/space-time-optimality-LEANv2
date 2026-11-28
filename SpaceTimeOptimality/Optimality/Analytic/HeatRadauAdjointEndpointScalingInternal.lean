module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointEndpointRepresenterInternal
public import SpaceTimeOptimality.Optimality.Temporal.EqualChildCutProperties
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.Analysis.Real.Sqrt

/-! A uniformly norm-controlled scalar endpoint representer on the exact
m equal children of each physical time slab. -/

public section

open Set MeasureTheory Polynomial

namespace SpaceTimeOptimality.Optimality

private theorem scaled (k m : ℕ) (hk : 2≤k) (hm : 0<m) (hcount : k<(m-1)*(k-1)+(k-2)) :
    ∃ C : ℝ, 0<C ∧ ∀ a b : ℝ, a<b →
      ∃ q : Fin m → ℝ[X], let cut (i : ℕ) := a+(i:ℝ)/(m:ℝ)*(b-a)
        (∀ i, (q i).natDegree≤k-2) ∧
        (∀ p : ℝ[X], p.natDegree≤k →
          (∑ i, ∫ t in cut i.val..cut (i.val+1), p.eval t*(q i).eval t)=(b-a)/(k:ℝ)^2*p.eval b) ∧
        (q ⟨m-1,by omega⟩).eval b=1 ∧
        Real.sqrt (∑ i, ∫ t in cut i.val..cut (i.val+1), ((q i).eval t)^2) ≤ C*Real.sqrt (b-a) := by
  cases m with
  | zero => omega
  | succ s =>
    let den : ℝ := s+1
    have hden : 0<den := by dsimp [den]; positivity
    let r (i : ℕ) := (i:ℝ)/den
    let c (i : Fin (s+2)) := r i.val
    have hc : StrictMono c := fun i j hij => div_lt_div_of_pos_right (by exact_mod_cast hij) hden
    have h0 : c 0=0 := by simp [c,r]
    have h1 : c (Fin.last s).succ=1 := by
      change ((s+1:ℕ):ℝ)/den=1
      simpa only [Nat.cast_add,Nat.cast_one] using div_self hden.ne'
    obtain ⟨q,hq,hmom,hend⟩ := heatRadauAdjointEndpoint_exists_internal k s hk (by simpa using hcount) c hc
    simp only [h0,h1,sub_zero] at hmom hend
    let energy := ∑ i : Fin (s+1), ∫ t in r i.val..r (i.val+1), ((q i).eval t)^2
    refine ⟨Real.sqrt energy+1,by positivity,?_⟩
    intro a b hab
    let h := b-a
    have hpos : 0<h := sub_pos.mpr hab
    let L : ℝ[X] := Polynomial.C h*X+Polynomial.C a
    let K : ℝ[X] := Polynomial.C h⁻¹*X+Polynomial.C (-a*h⁻¹)
    let q' (i) := (q i).comp K
    have degree (p A : ℝ[X]) (ha : A.natDegree≤1) : (p.comp A).natDegree ≤ p.natDegree :=
      natDegree_comp_le.trans ((Nat.mul_le_mul_left _ ha).trans_eq (Nat.mul_one _))
    have kl (t : ℝ) : K.eval (a+h*t)=t := by
      simp only [K,eval_add,eval_mul,eval_C,eval_X]
      field_simp [ne_of_gt hpos]; ring
    have hl (p : ℝ[X]) (t : ℝ) : (p.comp L).eval t = p.eval (a+h*t) := by
      rw [eval_comp]; congr 1; simp [L,add_comm]
    have hq' (i) (t : ℝ) : (q' i).eval (a+h*t)=(q i).eval t := by
      change ((q i).comp K).eval (a+h*t)=_
      rw [eval_comp,kl]
    have he : a+h*1=b := by dsimp [h]; ring
    have cut (i : ℕ) : a+(i:ℝ)/((s+1:ℕ):ℝ)*(b-a)=a+h*r i := by simp only [r,den,h,Nat.cast_add,Nat.cast_one]; ring
    have transfer (f : ℝ → ℝ) (i : Fin (s+1)) :
        (∫ t in a+h*r i.val..a+h*r (i.val+1), f t) =
        h*(∫ t in r i.val..r (i.val+1), f (a+h*t)) :=
      (intervalIntegral.smul_integral_comp_add_mul (f := f) (a := r i.val) (b := r (i.val+1)) h a).symm
    refine ⟨q',fun i => (degree _ K natDegree_linear_le).trans (hq i),?_,?_,?_⟩
    · intro p hp
      have ho := hmom (p.comp L) ((degree _ L natDegree_linear_le).trans hp)
      simp_rw [cut]
      calc
        _ = ∑ i : Fin (s+1), h*(∫ t in r i.val..r (i.val+1), (p.comp L).eval t*(q i).eval t) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [transfer]
          simp only [hq',hl]
        _ = h*((1:ℝ)/(k:ℝ)^2*(p.comp L).eval 1) := (Finset.mul_sum ..).symm.trans (congrArg (h*·) ho)
        _ = _ := by rw [hl,he]; dsimp [h]; ring
    · have ht := hq' (Fin.last s) 1
      rw [he,hend] at ht
      exact ht
    · simp_rw [cut]
      have hen : (∑ i : Fin (s+1), ∫ t in a+h*r i.val..a+h*r (i.val+1), ((q' i).eval t)^2) = h*energy := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        rw [transfer]
        simp only [hq']
      rw [hen,Real.sqrt_mul hpos.le]
      have hh := Real.sqrt_nonneg h
      change Real.sqrt h*Real.sqrt energy ≤ (Real.sqrt energy+1)*Real.sqrt h
      nlinarith only [hh]

/-- A degree-only positive bound precedes all physical partitions and slabs.
The degree-(k−2) pieces give the endpoint functional |I| p(b)/k² on all
degree-k polynomials, outgoing trace 1, and L² size at most C_k sqrt(|I|). -/
theorem heatRadauAdjointEndpoint_on_physical_slabs_internal (k : {j : ℕ // 2≤j}) :
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount),
      ∃ q : Fin (temporalSubdivisionCount k) → ℝ[X], (∀ l, (q l).natDegree≤k.val-2) ∧
        (∀ p : ℝ[X], p.natDegree≤k.val →
          (∑ l, ∫ t in P.equalChildCut i k l.castSucc..P.equalChildCut i k l.succ, p.eval t*(q l).eval t) =
            P.slabLength i/(k.val:ℝ)^2*p.eval (P.cut i.succ)) ∧
        (q ⟨temporalSubdivisionCount k-1,by have := temporalSubdivisionCount_pos k; omega⟩).eval (P.cut i.succ)=1 ∧
        Real.sqrt (∑ l, ∫ t in P.equalChildCut i k l.castSucc..P.equalChildCut i k l.succ, ((q l).eval t)^2) ≤
          C*Real.sqrt (P.slabLength i) := by
  let m := temporalSubdivisionCount k
  have count : k.val<(m-1)*(k.val-1)+(k.val-2) := by
    by_cases h4 : 4≤k.val
    · have hm : m=2 := max_eq_left (by omega : 6-k.val≤2)
      rw [hm]; simp; omega
    · have hk := k.property
      rcases (by omega : k.val=2 ∨ k.val=3) with he | he <;>
        norm_num [m,temporalSubdivisionCount,he]
  obtain ⟨C,hC,h⟩ := scaled k.val m k.property (temporalSubdivisionCount_pos k) count
  refine ⟨C,hC,?_⟩
  intro T P i
  exact h (P.cut i.castSucc) (P.cut i.succ) (P.cut_strictMono i.castSucc_lt_succ)

end SpaceTimeOptimality.Optimality
