module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialTestMomentInternal
public import SpaceTimeOptimality.Optimality.Semantics.TimeForwardGrading
import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentLeftEndpointInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEqOnIntervalInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatRadauLegendreHilbertCoefficientInternal

/-! Forward-graded norm control for continuous piecewise polynomials, as in
the Radau companion paper. -/

public section

open MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E]

private noncomputable def radauLeftFactor (j : ℕ) : ℝ :=
  (heatRadauNodalPolynomialInternal (heatRightRadauScalarUnitNodes_internal j)).eval 0

private theorem leftFactor_ne (j : ℕ) : radauLeftFactor j ≠ 0 := by
  have pos (i : Fin (j+2)) : 0 < heatRightRadauScalarUnitNodes_internal j i := by
    have h := (heatRightRadau_unit_rule_iff j (heatRightRadauUnitRule_internal j)).mp rfl
    induction i using Fin.lastCases with
    | last => simp [heatRightRadauScalarUnitNodes_internal]
    | cast i => simpa only [heatRightRadauScalarUnitNodes_internal,Fin.snoc_castSucc] using (h.2.1 i).1
  simp only [radauLeftFactor,heatRadauNodalPolynomialInternal_eq_prod,eval_prod,eval_sub,eval_X,eval_C]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => sub_ne_zero.mpr (ne_of_lt (pos i))

/-- On a physical slab the squared defect is exactly its squared incoming
endpoint defect times the slab duration and a scalar depending only on degree. -/
theorem TimePartition.exists_radau_defect_left_factor (j : ℕ) :
    ∃ B : ℝ, 0<B ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
      {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount) (P : PolynomialModule ℝ E), (∀ n, j+2<n → P.coeff n=0) →
      let a := I.cut i.castSucc
      let R := (I.radauInterpolantPolynomialInternal i j P).val
      ‖I.radauPolynomialDefectLpInternal i j P‖^2 =
        B * I.slabLength i * ‖PolynomialModule.eval a P - PolynomialModule.eval a R‖^2 := by
  let U := heatRadauDefectUnitEnergyInternal j
  let q := radauLeftFactor j
  have hq : q ≠ 0 := leftFactor_ne j
  refine ⟨U/q^2,div_pos (heatRadauDefectUnitEnergyInternal_pos j) (sq_pos_of_ne_zero hq),?_⟩
  intro E _ _ T I i P hp a R
  let k := j+2
  let h := I.slabLength i
  let W := heatRadauNodalPolynomialInternal (I.rightRadauNode i j)
  have Wleft : W.eval a = h^k*q := by
    simp only [W, q, radauLeftFactor,heatRadauNodalPolynomialInternal_eq_prod,
      eval_prod,eval_sub,eval_X,eval_C]
    calc
      _ = ∏ l : Fin (j+2), h*(0 - heatRightRadauScalarUnitNodes_internal j l) := by
        apply Finset.prod_congr rfl
        intro l _
        change a-(a+h*heatRightRadauScalarUnitNodes_internal j l) = _
        ring
      _ = _ := by rw [Finset.prod_mul_distrib]; simp only [Finset.prod_const,Finset.card_fin,k]
  let D := W • PolynomialModule.single ℝ 0 (P.coeff k)
  have poly : P-R = D := by
    apply heatPolynomialModule_eq_of_eqOn_Ioo_internal _ _ a (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
    intro t ht
    let s : I.slab i := ⟨t,ht.1,ht.2.le⟩
    have node := I.radauDefect_pointwise_internal i j P hp s
    have interp := (I.radauInterpolantPolynomial_characterization_internal i j P).1 s
    change PolynomialModule.eval t (P-R) = PolynomialModule.eval t D
    rw [map_sub]
    change PolynomialModule.eval t P - PolynomialModule.eval s.val R = _
    rw [interp,node]
    simp only [D,PolynomialModule.eval_smul,PolynomialModule.eval_single,pow_zero,one_smul,W,k,s]
  have atLeft := congrArg (PolynomialModule.eval a) poly
  simp only [map_sub,D,PolynomialModule.eval_smul,PolynomialModule.eval_single,pow_zero,one_smul,Wleft] at atLeft
  rw [atLeft,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,mul_pow,←pow_mul,I.radauPolynomialDefectLpInternal_norm_sq]
  change U*h^(2*k+1)*‖P.coeff k‖^2=(U/q^2)*h*(h^(k*2)*q^2*‖P.coeff k‖^2)
  rw [Nat.mul_comm 2 k,pow_succ]
  field_simp

private theorem norm_diff_eq_defect (I : TimePartition T) (i : Fin I.slabCount) (j : ℕ)
    (P : PolynomialModule ℝ E) (hp : ∀ n, j+2<n → P.coeff n=0) :
    let L := heatPolynomialModule_evalLp_Ioc_internal (E:=E) _ _ (I.cut_strictMono i.castSucc_lt_succ)
    let R := (I.radauInterpolantPolynomialInternal i j P).val
    L P-L R = I.radauPolynomialDefectLpInternal i j P := by
  intro L R
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (L P) (L R),
    (heatPolynomialModule_eval_memLp_Ioc_internal P _ _ (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp,
    (heatPolynomialModule_eval_memLp_Ioc_internal R _ _ (I.cut_strictMono i.castSucc_lt_succ)).coeFn_toLp,
    I.radauPolynomialDefectLpInternal_ae i j P hp,
    ae_restrict_mem (μ:=volume) (measurableSet_Ioc (a:=I.cut i.castSucc) (b:=I.cut i.succ))]
    with t hs hv hr hd ht
  let s : I.slab i := ⟨t,ht⟩
  exact hs.trans ((congrArg₂ (·-·) hv (hr.trans
    ((I.radauInterpolantPolynomial_characterization_internal i j P).1 s))).trans (hd ht).symm)

private theorem sum_left_le {n : ℕ} (hn : 0<n) (a b : Fin n → ℝ)
    (hb : ∀ i, 0≤b i) (hstep : ∀ i l, i.val+1=l.val → a l≤b i) :
    ∑ i, a i ≤ a ⟨0,hn⟩ + ∑ i, b i := by
  cases n with
  | zero => omega
  | succ n =>
    rw [Fin.sum_univ_succ a,Fin.sum_univ_castSucc b]
    apply add_le_add_right
    exact (Finset.sum_le_sum fun i _ => hstep i.castSucc i.succ rfl).trans
      (le_add_of_nonneg_right (hb (Fin.last n)))

/-- The full piecewise-polynomial energy and the sum of the first-trace and
Radau-interpolant energies are uniformly equivalent. The coefficient is
chosen before the Hilbert space, horizon, partition and polynomial family. -/
theorem TimePartition.radau_graded_energy_equivalence (j : ℕ) (G : {g : ℝ // 1≤g}) :
    ∃ C : ℝ, 0<C ∧ ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
      {T : {t : ℝ // 0<t}} (I : TimePartition T), I.IsForwardGraded G →
      ∀ (P : Fin I.slabCount → PolynomialModule ℝ E),
      (∀ i n, j+2<n → (P i).coeff n=0) →
      (∀ i l : Fin I.slabCount, I.successor i=some l →
        PolynomialModule.eval (I.cut i.succ) (P i) =
          PolynomialModule.eval (I.cut l.castSucc) (P l)) →
      let energy := fun (Q : Fin I.slabCount → PolynomialModule ℝ E) =>
        ∑ i, ‖heatPolynomialModule_evalLp_Ioc_internal _ _ (I.cut_strictMono i.castSucc_lt_succ) (Q i)‖^2
      let R := fun i => (I.radauInterpolantPolynomialInternal i j (P i)).val
      let first : Fin I.slabCount := ⟨0,I.slabCount_pos⟩
      let trace := I.slabLength first * ‖PolynomialModule.eval (I.cut first.castSucc) (P first)‖^2
      energy P ≤ C*(trace + energy R) ∧ trace + energy R ≤ C*energy P := by
  obtain ⟨B,hB,defect⟩ := TimePartition.exists_radau_defect_left_factor j
  let K : ℝ := ((j+1:ℕ)+1:ℝ)^2
  let K' : ℝ := ((j+2:ℕ)+1:ℝ)^2
  let C := max (4*B) (max (4*B*(G.val*K) + (2+4*B*K)) (K'+9))
  have hK : 0≤K := sq_nonneg _
  have hK' : 0≤K' := sq_nonneg _
  have hG : 0≤G.val := zero_le_one.trans G.property
  have cB : 4*B ≤ C := le_max_left ..
  have cRK : 4*B*(G.val*K) + (2+4*B*K) ≤ C := (le_max_left ..).trans (le_max_right ..)
  have crev : K'+9 ≤ C := (le_max_right ..).trans (le_max_right ..)
  refine ⟨C,(mul_pos (by norm_num) hB).trans_le cB,?_⟩
  intro E _ _ _ T I hgraded P hP glue energy R first trace
  let L (i : Fin I.slabCount) := heatPolynomialModule_evalLp_Ioc_internal (E:=E)
    _ _ (I.cut_strictMono i.castSucc_lt_succ)
  let r (i : Fin I.slabCount) := ‖L i (R i)‖^2
  let v (i : Fin I.slabCount) := ‖L i (P i)‖^2
  let left (i : Fin I.slabCount) := I.slabLength i * ‖PolynomialModule.eval (I.cut i.castSucc) (P i)‖^2
  have hlen (i : Fin I.slabCount) : 0≤I.slabLength i := sub_nonneg.mpr (I.cut_strictMono i.castSucc_lt_succ).le
  have rsum : 0≤∑ i, r i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have vsum : 0≤∑ i, v i := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have rdeg i : ∀ n, j+1<n → (R i).coeff n=0 := (I.radauInterpolantPolynomialInternal i j (P i)).property
  have lbound : ∑ i, left i ≤ left first+(G.val*K)*∑ i, r i := by
    rw [Finset.mul_sum]
    apply sum_left_le I.slabCount_pos left _ (fun i => mul_nonneg (mul_nonneg hG hK) (sq_nonneg _))
    intro i l hi
    have succEq : I.successor i=some l := by
      have hlt : i.val+1<I.slabCount := hi ▸ l.isLt
      simp only [TimePartition.successor,dite_eq_left hlt]
      exact congrArg some (Fin.ext hi)
    have hout := (I.radauInterpolantPolynomial_characterization_internal i j (P i)).2 (Fin.last (j+1))
    rw [I.rightRadauNode_last] at hout
    have right := heatPolynomialModule_endpoint_norm_sq_le_internal _ _ (I.cut_strictMono i.castSucc_lt_succ)
      (j+1) (R i) (rdeg i)
    change I.slabLength i * ‖PolynomialModule.eval (I.cut i.succ) (R i)‖^2 ≤ K * r i at right
    dsimp only [left]
    rw [← glue i l succEq, ← hout]
    calc
      _ ≤ (G.val*I.slabLength i)*_ := mul_le_mul_of_nonneg_right (hgraded i l succEq) (sq_nonneg _)
      _ ≤ _ := by rw [mul_assoc,mul_assoc]; exact mul_le_mul_of_nonneg_left right hG
  have point (i) : v i ≤ 4*B*left i + (2+4*B*K)*r i := by
    let a := I.cut i.castSucc
    let h := I.slabLength i
    let X := PolynomialModule.eval a (P i)
    let Y := PolynomialModule.eval a (R i)
    let d : Lp E 2 (volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ))) :=
        I.radauPolynomialDefectLpInternal i j (P i)
    have hd : ‖d‖^2=B*h*‖X-Y‖^2 := defect I i (P i) (hP i)
    have hdiff : L i (P i)-L i (R i)=d := norm_diff_eq_defect I i j (P i) (hP i)
    have hv : ‖L i (P i)‖ ≤ ‖d‖+‖L i (R i)‖ := by
      calc
        _ = ‖d + L i (R i)‖ := congrArg norm (by rw [←hdiff,sub_add_cancel])
        _ ≤ _ := norm_add_le _ _
    have hi := pow_le_pow_left₀ (norm_nonneg _) hv 2
    have htri : v i ≤ 2*‖d‖^2+2*r i := by
      change ‖L i (P i)‖^2 ≤ 2*‖d‖^2+2*‖L i (R i)‖^2
      nlinarith only [hi,sq_nonneg (‖d‖-‖L i (R i)‖)]
    have hxy : ‖X-Y‖^2 ≤ 2*(‖X‖^2+‖Y‖^2) := by
      have e := pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le X Y) 2
      nlinarith only [e,sq_nonneg (‖X‖-‖Y‖)]
    have hY : h*‖Y‖^2≤K*r i := heatPolynomialModule_left_norm_sq_le_internal _ _
      (I.cut_strictMono i.castSucc_lt_succ) _ _ (rdeg i)
    rw [hd] at htri
    have step := mul_le_mul_of_nonneg_left hxy (mul_nonneg hB.le (hlen i))
    have stepY := mul_le_mul_of_nonneg_left hY hB.le
    change _ ≤ 4*B*(h*‖X‖^2)+(2+4*B*K)*r i
    linarith only [htri,step,stepY]
  constructor
  · have sum := Finset.sum_le_sum (s:=Finset.univ) fun i _ => point i
    rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at sum
    have mid := mul_le_mul_of_nonneg_left lbound (mul_nonneg (by norm_num : (0:ℝ)≤4) hB.le)
    change (∑ i, v i) ≤ C*(left first+∑ i, r i)
    have hleft0 : 0≤left first := mul_nonneg (hlen first) (sq_nonneg _)
    linarith only [sum,mid,mul_le_mul_of_nonneg_right cB hleft0,
      mul_le_mul_of_nonneg_right cRK rsum]
  · have high (i) : r i ≤ 9*v i := by
      let d : Lp E 2 (volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ))) :=
        I.radauPolynomialDefectLpInternal i j (P i)
      have hdiff : L i (P i)-L i (R i)=d := norm_diff_eq_defect I i j (P i) (hP i)
      have hri : L i (R i)=L i (P i)-d := by rw [←hdiff]; abel
      have h := I.radauPolynomialDefectLpInternal_norm_le_sharp i j (P i) (hP i)
      let k : ℝ := j+2
      have hk : 2≤k := by dsimp [k]; linarith [Nat.cast_nonneg (α:=ℝ) j]
      have hfactor : Real.sqrt (4*k/(2*k-1)) ≤ 2 := Real.sqrt_le_iff.mpr
        ⟨by norm_num,(div_le_iff₀ (by linarith : 0<2*k-1)).mpr (by linarith)⟩
      have hd : ‖d‖ ≤ 2 * ‖L i (P i)‖ := h.trans (mul_le_mul_of_nonneg_right hfactor (norm_nonneg _))
      have hn : ‖L i (R i)‖ ≤ 3 * ‖L i (P i)‖ := by
        rw [hri]; exact (norm_sub_le _ _).trans (by linarith only [hd])
      simpa only [r,v,mul_pow,show (3:ℝ)^2=9 by norm_num] using pow_le_pow_left₀ (norm_nonneg _) hn 2
    have ht : left first ≤ K'*v first := heatPolynomialModule_left_norm_sq_le_internal _ _
      (I.cut_strictMono first.castSucc_lt_succ) _ _ (hP first)
    have one : v first ≤ ∑ i, v i := Finset.single_le_sum (f:=v) (fun i _ => sq_nonneg _) (Finset.mem_univ first)
    have all := Finset.sum_le_sum (s:=Finset.univ) fun i _ => high i
    rw [←Finset.mul_sum] at all
    change left first + ∑ i, r i ≤ C*∑ i, v i
    linarith only [all,ht,mul_le_mul_of_nonneg_left one hK',mul_le_mul_of_nonneg_right crev vsum]

end SpaceTimeOptimality.Optimality
