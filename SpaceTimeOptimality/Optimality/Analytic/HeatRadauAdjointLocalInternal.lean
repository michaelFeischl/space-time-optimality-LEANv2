module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointEndpointCardinalInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeInterpolationInternal

/-! The local alternate Radau test in a real normed vector space, with the
interior interpolant and the exact polynomial decomposition of its input. -/

@[expose] public section

open Polynomial MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Interpolation at the j+1 interior nodes of the actual degree-(j+2)
Radau rule. Its polynomial has degree at most j. -/
noncomputable def TimePartition.radauAdjointInteriorPolynomialInternal (ψ : PolynomialModule ℝ E) :
    {w : PolynomialModule ℝ E // ∀ n, j+1≤n → w.coeff n=0} :=
  let R := P.rightRadauSelectedPhysicalRuleAllInternal i j
  (heatPolynomialModule_fin_nodes_existsUnique_internal (fun l : Fin (j+1) => R.node l.castSucc)
    (R.strictMono_node.injective.comp (Fin.castSucc_injective _))
    (fun l => PolynomialModule.eval (R.node l.castSucc) ψ)).choose

/-- Values of the interior interpolant and uniqueness in the indicated degree. -/
theorem TimePartition.radauAdjointInteriorPolynomial_characterization_internal (ψ : PolynomialModule ℝ E) :
    let R := P.rightRadauSelectedPhysicalRuleAllInternal i j
    let W := P.radauAdjointInteriorPolynomialInternal i j ψ
    (∀ l : Fin (j+1), PolynomialModule.eval (R.node l.castSucc) W.val =
        PolynomialModule.eval (R.node l.castSucc) ψ) ∧
    (∀ w : {w : PolynomialModule ℝ E // ∀ n, j+1≤n → w.coeff n=0},
      (∀ l : Fin (j+1), PolynomialModule.eval (R.node l.castSucc) w.val =
        PolynomialModule.eval (R.node l.castSucc) ψ) → w=W) := by
  intro R W
  exact (heatPolynomialModule_fin_nodes_existsUnique_internal (fun l : Fin (j+1) => R.node l.castSucc)
    (R.strictMono_node.injective.comp (Fin.castSucc_injective _))
    (fun l => PolynomialModule.eval (R.node l.castSucc) ψ)).choose_spec

/-- The endpoint correction in the ordinary and alternate Radau tests. -/
noncomputable def TimePartition.radauAdjointCorrectionInternal (ψ : PolynomialModule ℝ E) : E :=
  PolynomialModule.eval (P.cut i.succ) ψ -
    PolynomialModule.eval (P.cut i.succ) (P.radauAdjointInteriorPolynomialInternal i j ψ).val

/-- The actual alternate test given by the source's piecewise formula. -/
noncomputable def TimePartition.radauAdjointLocalInternal (ψ : PolynomialModule ℝ E) (t : ℝ) : E :=
  PolynomialModule.eval t (P.radauAdjointInteriorPolynomialInternal i j ψ).val +
    (P.radauAdjointEndpointInternal i ⟨j+2,by omega⟩).value t • P.radauAdjointCorrectionInternal i j ψ

/-- Unisolvence recovers the original input from its interior interpolant
and its outgoing correction with the physical right-endpoint cardinal. -/
theorem TimePartition.radauAdjointLocal_decompose_internal (ψ : PolynomialModule ℝ E)
    (hψ : ∀ n, j+1<n → ψ.coeff n=0) (t : ℝ) :
    let R := P.rightRadauSelectedPhysicalRuleAllInternal i j
    let W := (P.radauAdjointInteriorPolynomialInternal i j ψ).val
    PolynomialModule.eval t ψ = PolynomialModule.eval t W+
      R.endpointCardinalInternal.eval t • P.radauAdjointCorrectionInternal i j ψ := by
  intro R W
  let d := P.radauAdjointCorrectionInternal i j ψ
  let q := R.endpointCardinalInternal
  let A := W+q • PolynomialModule.single ℝ 0 d
  have hd := R.endpointCardinal_characterization_internal
  have hW (n) (hn:j+1≤n) : W.coeff n=0 := (P.radauAdjointInteriorPolynomialInternal i j ψ).property n hn
  have hA (n) (hn:j+2≤n) : A.coeff n=0 := by
    simp only [A,PolynomialModule.coeff_add,Finsupp.add_apply,hW n (by omega),zero_add,
      PolynomialModule.smul_single_apply,Nat.zero_le,ite_true,Nat.sub_zero]
    rw [coeff_eq_zero_of_natDegree_lt (p:=q) (by have := hd.1; dsimp [q]; omega),zero_smul]
  have evalA (x : ℝ) : PolynomialModule.eval x A=PolynomialModule.eval x W+q.eval x • d := by
    simp only [A,map_add,PolynomialModule.eval_smul,PolynomialModule.eval_single,pow_zero,one_smul]
  have hEq : ψ=A := by
    apply heatPolynomialModule_eq_of_fin_nodes_internal R.node R.strictMono_node.injective ψ A (fun n hn => hψ n (by omega)) hA
    intro l
    rw [evalA,show q.eval (R.node l)=_ from hd.2 l]
    cases l using Fin.lastCases with
    | last =>
      have he : R.node (Fin.last (j+1))=P.cut i.succ := R.last_eq_right
      simp only [Fin.val_last,if_pos (by omega : j+1=j+2-1),one_smul,he]
      change _=PolynomialModule.eval (P.cut i.succ) W+(_-PolynomialModule.eval (P.cut i.succ) W)
      abel
    | cast l =>
      have hl : l.castSucc.val≠j+2-1 := by have := l.isLt; simp; omega
      rw [if_neg hl,zero_smul,add_zero]
      exact ((P.radauAdjointInteriorPolynomial_characterization_internal i j ψ).1 l).symm
  exact (congrArg (PolynomialModule.eval t) hEq).trans (evalA t)

/-- The alternate test preserves the concrete outgoing trace. -/
theorem TimePartition.radauAdjointLocal_outgoing_internal (ψ : PolynomialModule ℝ E) :
    P.radauAdjointLocalInternal i j ψ (P.cut i.succ)=PolynomialModule.eval (P.cut i.succ) ψ := by
  rw [TimePartition.radauAdjointLocalInternal,(P.radauAdjointEndpointInternal i ⟨j+2,by omega⟩).outgoing,one_smul]
  unfold TimePartition.radauAdjointCorrectionInternal
  abel

/-- On a polynomial of degree at most k−2 the alternate test is the original
polynomial on every time point. This is the temporal refinement inclusion. -/
theorem TimePartition.radauAdjointLocal_fixed_low_internal (ψ : PolynomialModule ℝ E)
    (hψ : ∀ n, j+1≤n → ψ.coeff n=0) (t : ℝ) :
    P.radauAdjointLocalInternal i j ψ t=PolynomialModule.eval t ψ := by
  have he := (P.radauAdjointInteriorPolynomial_characterization_internal i j ψ).2 ⟨ψ,hψ⟩ (fun _ => rfl)
  have hw := congrArg Subtype.val he
  simp only [TimePartition.radauAdjointLocalInternal,TimePartition.radauAdjointCorrectionInternal,← hw,sub_self,smul_zero,add_zero]

/-- Each prescribed equal child has an actual fiber-valued polynomial piece
of degree k−2 agreeing pointwise on the half-open child. -/
theorem TimePartition.radauAdjointLocal_polynomialOnChild_internal (ψ : PolynomialModule ℝ E)
    (l : Fin (temporalSubdivisionCount ⟨j+2,by omega⟩)) :
    ∃ A : PolynomialModule ℝ E, (∀ n, j<n → A.coeff n=0) ∧
      ∀ t∈Ioc (P.equalChildCut i ⟨j+2,by omega⟩ l.castSucc) (P.equalChildCut i ⟨j+2,by omega⟩ l.succ),
        P.radauAdjointLocalInternal i j ψ t=PolynomialModule.eval t A := by
  let Φ := P.radauAdjointEndpointInternal i ⟨j+2,by omega⟩
  obtain ⟨q,hq,he⟩ := Φ.polynomialOnChild l
  let W := P.radauAdjointInteriorPolynomialInternal i j ψ
  let d := P.radauAdjointCorrectionInternal i j ψ
  refine ⟨W.val+q • PolynomialModule.single ℝ 0 d,?_,?_⟩
  · intro n hn
    simp only [PolynomialModule.coeff_add,Finsupp.add_apply,W.property n (by omega),zero_add,
      PolynomialModule.smul_single_apply,Nat.zero_le,ite_true,Nat.sub_zero]
    rw [coeff_eq_zero_of_natDegree_lt (p:=q) (by simpa using hq.trans_lt (by simpa using hn)),zero_smul]
  · intro t ht
    change PolynomialModule.eval t W.val+Φ.value t • d=_
    rw [he t ht]; simp only [map_add,PolynomialModule.eval_smul,PolynomialModule.eval_single,pow_zero,one_smul]

end SpaceTimeOptimality.Optimality
