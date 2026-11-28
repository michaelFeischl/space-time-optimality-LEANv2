module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalSubmoduleInternal

/-! Linearity, finite element subspace preservation and equality on unchanged
physical intervals of the alternate Radau test. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (i : Fin P.slabCount) (j : ℕ)
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The interior interpolation polynomial depends linearly on the input. -/
noncomputable def TimePartition.radauAdjointInteriorLinearInternal :
    PolynomialModule ℝ E →ₗ[ℝ] PolynomialModule ℝ E where
  toFun ψ := (P.radauAdjointInteriorPolynomialInternal i j ψ).val
  map_add' ψ χ := by
    let W (ψ : PolynomialModule ℝ E) := P.radauAdjointInteriorPolynomialInternal i j ψ
    have hdeg n (hn : j+1≤n) : ((W ψ).val+(W χ).val).coeff n=0 := by
      change (W ψ).val.coeff n+(W χ).val.coeff n=0
      rw [(W ψ).property n hn,(W χ).property n hn,add_zero]
    apply Eq.symm
    apply congrArg Subtype.val ((P.radauAdjointInteriorPolynomial_characterization_internal i j (ψ+χ)).2
      ⟨(W ψ).val+(W χ).val,hdeg⟩ ?_)
    intro l
    exact (map_add ..).trans ((congrArg₂ (·+·)
      ((P.radauAdjointInteriorPolynomial_characterization_internal i j ψ).1 l)
      ((P.radauAdjointInteriorPolynomial_characterization_internal i j χ).1 l)).trans (map_add ..).symm)
  map_smul' r ψ := by
    let W := P.radauAdjointInteriorPolynomialInternal i j ψ
    have hdeg n (hn : j+1≤n) : (r • W.val).coeff n=0 := by
      change r • W.val.coeff n=0
      rw [W.property n hn,smul_zero]
    apply Eq.symm
    apply congrArg Subtype.val ((P.radauAdjointInteriorPolynomial_characterization_internal i j (r • ψ)).2
      ⟨r • W.val,hdeg⟩ ?_)
    intro l
    exact (map_smul ..).trans ((congrArg (r • ·)
      ((P.radauAdjointInteriorPolynomial_characterization_internal i j ψ).1 l)).trans (map_smul ..).symm)

/-- The piecewise local adjoint is a linear map into concrete time functions. -/
noncomputable def TimePartition.radauAdjointLinearInternal :
    PolynomialModule ℝ E →ₗ[ℝ] (ℝ → E) where
  toFun := P.radauAdjointLocalInternal i j
  map_add' ψ χ := by
    let W := P.radauAdjointInteriorLinearInternal (E:=E) i j
    funext t
    change PolynomialModule.eval t (W (ψ+χ)) + _ • (PolynomialModule.eval _ (ψ+χ)-PolynomialModule.eval _ (W (ψ+χ))) =
      (PolynomialModule.eval t (W ψ) + _ • (PolynomialModule.eval _ ψ-PolynomialModule.eval _ (W ψ)))+
      (PolynomialModule.eval t (W χ) + _ • (PolynomialModule.eval _ χ-PolynomialModule.eval _ (W χ)))
    simp only [map_add,add_sub_add_comm,smul_add]
    abel
  map_smul' r ψ := by
    let W := P.radauAdjointInteriorLinearInternal (E:=E) i j
    funext t
    change PolynomialModule.eval t (W (r • ψ)) + _ • (PolynomialModule.eval _ (r • ψ)-PolynomialModule.eval _ (W (r • ψ))) =
      r • (PolynomialModule.eval t (W ψ)+_ • (PolynomialModule.eval _ ψ-PolynomialModule.eval _ (W ψ)))
    simp only [map_smul,← smul_sub,smul_add]
    rw [smul_comm]

/-- An ordinary slab test valued in a spatial submodule gives a piecewise
adjoint valued in that submodule, including both one-sided trace values. -/
theorem TimePartition.radauAdjointLocal_mem_submodule_internal (ψ : PolynomialModule ℝ E)
    (S : Submodule ℝ E) (hψ : ∀ t∈P.slab i, PolynomialModule.eval t ψ ∈ S) (t : ℝ) :
    P.radauAdjointLocalInternal i j ψ t ∈ S := by
  let R := P.rightRadauSelectedPhysicalRuleAllInternal i j
  let W := P.radauAdjointInteriorPolynomialInternal i j ψ
  let r (l : Fin (j+1)) := R.node l.castSucc
  have hr : Function.Injective r := R.strictMono_node.injective.comp (Fin.castSucc_injective _)
  have hv (l) : PolynomialModule.eval (r l) W.val ∈ S := by
    rw [show PolynomialModule.eval (r l) W.val=_ from (P.radauAdjointInteriorPolynomial_characterization_internal i j ψ).1 l]
    apply hψ
    exact P.rightRadauNode_mem_slab i j l.castSucc
  have hW (t : ℝ) := heatPolynomialModule_eval_mem_submodule_internal S W.val
    (heatPolynomialModule_coeff_mem_submodule_of_fin_node_values_internal S r W.val hr W.property hv) t
  exact S.add_mem (hW t) (S.smul_mem _ (S.sub_mem
    (hψ _ ⟨P.cut_strictMono i.castSucc_lt_succ,le_rfl⟩) (hW _)))

/-- Unchanged physical intervals use the same interior nodes, endpoint
representer and local adjoint, even across unrelated ambient partitions. -/
theorem TimePartition.radauAdjointLocal_eq_of_cuts_internal {U : {t : ℝ // 0<t}}
    (Q : TimePartition U) (s : Fin Q.slabCount) (ψ : PolynomialModule ℝ E)
    (ha : P.cut i.castSucc=Q.cut s.castSucc) (hb : P.cut i.succ=Q.cut s.succ) :
    P.radauAdjointLocalInternal i j ψ=Q.radauAdjointLocalInternal s j ψ := by
  have hn : (P.rightRadauSelectedPhysicalRuleAllInternal i j).node=(Q.rightRadauSelectedPhysicalRuleAllInternal s j).node := by
    funext l
    let unit : Fin (j+2) → ℝ := Fin.snoc (heatRightRadauUnitRule_internal j).1 1
    change P.cut i.castSucc+(P.cut i.succ-P.cut i.castSucc)*unit l=Q.cut s.castSucc+(Q.cut s.succ-Q.cut s.castSucc)*unit l
    rw [ha,hb]
  have hw := (Q.radauAdjointInteriorPolynomial_characterization_internal s j ψ).2
    (P.radauAdjointInteriorPolynomialInternal i j ψ) (fun l => hn ▸ (P.radauAdjointInteriorPolynomial_characterization_internal i j ψ).1 l)
  have hΦ := P.radauAdjointEndpoint_eq_of_cuts_internal Q i s ⟨j+2,by omega⟩ ha hb
  funext t
  simp only [TimePartition.radauAdjointLocalInternal,TimePartition.radauAdjointCorrectionInternal,hw,hΦ,hb]

end SpaceTimeOptimality.Optimality
