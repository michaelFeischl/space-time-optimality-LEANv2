module
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedSlabEquation

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauPolynomialSlabSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSelectedRuleSolvabilityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalProjectLoadOnSlab

/-! The selected physical nodal heat equation on an actual time slab with
a full global load and actual active and reduced outgoing finite element spaces. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (s : Fin I.slabCount) (j : ℕ)

theorem heatPhysicalProjectedSlab_existsUnique_internal
    (S D : Submodule ℝ (SpatialH10 n Ω)) (hS : FiniteDimensional ℝ S)
    (hD : D ≤ S) (x : SpatialH10 n Ω) (hx : x ∈ S)
    (f : Lp (SpatialL2 n Ω) 2 (volume.restrict (Ioo 0 T.val))) :
    ∃! P, HeatPhysicalProjectedSlabEquationInternal n Ω I s j S D x f P := by
  let R := I.rightRadauSelectedPhysicalRuleAllInternal s j
  let E (l : Fin (j+2)) := if l = Fin.last (j+1) then D else S
  let L := spatialH10ValueLinear n Ω
  let g := (heatTemporalProjectLoadOnSlab n Ω T I (j+2) f s).val
  let F (l : Fin (j+2)) : Module.Dual ℝ (E l) :=
    (innerSL ℝ (PolynomialModule.eval (R.node l) g)).toLinearMap.comp (L.comp (E l).subtype)
  letI : FiniteDimensional ℝ S := hS
  letI : FiniteDimensional ℝ D := FiniteDimensional.of_injective (Submodule.inclusion hD) (Submodule.inclusion_injective hD)
  have he l : E l ≤ S := by dsimp only [E]; split <;> first | exact hD | exact le_rfl
  have hf l : FiniteDimensional ℝ (E l) := by
    by_cases h : l = Fin.last (j+1)
    · rw [show E l = D from if_pos h]
      infer_instance
    · rw [show E l = S from if_neg h]
      infer_instance
  obtain ⟨P,⟨hp,hl,hs,ht⟩,hu⟩ := R.polynomialSlab_existsUnique_internal n Ω E hf x F
  have hnode : R.node = I.rightRadauNode s j := I.rightRadauSelectedPhysicalRuleAllInternal_node s j
  have hlast : R.node (Fin.last (j+1)) = I.cut s.succ := R.last_eq_right
  refine ⟨P,⟨hp,hl,?_,?_,?_⟩,?_⟩
  · exact fun t _ => R.polynomial_eval_mem_of_stage_mem_internal S P hp (hl ▸ hx) (fun l => he l (hs l)) t
  · have hd := hs (Fin.last (j+1))
    simpa only [E,if_pos rfl,hlast] using hd
  · intro l v hv
    rw [← hnode,← heatRadauPolynomialResidualLinear_apply_internal]
    exact ht l ⟨v,hv⟩
  · rintro A ⟨hdeg,hleft,hval,hout,hweak⟩
    apply hu
    refine ⟨hdeg,hleft,?_,?_⟩
    · intro l
      by_cases hl' : l = Fin.last (j+1)
      · subst l
        simpa only [E,if_pos rfl,hlast] using hout
      · rw [show E l = S from if_neg hl',hnode]
        exact hval _ (I.rightRadauNode_mem_slab s j l)
    · intro l v
      rw [heatRadauPolynomialResidualLinear_apply_internal]
      change _ = inner ℝ (PolynomialModule.eval (R.node l) g) v.val.value.val
      rw [hnode]
      exact hweak l v.val v.property

end SpaceTimeOptimality.Optimality
