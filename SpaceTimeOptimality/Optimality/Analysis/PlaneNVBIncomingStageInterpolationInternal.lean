module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBHomogeneousRadauStagesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalSubmoduleInternal

/-! Interpolate one actual planar time slab from its incoming value and all
physical right-Radau stages, with active and outgoing reduced FE constraints. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω

/-- The actual incoming cut plus all `k` physical Radau nodes determine one
degree-`k` active-FE polynomial. The final Radau node is the reduced-FE trace. -/
theorem PlaneNVBSpaceTimeMeshV2.incomingRadauStage_existsUnique_internal
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) (v₀ : V₂)
    (s : Fin (k.val-2+2) → V₂)
    (h₀ : v₀ ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i))
    (hs : ∀ l, s l ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i))
    (hr : s (Fin.last (k.val-2+1)) ∈
      planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i)) :
    ∃! P : PolynomialModule ℝ V₂,
      (∀ m, k.val < m → P.coeff m = 0) ∧
      PolynomialModule.eval (Q.time.cut i.castSucc) P = v₀ ∧
      (∀ l, PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l) P = s l) ∧
      (∀ t, PolynomialModule.eval t P ∈ planeNVBConformingFESubmoduleInternal p (Q.spatial i)) ∧
      PolynomialModule.eval (Q.time.cut i.succ) P ∈
        planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i) := by
  let S := planeNVBConformingFESubmoduleInternal p (Q.spatial i)
  let nodes : Fin ((k.val-2+2)+1) → ℝ :=
    Fin.cons (Q.time.cut i.castSucc) (Q.time.rightRadauNode i (k.val-2))
  let vals : Fin ((k.val-2+2)+1) → V₂ := Fin.cons v₀ s
  have hnot : Q.time.cut i.castSucc ∉ Set.range (Q.time.rightRadauNode i (k.val-2)) := by
    rintro ⟨l,hl⟩
    exact (ne_of_gt (Q.time.rightRadauNode_mem_slab i (k.val-2) l).1) hl
  have hinj : Function.Injective nodes :=
    Fin.cons_injective_of_injective hnot (Q.time.rightRadauNode_injective i (k.val-2))
  obtain ⟨W,hW,huniq⟩ := heatPolynomialModule_fin_nodes_existsUnique_internal nodes hinj vals
  let P := W.val
  have hdegree : ∀ m, k.val < m → P.coeff m = 0 := by
    intro m hm
    have hk : k.val-2+2=k.val := by omega
    exact W.property m (by omega)
  have heval₀ : PolynomialModule.eval (Q.time.cut i.castSucc) P = v₀ := by
    simpa only [P,nodes,vals,Fin.cons_zero] using hW (0 : Fin ((k.val-2+2)+1))
  have heval (l) : PolynomialModule.eval (Q.time.rightRadauNode i (k.val-2) l) P = s l := by
    simpa only [P,nodes,vals,Fin.cons_succ] using hW l.succ
  have hnode : ∀ l : Fin ((k.val-2+2)+1), PolynomialModule.eval (nodes l) P ∈ S := by
    intro l
    cases l using Fin.cases with
    | zero => simpa only [nodes,Fin.cons_zero,heval₀] using h₀
    | succ l => simpa only [nodes,Fin.cons_succ,heval] using hs l
  have hcoeff : ∀ m, P.coeff m ∈ S :=
    heatPolynomialModule_coeff_mem_submodule_of_fin_node_values_internal S nodes P hinj W.property hnode
  have hactive (t) : PolynomialModule.eval t P ∈ S :=
    heatPolynomialModule_eval_mem_submodule_internal S P hcoeff t
  have hright : PolynomialModule.eval (Q.time.cut i.succ) P ∈
      planeNVBConformingFESubmoduleInternal p (planeNVBReducedSpatialInternal Q.time Q.spatial i) := by
    rw [← Q.time.rightRadauNode_last i (k.val-2)]
    exact (heval _).symm ▸ hr
  refine ⟨P,⟨hdegree,heval₀,heval,hactive,hright⟩,?_⟩
  intro R hR
  apply heatPolynomialModule_eq_of_fin_nodes_internal nodes hinj
  · intro m hm
    exact hR.1 m (by omega)
  · exact W.property
  · intro l
    cases l using Fin.cases with
    | zero => simpa only [nodes,Fin.cons_zero,vals,Fin.cons_zero] using hR.2.1.trans heval₀.symm
    | succ l => simpa only [nodes,Fin.cons_succ,vals,Fin.cons_succ] using (hR.2.2.1 l).trans (heval l).symm

end SpaceTimeOptimality.Optimality
