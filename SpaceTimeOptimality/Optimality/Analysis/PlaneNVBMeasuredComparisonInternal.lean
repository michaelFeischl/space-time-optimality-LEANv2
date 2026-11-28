module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBMeasuredEstimatorInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBInitialComparisonInternal

/-! The measured estimator on the full admissible planar comparison class
uses a single initial datum and load at all budgets. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} {T : {t : ℝ // 0<t}}
local notation "Mesh" => PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T

/-- The first refined time slab inherits the first original spatial mesh
and all its prescribed initial FE values, through any permitted history. -/
theorem first_fe_of_reachable_internal {P Q : Mesh} (k : {t : ℕ // 2≤t})
    (h : Relation.ReflTransGen (RefinementStepInternal k) P Q) (p : {s : ℕ // 1≤s}) :
    planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩) ⊆
      planeNVBConformingFESpace p (Q.spatial ⟨0,Q.time.slabCount_pos⟩) := by
  let j : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
  obtain ⟨i,sub,refin⟩ := (reachable_parent_internal h).2 j
  have b := (Ioc_subset_Ioc_iff (Q.time.cut_strictMono j.castSucc_lt_succ)).mp sub
  have le : P.time.cut i.castSucc≤0 := b.2.trans_eq Q.time.cut_zero
  have eq : P.time.cut i.castSucc=P.time.cut 0 :=
    le_antisymm (P.time.cut_zero ▸ le) (P.time.cut_strictMono.monotone (Fin.zero_le _))
  have first : i=(⟨0,P.time.slabCount_pos⟩ : Fin P.time.slabCount) :=
    Fin.ext (congrArg (fun l : Fin (P.time.slabCount+1) => l.val) (P.time.cut_strictMono.injective eq))
  rw [first] at refin
  exact PlaneNVBMeshV2.feSpace_subset_of_history_internal _ _ p
    ((PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp refin)

variable [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T) (j : ℕ) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c})
    (p : {t : ℕ // 1≤t}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) (hx : x∈planeNVBConformingFESpace p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))) (hf : HeatModelLoadHasInitialH1 ⟨2,Nat.zero_lt_succ 1⟩ Ω T P.time f)

noncomputable def comparisonEstimatorInternal (Q : ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr P) : ENNReal :=
  ENNReal.ofReal (Q.val.measuredEstimatorInternal P.time j (reachable_parent_internal Q.property.1).1 p x
    (first_fe_of_reachable_internal _ Q.property.1 p hx) f hf)

/-- Best achievable measured estimator at real-scaled physical prism budget.
The cost multiplier C is outside the mesh quantifier. -/
noncomputable def bestMeasuredEstimatorInternal (C : ℝ) (N : ℕ) : ENNReal :=
  sInf (P.comparisonEstimatorInternal j Cg Cr p x hx f hf ''
    {q : ComparisonMeshInternal ⟨j+2,Nat.le_add_left 2 j⟩ Cg Cr P | C*(q.val.prismCount:ℝ)≤N})

theorem bestMeasured_initial_internal (C : ℝ) (hC : 1<C) :
    P.bestMeasuredEstimatorInternal j Cg Cr p x hx f hf C P.prismCount=⊤ :=
  P.initial_comparison_inf_internal _ Cg Cr C hC _

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
