module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialFiniteNodeInterpolationLinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauIncomingStageInterpolationInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimRadauReducedSpaceInclusionsInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeSubmoduleInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalSubmoduleInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal
import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2Submodule

/-! Linear reconstruction of one actual slab polynomial from stage values. -/

@[expose] public section

open TopologicalSpace Set

namespace SpaceTimeOptimality.Optimality

/-- The actual stage test space: the reduced FE space at the last Radau node
and the current FE space at every earlier node. -/
noncomputable def oneDimRadauLocalStageSpaceInternal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) (l : Fin (k.val - 2 + 2)) :
    Submodule ℝ (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :=
  if l = Fin.last (k.val - 2 + 1) then
    oneDimConformingFESpaceSubmodule domain rootCount p (Q.reducedSpatial i)
  else oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i)

private theorem oneDimRadauLocalStageSpace_subset_current
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) (l : Fin (k.val - 2 + 2)) :
    oneDimRadauLocalStageSpaceInternal domain rootCount tEnd Q p k i l ≤
      oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i) := by
  by_cases hl : l = Fin.last (k.val - 2 + 1)
  · simp only [oneDimRadauLocalStageSpaceInternal, if_pos hl]
    intro x hx
    have hx' : x ∈ oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) := by
      change x ∈ (oneDimConformingFESpaceSubmodule domain rootCount p (Q.reducedSpatial i) : Set _)
        at hx
      rwa [oneDimConformingFESpaceSubmodule_coe] at hx
    have hy' := (Q.reducedFE_subset_current p i) hx'
    change x ∈ (oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i) : Set _)
    rwa [oneDimConformingFESpaceSubmodule_coe]
  · simp only [oneDimRadauLocalStageSpaceInternal, if_neg hl, le_refl]

/-- Stage subtypes become ambient `H₀¹` values by one linear map. -/
def oneDimRadauLocalStageValuesInternal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) :
    (∀ l, oneDimRadauLocalStageSpaceInternal domain rootCount tEnd Q p k i l) →ₗ[ℝ]
      (Fin (k.val - 2 + 2) → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) where
  toFun s l := (s l).val
  map_add' s t := by funext l; rfl
  map_smul' c s := by funext l; rfl

/-- The zero-incoming local trial reconstruction is linear in the legal stage
values. -/
noncomputable def oneDimRadauLocalStageReconstructionInternal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) :
    (∀ l, oneDimRadauLocalStageSpaceInternal domain rootCount tEnd Q p k i l) →ₗ[ℝ]
      PolynomialModule ℝ (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) := by
  have hnot : Q.time.cut i.castSucc ∉
      Set.range (Q.time.rightRadauNode i (k.val - 2)) := by
    rintro ⟨l, hl⟩
    exact (ne_of_gt (Q.time.rightRadauNode_mem_slab i (k.val - 2) l).1) hl
  exact (heatPolynomialFiniteNodeZeroIncomingLinearInternal
    (Q.time.cut i.castSucc) (Q.time.rightRadauNode i (k.val - 2)) hnot
      (Q.time.rightRadauNode_injective i (k.val - 2))).comp
      (oneDimRadauLocalStageValuesInternal domain rootCount tEnd Q p k i)

/-- The reconstruction has the exact source cutoff, zero incoming value,
actual stage values, and FE membership throughout the slab. -/
theorem oneDimRadauLocalStageReconstructionInternal_spec
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount)
    (s : ∀ l, oneDimRadauLocalStageSpaceInternal domain rootCount tEnd Q p k i l) :
    let P := oneDimRadauLocalStageReconstructionInternal domain rootCount tEnd Q p k i s
    (∀ m, k.val < m → P.coeff m = 0) ∧
    PolynomialModule.eval (Q.time.cut i.castSucc) P = 0 ∧
    (∀ l, PolynomialModule.eval (Q.time.rightRadauNode i (k.val - 2) l) P = (s l).val) ∧
    (∀ t ∈ Q.time.slab i,
      PolynomialModule.eval t P ∈
        oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
    PolynomialModule.eval (Q.time.cut i.succ) P ∈
      oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) := by
  let P := oneDimRadauLocalStageReconstructionInternal domain rootCount tEnd Q p k i s
  let r := Q.time.rightRadauNode i (k.val - 2)
  have hnot : Q.time.cut i.castSucc ∉ Set.range r := by
    rintro ⟨l, hl⟩
    exact (ne_of_gt (Q.time.rightRadauNode_mem_slab i (k.val - 2) l).1) hl
  have hr : Function.Injective r := Q.time.rightRadauNode_injective i (k.val - 2)
  obtain ⟨hdeg, hleft, hstages⟩ :=
    heatPolynomialFiniteNodeZeroIncomingLinearInternal_spec
      (Q.time.cut i.castSucc) r hnot hr
      (oneDimRadauLocalStageValuesInternal domain rootCount tEnd Q p k i s)
  have hP : P = heatPolynomialFiniteNodeZeroIncomingLinearInternal
      (Q.time.cut i.castSucc) r hnot hr
      (oneDimRadauLocalStageValuesInternal domain rootCount tEnd Q p k i s) := rfl
  rw [← hP] at hdeg hleft hstages
  have hstages' (l) : PolynomialModule.eval (r l) P = (s l).val := hstages l
  let S := oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i)
  let nodes : Fin ((k.val - 2 + 2) + 1) → ℝ := Fin.cons (Q.time.cut i.castSucc) r
  have hnode (l : Fin ((k.val - 2 + 2) + 1)) :
      PolynomialModule.eval (nodes l) P ∈ S := by
    cases l using Fin.cases with
    | zero => simpa only [nodes, Fin.cons_zero, hleft] using S.zero_mem
    | succ l =>
        rw [show nodes l.succ = r l from rfl, hstages' l]
        exact oneDimRadauLocalStageSpace_subset_current domain rootCount tEnd Q p k i l (s l).property
  have hinj : Function.Injective nodes :=
    Fin.cons_injective_of_injective hnot hr
  have hcoeff : ∀ m, P.coeff m ∈ S :=
    heatPolynomialModule_coeff_mem_submodule_of_fin_node_values_internal
      S nodes P hinj hdeg hnode
  refine ⟨?_, hleft, hstages', ?_, ?_⟩
  · intro m hm
    exact hdeg m (by omega)
  · intro t ht
    have hmem := heatPolynomialModule_eval_mem_submodule_internal S P hcoeff t
    change PolynomialModule.eval t P ∈ S at hmem
    change PolynomialModule.eval t P ∈ (S : Set _) at hmem
    rw [oneDimConformingFESpaceSubmodule_coe] at hmem
    exact hmem
  · have hf := hstages' (Fin.last (k.val - 2 + 1))
    dsimp only [r] at hf
    rw [Q.time.rightRadauNode_last] at hf
    rw [hf]
    have hs := (s (Fin.last (k.val - 2 + 1))).property
    change (s (Fin.last (k.val - 2 + 1))).val ∈
      oneDimRadauLocalStageSpaceInternal domain rootCount tEnd Q p k i
        (Fin.last (k.val - 2 + 1)) at hs
    simp only [oneDimRadauLocalStageSpaceInternal, if_pos rfl] at hs
    change (s (Fin.last (k.val - 2 + 1))).val ∈
      (oneDimConformingFESpaceSubmodule domain rootCount p (Q.reducedSpatial i) : Set _) at hs
    rwa [oneDimConformingFESpaceSubmodule_coe] at hs

/-- Incoming FE data, followed by zero values at all physical Radau nodes. -/
noncomputable def oneDimRadauLocalIncomingValuesInternal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) :
    (oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i)) →ₗ[ℝ]
      (Fin ((k.val - 2 + 2) + 1) →
        SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) where
  toFun u := Fin.cons u.val (fun _ => 0)
  map_add' u v := by
    funext l
    cases l using Fin.cases with
    | zero => rfl
    | succ l => simp
  map_smul' c u := by
    funext l
    cases l using Fin.cases with
    | zero => rfl
    | succ l => simp

/-- The complementary linear lift of an incoming FE value with every stage
equal to zero. -/
noncomputable def oneDimRadauLocalIncomingLiftInternal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount) :
    (oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i)) →ₗ[ℝ]
      PolynomialModule ℝ (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) := by
  let r := Q.time.rightRadauNode i (k.val - 2)
  have hnot : Q.time.cut i.castSucc ∉ Set.range r := by
    rintro ⟨l, hl⟩
    exact (ne_of_gt (Q.time.rightRadauNode_mem_slab i (k.val - 2) l).1) hl
  exact (heatPolynomialFiniteNodeInterpolationLinearInternal
    (Fin.cons (Q.time.cut i.castSucc) r)
    (Fin.cons_injective_of_injective hnot (Q.time.rightRadauNode_injective i (k.val - 2)))).comp
      (oneDimRadauLocalIncomingValuesInternal domain rootCount tEnd Q p k i)

/-- The incoming lift has degree at most `k`, matches the incoming value,
vanishes at all stages, lies in the current FE space throughout the slab,
and has a reduced-space right-cut value. -/
theorem oneDimRadauLocalIncomingLiftInternal_spec
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount)
    (incoming : oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i)) :
    let P := oneDimRadauLocalIncomingLiftInternal domain rootCount tEnd Q p k i incoming
    (∀ m, k.val < m → P.coeff m = 0) ∧
    PolynomialModule.eval (Q.time.cut i.castSucc) P = incoming.val ∧
    (∀ l, PolynomialModule.eval (Q.time.rightRadauNode i (k.val - 2) l) P = 0) ∧
    (∀ t ∈ Q.time.slab i,
      PolynomialModule.eval t P ∈
        oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
    PolynomialModule.eval (Q.time.cut i.succ) P ∈
      oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) := by
  let P := oneDimRadauLocalIncomingLiftInternal domain rootCount tEnd Q p k i incoming
  let r := Q.time.rightRadauNode i (k.val - 2)
  let nodes : Fin ((k.val - 2 + 2) + 1) → ℝ :=
    Fin.cons (Q.time.cut i.castSucc) r
  have hnot : Q.time.cut i.castSucc ∉ Set.range r := by
    rintro ⟨l, hl⟩
    exact (ne_of_gt (Q.time.rightRadauNode_mem_slab i (k.val - 2) l).1) hl
  have hinj : Function.Injective nodes :=
    Fin.cons_injective_of_injective hnot (Q.time.rightRadauNode_injective i (k.val - 2))
  obtain ⟨hdeg, hval⟩ := heatPolynomialFiniteNodeInterpolationLinearInternal_spec
    nodes hinj (oneDimRadauLocalIncomingValuesInternal domain rootCount tEnd Q p k i incoming)
  have hP : P = heatPolynomialFiniteNodeInterpolationLinearInternal nodes hinj
      (oneDimRadauLocalIncomingValuesInternal domain rootCount tEnd Q p k i incoming) := rfl
  rw [← hP] at hdeg hval
  have hleft : PolynomialModule.eval (Q.time.cut i.castSucc) P = incoming.val := by
    simpa only [nodes, Fin.cons_zero, oneDimRadauLocalIncomingValuesInternal,
      LinearMap.coe_mk, AddHom.coe_mk] using hval 0
  have hstage : ∀ l, PolynomialModule.eval (r l) P = 0 := by
    intro l
    simpa only [nodes, Fin.cons_succ, oneDimRadauLocalIncomingValuesInternal,
      LinearMap.coe_mk, AddHom.coe_mk] using hval l.succ
  have hincoming : incoming.val ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i) := by
    have h := incoming.property
    change incoming.val ∈
      (oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i) : Set _) at h
    rwa [oneDimConformingFESpaceSubmodule_coe] at h
  have hzeroCurrent : (0 : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) ∈
      oneDimConformingFESpace domain rootCount p (Q.spatial i) := by
    have h := (oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i)).zero_mem
    change (0 : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) ∈
      (oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i) : Set _) at h
    rwa [oneDimConformingFESpaceSubmodule_coe] at h
  have hzeroReduced : (0 : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) ∈
      oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) := by
    have h := (oneDimConformingFESpaceSubmodule domain rootCount p (Q.reducedSpatial i)).zero_mem
    change (0 : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) ∈
      (oneDimConformingFESpaceSubmodule domain rootCount p (Q.reducedSpatial i) : Set _) at h
    rwa [oneDimConformingFESpaceSubmodule_coe] at h
  obtain ⟨⟨T, hTdeg⟩, ⟨hTleft, hTstages, hTFE, hTred⟩, _⟩ :=
    oneDimRadau_incomingStage_existsUnique_internal domain rootCount tEnd Q p k i
      incoming.val (fun _ => 0) hincoming (fun _ => hzeroCurrent) hzeroReduced
  have hEq : P = T := by
    apply heatPolynomialModule_eq_of_fin_nodes_internal nodes hinj
    · exact hdeg
    · intro m hm
      exact hTdeg m (by omega)
    · intro l
      cases l using Fin.cases with
      | zero => simpa only [nodes, Fin.cons_zero] using hleft.trans hTleft.symm
      | succ l => simpa only [nodes, Fin.cons_succ] using (hstage l).trans (hTstages l).symm
  refine ⟨?_, hleft, ?_, ?_, ?_⟩
  · intro m hm
    exact hdeg m (by omega)
  · exact hstage
  · intro t ht
    change PolynomialModule.eval t P ∈
      oneDimConformingFESpace domain rootCount p (Q.spatial i)
    rw [hEq]
    exact hTFE t ht
  · change PolynomialModule.eval (Q.time.cut i.succ) P ∈
      oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i)
    rw [hEq]
    exact hTred

end SpaceTimeOptimality.Optimality
