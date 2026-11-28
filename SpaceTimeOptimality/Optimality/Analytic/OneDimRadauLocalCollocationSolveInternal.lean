module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauFiniteStageSolvabilityInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauLocalStageReconstructionInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauLocalTestEquationsInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEStageDimensionInternal
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Tactic.Linarith

/-! The polynomial on one physical slab with prescribed incoming FE value
and with the actual projected right-hand side. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem derivative_eval_add {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (P S : PolynomialModule ℝ V) (t : ℝ) :
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P + S)) =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P) +
        PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal S) := by
  apply (heatPolynomialModule_hasDerivAt_eval_internal (P + S) t).unique
  simp only [map_add]
  exact (heatPolynomialModule_hasDerivAt_eval_internal P t).add (heatPolynomialModule_hasDerivAt_eval_internal S t)

theorem oneDimRadauLocalTestEquations_exists_of_physical_rule
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (i : Fin Q.time.slabCount)
    (R : HeatRightRadauRuleInternal (k.val - 2 + 2) (by omega)
      (Q.time.cut i.castSucc) (Q.time.cut i.succ) (Q.time.cut_strictMono i.castSucc_lt_succ))
    (hnodes : R.node = Q.time.rightRadauNode i (k.val - 2))
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (x : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hx : x ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i)) :
    ∃ P : PolynomialModule ℝ (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      ((∀ m, k.val < m → P.coeff m = 0) ∧
        (∀ t ∈ Q.time.slab i, PolynomialModule.eval t P ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
        oneDimRadauLocalTestEquationsInternal domain rootCount tEnd Q p k i load P) ∧
      PolynomialModule.eval (Q.time.cut i.castSucc) P = x ∧ PolynomialModule.eval (Q.time.cut i.succ) P ∈
        oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let n : {d : ℕ // 0 < d} := ⟨1, Nat.zero_lt_succ 0⟩
  let E := oneDimRadauLocalStageSpaceInternal domain rootCount tEnd Q p k i
  let K := oneDimRadauLocalStageReconstructionInternal domain rootCount tEnd Q p k i
  let tN := Q.time.rightRadauNode i (k.val - 2)
  let M (l : Fin (k.val - 2 + 2)) :=
    if l = Fin.last (k.val - 2 + 1) then Q.reducedSpatial i else Q.spatial i
  have hE (l : Fin (k.val - 2 + 2)) : E l = oneDimConformingFESpaceSubmodule domain rootCount p (M l) := by
    by_cases h : l = Fin.last (k.val - 2 + 1) <;>
      simp only [E, M, oneDimRadauLocalStageSpaceInternal, h, if_true, if_false]
  have hfin l : FiniteDimensional ℝ (E l) := by
    rw [hE]; exact oneDimConformingFESpaceSubmodule_finiteDimensional domain rootCount p _
  have hmem (M' : OneDimForestMesh domain rootCount) (w : SpatialH10 n domain.openDomain) :
      w ∈ oneDimConformingFESpace domain rootCount p M' ↔
        w ∈ oneDimConformingFESpaceSubmodule domain rootCount p M' := by
    change _ ↔ w ∈ (oneDimConformingFESpaceSubmodule domain rootCount p M' : Set _)
    rw [oneDimConformingFESpaceSubmodule_coe]
  let xin : oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i) := ⟨x, (hmem _ _).mp hx⟩
  let U := oneDimRadauLocalIncomingLiftInternal domain rootCount tEnd Q p k i xin
  obtain ⟨hUdeg, hUleft, hUst, hUFE, hUred⟩ :=
    oneDimRadauLocalIncomingLiftInternal_spec domain rootCount tEnd Q p k i xin
  let L := spatialH10ValueLinear n domain.openDomain
  let F l := PolynomialModule.eval (tN l)
    (heatTemporalProjectLoadOnSlab n domain.openDomain tEnd Q.time k.val load i).val
  let d := fun P : PolynomialModule ℝ (SpatialH10 n domain.openDomain) => heatPolynomialModuleDerivativeInternal P
  let g (l : Fin (k.val - 2 + 2)) : Module.Dual ℝ (E l) :=
    (innerSL ℝ (F l - L (PolynomialModule.eval (tN l) (d U)))).toLinearMap.comp (L.comp (E l).subtype)
  have hs s := oneDimRadauLocalStageReconstructionInternal_spec domain rootCount tEnd Q p k i s
  obtain ⟨s, hsolve, _⟩ := R.stageSystem_existsUnique_internal n domain.openDomain E hfin K
    (fun s m hm => (hs s).1 m (by omega)) (fun s => (hs s).2.1)
    (fun s l => by rw [hnodes]; exact (hs s).2.2.1 l) g
  let S := K s
  obtain ⟨hSdeg, hSleft, _, hSFE, hSred⟩ := hs s
  refine ⟨U + S, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro m hm
    change U.coeff m + (K s).coeff m = 0
    rw [show U.coeff m = 0 from hUdeg m hm, hSdeg m hm, add_zero]
  · intro t ht
    rw [map_add]
    exact (hmem _ _).2 (Submodule.add_mem _ ((hmem _ _).1 (hUFE t ht)) ((hmem _ _).1 (hSFE t ht)))
  · intro l v hv
    have hv' : v ∈ E l := by rw [hE]; exact (hmem _ _).1 hv
    let w : E l := ⟨v, hv'⟩
    have h := hsolve l w
    rw [hnodes] at h
    change inner ℝ (L (PolynomialModule.eval (tN l) (d S))) (L v) +
      inner ℝ (SpatialH10.gradient n domain.openDomain (PolynomialModule.eval (tN l) S))
        (SpatialH10.gradient n domain.openDomain v) =
      inner ℝ (F l - L (PolynomialModule.eval (tN l) (d U))) (L v) at h
    rw [inner_sub_left] at h
    change inner ℝ (L (PolynomialModule.eval (tN l) (heatPolynomialModuleDerivativeInternal (U + S)))) (L v) +
      inner ℝ (SpatialH10.gradient n domain.openDomain (PolynomialModule.eval (tN l) (U + S)))
        (SpatialH10.gradient n domain.openDomain v) = inner ℝ (F l) (L v)
    rw [derivative_eval_add, L.map_add, inner_add_left, map_add, hUst l, zero_add]
    linarith
  · rw [map_add, hUleft, show PolynomialModule.eval (Q.time.cut i.castSucc) S = 0 from hSleft, add_zero]
  · rw [map_add]
    exact (hmem _ _).2 (Submodule.add_mem _ ((hmem _ _).1 hUred) ((hmem _ _).1 hSred))

end SpaceTimeOptimality.Optimality
