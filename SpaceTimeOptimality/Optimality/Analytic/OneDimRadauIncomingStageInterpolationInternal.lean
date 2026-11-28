module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNode
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10AddCommGroupInstance
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10ModuleInstance
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpace
public import SpaceTimeOptimality.Optimality.Spatial.OneDimReducedSpatialAnchor
public import Mathlib.Algebra.Polynomial.Module.Basic
public import Mathlib.Basic.Real.Basic
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeInterpolationInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleFiniteNodeSubmoduleInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalSubmoduleInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal
import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2Submodule

public section

open TopologicalSpace Set

namespace SpaceTimeOptimality.Optimality

/-- The incoming value and all right-Radau stages determine one local trial
polynomial. FE membership of the data persists throughout the actual slab;
the right-cut value retains the source's reduced-space condition. -/
theorem oneDimRadau_incomingStage_existsUnique_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (i : Fin Q.time.slabCount)
    (incoming : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (stage : Fin (k.val - 2 + 2) →
      SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hincoming : incoming ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i))
    (hstage : ∀ a, stage a ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i))
    (hfinal : stage (Fin.last (k.val - 2 + 1)) ∈
      oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i)) :
    ∃! P : {P : PolynomialModule ℝ
        (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) //
        ∀ m : ℕ, k.val < m → P.coeff m = 0},
      PolynomialModule.eval (Q.time.cut i.castSucc) P.val = incoming ∧
      (∀ a, PolynomialModule.eval (Q.time.rightRadauNode i (k.val - 2) a) P.val =
        stage a) ∧
      (∀ t ∈ Q.time.slab i,
        PolynomialModule.eval t P.val ∈
          oneDimConformingFESpace domain rootCount p (Q.spatial i)) ∧
      PolynomialModule.eval (Q.time.cut i.succ) P.val ∈
        oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) := by
  classical
  let j : ℕ := k.val - 2
  let S := oneDimConformingFESpaceSubmodule domain rootCount p (Q.spatial i)
  let r : Fin (j + 3) → ℝ :=
    Fin.cons (Q.time.cut i.castSucc) (Q.time.rightRadauNode i j)
  let z : Fin (j + 3) → SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain :=
    Fin.cons incoming stage
  have hmem (x : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) :
      x ∈ S ↔ x ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i) := by
    change x ∈ (S : Set _) ↔ _
    rw [show (S : Set _) = oneDimConformingFESpace domain rootCount p (Q.spatial i) from
      oneDimConformingFESpaceSubmodule_coe domain rootCount p (Q.spatial i)]
  have hnot : Q.time.cut i.castSucc ∉ Set.range (Q.time.rightRadauNode i j) := by
    rintro ⟨a, ha⟩
    exact (ne_of_gt (Q.time.rightRadauNode_mem_slab i j a).1) ha
  have hr : Function.Injective r := by
    simpa only [r] using Fin.cons_injective_of_injective hnot
      (Q.time.rightRadauNode_injective i j)
  obtain ⟨⟨P, hdeg⟩, hval, _⟩ :=
    heatPolynomialModule_fin_nodes_existsUnique_internal r hr z
  have hdegk : ∀ m : ℕ, k.val < m → P.coeff m = 0 := by
    intro m hm
    exact hdeg m (by dsimp [j]; omega)
  have hleft : PolynomialModule.eval (Q.time.cut i.castSucc) P = incoming := by
    simpa only [r, z, Fin.cons_zero] using hval (0 : Fin (j + 3))
  have hstages : ∀ a : Fin (j + 2),
      PolynomialModule.eval (Q.time.rightRadauNode i j a) P = stage a := by
    intro a
    simpa only [r, z, Fin.cons_succ] using hval a.succ
  have hnodeS : ∀ a : Fin (j + 3), PolynomialModule.eval (r a) P ∈ S := by
    intro a
    rw [hval a]
    cases a using Fin.cases with
    | zero => simpa only [z, Fin.cons_zero] using (hmem incoming).2 hincoming
    | succ a => simpa only [z, Fin.cons_succ] using (hmem (stage a)).2 (hstage a)
  have hcoeff : ∀ m : ℕ, P.coeff m ∈ S :=
    heatPolynomialModule_coeff_mem_submodule_of_fin_node_values_internal
      S r P hr hdeg hnodeS
  have hFE (t : ℝ) :
      PolynomialModule.eval t P ∈
        oneDimConformingFESpace domain rootCount p (Q.spatial i) :=
    (hmem _).1 (heatPolynomialModule_eval_mem_submodule_internal S P hcoeff t)
  have hright : PolynomialModule.eval (Q.time.cut i.succ) P ∈
      oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i) := by
    have hh := hstages (Fin.last (j + 1))
    rw [Q.time.rightRadauNode_last] at hh
    rw [hh]
    exact hfinal
  refine ⟨⟨P, hdegk⟩, ⟨hleft, hstages, fun t _ => hFE t, hright⟩, ?_⟩
  intro P' hP'
  apply Subtype.ext
  apply heatPolynomialModule_eq_of_fin_nodes_internal r hr P'.val P
  · intro m hm
    exact P'.property m (by dsimp [j] at hm; omega)
  · exact hdeg
  · intro a
    cases a using Fin.cases with
    | zero =>
        simpa only [r, Fin.cons_zero] using hP'.1.trans hleft.symm
    | succ a =>
        simpa only [r, Fin.cons_succ] using (hP'.2.1 a).trans (hstages a).symm

end SpaceTimeOptimality.Optimality
