module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFESpaceL2Submodule
import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal

/-! The early and reduced endpoint equations of the collocation
predicate, indexed uniformly by the physical stages of one slab. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

def oneDimRadauLocalTestEquationsInternal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q}) (i : Fin Q.time.slabCount)
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (P : PolynomialModule ℝ (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)) : Prop := by
  let n : {d : ℕ // 0 < d} := ⟨1, Nat.zero_lt_succ 0⟩
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
    ⟨domain.openDomain_isBounded⟩
  exact ∀ l : Fin (k.val - 2 + 2), ∀ v : SpatialH10 n domain.openDomain,
    v ∈ oneDimConformingFESpace domain rootCount p
      (if l = Fin.last (k.val - 2 + 1) then Q.reducedSpatial i else Q.spatial i) →
    let t := Q.time.rightRadauNode i (k.val - 2) l
    inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)).value.val v.value.val +
      inner ℝ (SpatialH10.gradient n domain.openDomain (PolynomialModule.eval t P))
        (SpatialH10.gradient n domain.openDomain v) =
      inner ℝ (PolynomialModule.eval t (heatTemporalProjectLoadOnSlab n domain.openDomain
          tEnd Q.time k.val load i).val) v.value.val

end SpaceTimeOptimality.Optimality
