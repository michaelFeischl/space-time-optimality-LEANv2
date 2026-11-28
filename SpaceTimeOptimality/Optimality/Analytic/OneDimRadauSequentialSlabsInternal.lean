module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimRadauReducedSpaceInclusionsInternal
public import Mathlib.Algebra.Polynomial.Module.Basic
import Mathlib.Order.Fin.Basic

/-! Successive solution of local slab problems. A reduced right-endpoint
value is an admissible input for the next spatial mesh. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Local fixed-slab existence for every incoming FE value yields one family
with matching cuts and with the prescribed first value. -/
theorem oneDimRadau_exists_compatible_local_polynomials
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (tEnd : {t : ℝ // 0 < t}) (Q : OneDimSpaceTimeMesh domain rootCount tEnd) (p : {q : ℕ // 1 ≤ q})
    (C : Fin Q.time.slabCount → PolynomialModule ℝ (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain) → Prop)
    (x₀ : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hx₀ : x₀ ∈ oneDimConformingFESpace domain rootCount p (Q.spatial ⟨0, Q.time.slabCount_pos⟩))
    (hlocal : ∀ i x, x ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i) →
      ∃ P, C i P ∧ PolynomialModule.eval (Q.time.cut i.castSucc) P = x ∧
        PolynomialModule.eval (Q.time.cut i.succ) P ∈ oneDimConformingFESpace domain rootCount p (Q.reducedSpatial i)) :
    ∃ P : Fin Q.time.slabCount → PolynomialModule ℝ (SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain),
      (∀ i, C i (P i)) ∧ PolynomialModule.eval (0 : ℝ) (P ⟨0, Q.time.slabCount_pos⟩) = x₀ ∧
      ∀ i j : Fin Q.time.slabCount, i.succ = j.castSucc →
        PolynomialModule.eval (Q.time.cut i.succ) (P i) = PolynomialModule.eval (Q.time.cut j.castSucc) (P j) := by
  classical
  let X := SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain
  let E (j : Fin (Q.time.slabCount + 1)) := {v : X // ∀ i : Fin Q.time.slabCount, i.castSucc = j →
    v ∈ oneDimConformingFESpace domain rootCount p (Q.spatial i)}
  let first : E 0 := ⟨x₀, by
    intro i hi
    have heq : i = ⟨0, Q.time.slabCount_pos⟩ := Fin.ext (congrArg (fun j : Fin (Q.time.slabCount + 1) => j.val) hi)
    exact heq ▸ hx₀⟩
  have step (i : Fin Q.time.slabCount) (x : E i.castSucc) :
      ∃ P, C i P ∧ PolynomialModule.eval (Q.time.cut i.castSucc) P = x.val ∧
        ∃ y : E i.succ, PolynomialModule.eval (Q.time.cut i.succ) P = y.val := by
    obtain ⟨P, hC, hleft, hred⟩ := hlocal i x.val (x.property i rfl)
    refine ⟨P, hC, hleft, ⟨⟨_, ?_⟩, rfl⟩⟩
    intro j hj
    have hval : j.val = i.val + 1 := congrArg Fin.val hj
    have hj' : i.val + 1 < Q.time.slabCount := hval ▸ j.isLt
    have heq : j = ⟨i.val + 1, hj'⟩ := Fin.ext hval
    exact heq ▸ Q.reducedFE_subset_next p i hj' hred
  choose localP hC hleft hright using step
  choose next hnext using hright
  let w (j : Fin (Q.time.slabCount + 1)) : E j := Fin.induction first next j
  let P i := localP i (w i.castSucc)
  refine ⟨P, fun i => hC i _, ?_, ?_⟩
  · let i₀ : Fin Q.time.slabCount := ⟨0, Q.time.slabCount_pos⟩
    have hi := hleft i₀ (w 0)
    have hcut : Q.time.cut i₀.castSucc = 0 := Q.time.cut_zero
    rw [hcut] at hi
    exact hi
  · intro i j hij
    calc
      _ = (w i.succ).val := hnext i (w i.castSucc)
      _ = (w j.castSucc).val := congrArg (fun t => (w t).val) hij
      _ = _ := (hleft j (w j.castSucc)).symm

end SpaceTimeOptimality.Optimality
