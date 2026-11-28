module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchCreditSplitInternal
import SpaceTimeOptimality.Optimality.Spatial.OneDimPricedStoppingErrorInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! One-execution nonincrease and active-mark debit of dependent planar credit. -/

@[expose] public section

open Set
open scoped BigOperators

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- Raising only the marked penalty cannot increase truncated credit. -/
theorem creditSum_marked_le (s : PlaneNVBCappedSearchMemory a)
    (w A : PlaneNVBNode r → NNReal) (β : NNReal) (mark : s.LiveLeaf) :
    s.creditSum A β (s.markedPenalty w mark) ≤ s.creditPotential A β := by
  apply creditSum_mono_penalty
  intro n
  unfold markedPenalty
  split_ifs
  · exact le_self_add
  · exact le_rfl

/-- A positive active mark with matching auxiliary mass spends exactly β. -/
theorem creditSum_marked_add_eq (s : PlaneNVBCappedSearchMemory a)
    (w A : PlaneNVBNode r → NNReal) (β : NNReal) (mark : s.LiveLeaf)
    (positive : 0 < w mark.val)
    (active : β < (s.penalty mark + (w mark.val)⁻¹)⁻¹)
    (mass_eq : A mark.val = w mark.val) :
    s.creditSum A β (s.markedPenalty w mark) + β = s.creditPotential A β := by
  classical
  let leaf (i : Fin s.mesh.val.leafNodes.length) : s.LiveLeaf :=
    ⟨s.mesh.val.leafNodes.get i, List.get_mem _ _⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp mark.property
  have index_eq (i : Fin s.mesh.val.leafNodes.length) :
      (leaf i).val = mark.val ↔ i = j := by
    change s.mesh.val.leafNodes.get i = mark.val ↔ i = j
    rw [← hj]
    exact s.mesh.val.leafNodes_nodup.get_inj_iff
  have debit_sum : (∑ i : Fin s.mesh.val.leafNodes.length,
      if (leaf i).val = mark.val then β else 0) = β := by
    simp only [index_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have term (i : Fin s.mesh.val.leafNodes.length) :
      A (leaf i).val * (1 - β * s.markedPenalty w mark (leaf i)) +
          (if (leaf i).val = mark.val then β else 0) =
        A (leaf i).val * (1 - β * s.penalty (leaf i)) := by
    by_cases h : (leaf i).val = mark.val
    · have he : leaf i = mark := Subtype.ext h
      rw [he]
      simpa only [markedPenalty, ite_true, mass_eq] using
        oneDimBinev_active_credit_internal (w mark.val) (s.penalty mark) β positive active
    · simp only [markedPenalty, h, ite_false, add_zero]
  change (∑ i, A (leaf i).val * (1 - β * s.markedPenalty w mark (leaf i))) + β =
    ∑ i, A (leaf i).val * (1 - β * s.penalty (leaf i))
  calc
    _ = (∑ i, A (leaf i).val * (1 - β * s.markedPenalty w mark (leaf i))) +
        ∑ i, (if (leaf i).val = mark.val then β else 0) :=
      congrArg (fun x =>
        (∑ i, A (leaf i).val * (1 - β * s.markedPenalty w mark (leaf i))) + x) debit_sum.symm
    _ = _ := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => term i

/-- Every simultaneous execution is nondebiting for arbitrary truncated credit. -/
theorem creditPotential_execute_le
    (s u : PlaneNVBCappedSearchMemory a)
    (w A : PlaneNVBNode r → NNReal) (β : NNReal)
    (mark terminal : s.LiveLeaf)
    (subadditive : ∀ z, A (z.child false) + A (z.child true) ≤ A z)
    (split : u.mesh.val = s.mesh.val.splitRefinementEdgeStar terminal.val)
    (penalties : s.inherits_penalties u w mark terminal) :
    u.creditPotential A β ≤ s.creditPotential A β :=
  (creditPotential_split_le_marked s u w A β mark terminal subadditive split penalties).trans
    (creditSum_marked_le s w A β mark)

/-- One positive active execution with matching mark mass spends at least β,
irrespective of the simultaneous patch's size or whether the mark survives. -/
theorem creditPotential_execute_add_le
    (s u : PlaneNVBCappedSearchMemory a)
    (w A : PlaneNVBNode r → NNReal) (β : NNReal)
    (mark terminal : s.LiveLeaf)
    (subadditive : ∀ z, A (z.child false) + A (z.child true) ≤ A z)
    (split : u.mesh.val = s.mesh.val.splitRefinementEdgeStar terminal.val)
    (penalties : s.inherits_penalties u w mark terminal)
    (positive : 0 < w mark.val)
    (active : β < (s.penalty mark + (w mark.val)⁻¹)⁻¹)
    (mass_eq : A mark.val = w mark.val) :
    u.creditPotential A β + β ≤ s.creditPotential A β :=
  (add_le_add
    (creditPotential_split_le_marked s u w A β mark terminal subadditive split penalties)
    (le_refl β)).trans_eq
      (creditSum_marked_add_eq s w A β mark positive active mass_eq)


end PlaneNVBCappedSearchMemory
end SpaceTimeOptimality.Optimality
