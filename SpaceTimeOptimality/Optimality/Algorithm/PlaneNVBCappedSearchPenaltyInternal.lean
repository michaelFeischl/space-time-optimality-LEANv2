module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchInheritsPenalties
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2SplitRefinementEdgeStar
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectiveSplitV2Internal
import Mathlib.Basic.NNReal.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Pairwise

/-! Weighted penalty on actual planar live leaves and its one-execution bound. -/

@[expose] public section

open Set
open scoped BigOperators

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- Weighted penalty on the actual current leaves with an explicit live penalty. -/
noncomputable def penaltySum (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) (ν : s.LiveLeaf → NNReal) : NNReal :=
  ∑ i : Fin s.mesh.val.leafNodes.length,
    w (s.mesh.val.leafNodes.get i) *
      ν ⟨s.mesh.val.leafNodes.get i, List.get_mem s.mesh.val.leafNodes i⟩

/-- The source weighted penalty P(M,ν) of the current memory. -/
noncomputable def weightedPenalty (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) : NNReal :=
  s.penaltySum w s.penalty

/-- Zero penalties have zero weighted sum. -/
theorem penaltySum_zero (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) : s.penaltySum w (fun _ => 0) = 0 := by
  simp only [penaltySum, mul_zero, Finset.sum_const_zero]

/-- The weighted penalty vanishes in an initialized zero-penalty memory. -/
theorem weightedPenalty_of_penalty_zero (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal)
    (zeroPenalty : ∀ n : s.LiveLeaf, s.penalty n = 0) :
    s.weightedPenalty w = 0 := by
  have hz : s.penalty = fun _ => 0 := funext zeroPenalty
  rw [weightedPenalty, hz, penaltySum_zero]

/-- Updating one positive mark adds exactly one to weighted penalty,
including when the subsequent patch leaves that mark alive. -/
theorem penaltySum_marked_eq (s : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) (mark : s.LiveLeaf)
    (positive : 0 < w mark.val) :
    s.penaltySum w (s.markedPenalty w mark) = s.weightedPenalty w + 1 := by
  classical
  let leaf (i : Fin s.mesh.val.leafNodes.length) : s.LiveLeaf :=
    ⟨s.mesh.val.leafNodes.get i, List.get_mem _ _⟩
  obtain ⟨j, hj⟩ := List.mem_iff_get.mp mark.property
  have index_eq (i : Fin s.mesh.val.leafNodes.length) :
      (leaf i).val = mark.val ↔ i = j := by
    change s.mesh.val.leafNodes.get i = mark.val ↔ i = j
    rw [← hj]
    exact s.mesh.val.leafNodes_nodup.get_inj_iff
  have one_sum : (∑ i : Fin s.mesh.val.leafNodes.length,
      if (leaf i).val = mark.val then (1 : NNReal) else 0) = 1 := by
    simp only [index_eq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have term (i : Fin s.mesh.val.leafNodes.length) :
      w (leaf i).val * s.markedPenalty w mark (leaf i) =
        w (leaf i).val * s.penalty (leaf i) +
          (if (leaf i).val = mark.val then 1 else 0) := by
    by_cases h : (leaf i).val = mark.val
    · have he : leaf i = mark := Subtype.ext h
      rw [he]
      simp only [markedPenalty, ite_true, mul_add, mul_inv_cancel₀ positive.ne']
    · simp only [markedPenalty, h, ite_false, add_zero]
  change (∑ i, w (leaf i).val * s.markedPenalty w mark (leaf i)) =
    (∑ i, w (leaf i).val * s.penalty (leaf i)) + 1
  calc
    _ = ∑ i, (w (leaf i).val * s.penalty (leaf i) +
        if (leaf i).val = mark.val then 1 else 0) :=
      Finset.sum_congr rfl fun i _ => term i
    _ = _ := by rw [Finset.sum_add_distrib, one_sum]

private theorem sum_get_eq_attach {α : Type*} (l : List α)
    (f : {x // x ∈ l} → NNReal) :
    (∑ i : Fin l.length, f ⟨l.get i, List.get_mem l i⟩) =
      (l.attach.map f).sum := by
  rw [← List.sum_ofFn]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_ofFn, List.length_map, List.length_attach]
  · intro i hi hj
    simp only [List.getElem_ofFn, List.getElem_map, List.getElem_attach,
      List.get_eq_getElem]

private theorem sum_attach_flatMap {α γ : Type*} (l : List α) (b : α → List γ)
    (f : {x // x ∈ l.flatMap b} → NNReal) :
    ((l.flatMap b).attach.map f).sum =
      (l.attach.map fun p =>
        ((b p.val).attach.map fun n =>
          f ⟨n.val, List.mem_flatMap.mpr ⟨p.val, p.property, n.property⟩⟩).sum).sum := by
  induction l with
  | nil =>
      change (([] : List γ).attach.map f).sum = 0
      rfl
  | cons p rest ih =>
      change ((b p ++ rest.flatMap b).attach.map f).sum = _
      simp only [List.attach_append, List.map_append,
        List.map_map, List.sum_append, List.attach_cons, List.map_cons, List.sum_cons]
      exact congrArg (fun x =>
        ((b p).attach.map fun n =>
          f ⟨n.val, List.mem_append_left _ n.property⟩).sum + x)
        (ih (fun n => f ⟨n.val, List.mem_append_right _ n.property⟩))

private theorem flatMap_parent_unique {α γ : Type*} (l : List α) (b : α → List γ)
    (nd : (l.flatMap b).Nodup) {p q : α} {n : γ}
    (hp : p ∈ l) (hq : q ∈ l) (hnp : n ∈ b p) (hnq : n ∈ b q) : p = q := by
  classical
  by_contra hne
  have hd := (List.nodup_flatMap.mp nd).2.forall hp hq hne
  exact hd hnp hnq

private theorem dependent_flatMap_sum_le {α γ : Type*} (l : List α) (b : α → List γ)
    (out : List γ) (h : out = l.flatMap b)
    (f : {x // x ∈ out} → NNReal) (g : {x // x ∈ l} → NNReal)
    (bound : ∀ p : {x // x ∈ l},
      ((b p.val).attach.map fun n =>
        f ⟨n.val, h.symm ▸ List.mem_flatMap.mpr ⟨p.val, p.property, n.property⟩⟩).sum ≤ g p) :
    (∑ i : Fin out.length, f ⟨out.get i, List.get_mem out i⟩) ≤
      ∑ i : Fin l.length, g ⟨l.get i, List.get_mem l i⟩ := by
  subst out
  rw [sum_get_eq_attach, sum_get_eq_attach, sum_attach_flatMap]
  exact List.sum_le_sum fun p _ => bound p

/-- The whole simultaneous patch cannot increase the already updated
weighted sum: every child inherits its own parent's nonnegative penalty. -/
theorem weightedPenalty_split_le_marked
    (s u : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) (mark terminal : s.LiveLeaf)
    (subadditive : ∀ z, w (z.child false) + w (z.child true) ≤ w z)
    (split : u.mesh.val = s.mesh.val.splitRefinementEdgeStar terminal.val)
    (penalties : s.inherits_penalties u w mark terminal) :
    u.weightedPenalty w ≤ s.penaltySum w (s.markedPenalty w mark) := by
  classical
  let children (p : PlaneNVBNode r) : List (PlaneNVBNode r) :=
    if p ∈ s.mesh.val.refinementEdgeStar terminal.val
    then [p.child false, p.child true] else [p]
  have leaves : u.mesh.val.leafNodes = s.mesh.val.leafNodes.flatMap children := by
    rw [split, PlaneNVBRawForestMeshV2.splitRefinementEdgeStar,
      PlaneNVBRawForestMeshV2.splitSelected_leafNodes]
  have nodup : (s.mesh.val.leafNodes.flatMap children).Nodup :=
    leaves ▸ u.mesh.val.leafNodes_nodup
  have own (p : s.LiveLeaf) (n : u.LiveLeaf) (hn : n.val ∈ children p.val) :
      u.penalty n = s.markedPenalty w mark p := by
    rcases penalties n with ⟨q, hq, hnq, hν⟩ | ⟨q, hq, side, hnq, hν⟩
    · have member : n.val ∈ children q.val := by
        simp only [children, ite_eq_right hq, List.mem_singleton]
        exact hnq
      have eq : q = p := Subtype.ext
        (flatMap_parent_unique _ children nodup q.property p.property member hn)
      simpa only [eq] using hν
    · have member : n.val ∈ children q.val := by
        dsimp only [children]
        rw [ite_eq_left hq, hnq]
        cases side <;> simp only [List.mem_cons, true_or, or_true]
      have eq : q = p := Subtype.ext
        (flatMap_parent_unique _ children nodup q.property p.property member hn)
      simpa only [eq] using hν
  unfold weightedPenalty penaltySum
  apply dependent_flatMap_sum_le s.mesh.val.leafNodes children u.mesh.val.leafNodes leaves
    (fun n => w n.val * u.penalty n)
    (fun p => w p.val * s.markedPenalty w mark p)
  intro p
  have block_eq :
      ((children p.val).attach.map fun n =>
        w n.val * u.penalty
          ⟨n.val, leaves.symm ▸ List.mem_flatMap.mpr ⟨p.val, p.property, n.property⟩⟩).sum =
      ((children p.val).map fun n => w n * s.markedPenalty w mark p).sum := by
    congr 1
    calc
      _ = (children p.val).attach.map
          (fun n => w n.val * s.markedPenalty w mark p) := by
        apply List.map_congr_left
        intro n _
        rw [own p _ n.property]
      _ = _ := List.attach_map_val (f := fun n => w n * s.markedPenalty w mark p)
  rw [block_eq]
  by_cases selected : p.val ∈ s.mesh.val.refinementEdgeStar terminal.val
  · simp only [children, ite_eq_left selected, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (subadditive p.val) zero_le
  · simp only [children, ite_eq_right selected, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, le_refl]

/-- An actual positive-mark execution increases weighted penalty by at most one.
The split and inheritance hypotheses are the corresponding execute-event fields. -/
theorem weightedPenalty_execute_le
    (s u : PlaneNVBCappedSearchMemory a)
    (w : PlaneNVBNode r → NNReal) (mark terminal : s.LiveLeaf)
    (subadditive : ∀ z, w (z.child false) + w (z.child true) ≤ w z)
    (split : u.mesh.val = s.mesh.val.splitRefinementEdgeStar terminal.val)
    (penalties : s.inherits_penalties u w mark terminal)
    (positive : 0 < w mark.val) :
    u.weightedPenalty w ≤ s.weightedPenalty w + 1 :=
  (weightedPenalty_split_le_marked s u w mark terminal subadditive split penalties).trans_eq
    (penaltySum_marked_eq s w mark positive)

end PlaneNVBCappedSearchMemory
end SpaceTimeOptimality.Optimality
