module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchInheritsPenalties
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchLeafSum
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectiveSplitV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2SplitRefinementEdgeStar
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.List.Pairwise

/-! Dependent leaf credit and its exact simultaneous-split accounting. -/

@[expose] public section

open Set
open scoped BigOperators

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBCappedSearchMemory

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- Credit on the actual old leaves, with an explicitly supplied live penalty. -/
noncomputable def creditSum (s : PlaneNVBCappedSearchMemory a)
    (A : PlaneNVBNode r → NNReal) (β : NNReal)
    (ν : s.LiveLeaf → NNReal) : NNReal :=
  ∑ i : Fin s.mesh.val.leafNodes.length,
    A (s.mesh.val.leafNodes.get i) *
      (1 - β * ν ⟨s.mesh.val.leafNodes.get i,
        List.get_mem s.mesh.val.leafNodes i⟩)

/-- Truncated nonnegative credit of the actual current memory. -/
noncomputable def creditPotential (s : PlaneNVBCappedSearchMemory a)
    (A : PlaneNVBNode r → NNReal) (β : NNReal) : NNReal :=
  s.creditSum A β s.penalty

theorem creditSum_zero (s : PlaneNVBCappedSearchMemory a)
    (A : PlaneNVBNode r → NNReal) (β : NNReal) :
    s.creditSum A β (fun _ => 0) = s.leafSum A := by
  simp only [creditSum, leafSum, mul_zero, tsub_zero, mul_one]

theorem creditPotential_of_penalty_zero (s : PlaneNVBCappedSearchMemory a)
    (A : PlaneNVBNode r → NNReal) (β : NNReal)
    (zeroPenalty : ∀ n : s.LiveLeaf, s.penalty n = 0) :
    s.creditPotential A β = s.leafSum A := by
  have hz : s.penalty = fun _ => 0 := funext zeroPenalty
  rw [creditPotential, hz, creditSum_zero]

theorem creditSum_mono_penalty (s : PlaneNVBCappedSearchMemory a)
    (A : PlaneNVBNode r → NNReal) (β : NNReal)
    (ν μ : s.LiveLeaf → NNReal)
    (increase : ∀ n : s.LiveLeaf, ν n ≤ μ n) :
    s.creditSum A β μ ≤ s.creditSum A β ν := by
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_mul_of_nonneg_left
    (tsub_le_tsub_left (mul_le_mul_of_nonneg_left (increase _) zero_le) 1)
    zero_le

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

/-- All simultaneous children and survivors inherit their own parent's updated
penalty. Binary subadditivity therefore bounds their total truncated credit. -/
theorem creditPotential_split_le_marked
    (s u : PlaneNVBCappedSearchMemory a)
    (w A : PlaneNVBNode r → NNReal) (β : NNReal)
    (mark terminal : s.LiveLeaf)
    (subadditive : ∀ z, A (z.child false) + A (z.child true) ≤ A z)
    (split : u.mesh.val = s.mesh.val.splitRefinementEdgeStar terminal.val)
    (penalties : s.inherits_penalties u w mark terminal) :
    u.creditPotential A β ≤ s.creditSum A β (s.markedPenalty w mark) := by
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
  unfold creditPotential creditSum
  apply dependent_flatMap_sum_le s.mesh.val.leafNodes children u.mesh.val.leafNodes leaves
    (fun n => A n.val * (1 - β * u.penalty n))
    (fun p => A p.val * (1 - β * s.markedPenalty w mark p))
  intro p
  have block_eq :
      ((children p.val).attach.map fun n =>
        A n.val * (1 - β * u.penalty
          ⟨n.val, leaves.symm ▸ List.mem_flatMap.mpr ⟨p.val, p.property, n.property⟩⟩)).sum =
      ((children p.val).map fun n => A n * (1 - β * s.markedPenalty w mark p)).sum := by
    congr 1
    calc
      _ = (children p.val).attach.map
          (fun n => A n.val * (1 - β * s.markedPenalty w mark p)) := by
        apply List.map_congr_left
        intro n _
        rw [own p _ n.property]
      _ = _ := List.attach_map_val (f := fun n =>
          A n * (1 - β * s.markedPenalty w mark p))
  rw [block_eq]
  by_cases selected : p.val ∈ s.mesh.val.refinementEdgeStar terminal.val
  · simp only [children, ite_eq_left selected, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (subadditive p.val) zero_le
  · simp only [children, ite_eq_right selected, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero, le_refl]


end PlaneNVBCappedSearchMemory
end SpaceTimeOptimality.Optimality
