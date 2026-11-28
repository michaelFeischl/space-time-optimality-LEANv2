module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2FixedPatchStep
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBTargetPatchInvariantV2Internal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBOverlayRawHistoryV2Internal
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Basic.NNReal.Defs

/-! Literal comparator mass on the actual finite planar root/path forest. -/

@[expose] public section

open Set
open scoped Classical

namespace SpaceTimeOptimality.Optimality
namespace PlaneNVBRawForestMeshV2

private def comparisonSubtree : BinaryTree Unit → List Bool → Option (BinaryTree Unit)
  | tree, [] => some tree
  | .nil, _ :: _ => none
  | .node () left _, false :: rest => comparisonSubtree left rest
  | .node () _ right, true :: rest => comparisonSubtree right rest

private theorem comparisonSubtree_append (tree : BinaryTree Unit) (p q : List Bool) :
    comparisonSubtree tree (p ++ q) =
      (comparisonSubtree tree p).bind (fun t => comparisonSubtree t q) := by
  induction p generalizing tree with
  | nil => simp only [List.nil_append, comparisonSubtree, Option.bind_some]
  | cons b p ih =>
      cases tree with
      | nil => rfl
      | node u left right =>
          cases u
          cases b <;> simp only [List.cons_append, comparisonSubtree, ih]

private theorem internal_iff_comparisonSubtree (tree : BinaryTree Unit) (p : List Bool) :
    PlaneNVBTree.isInternalAt tree p ↔
      ∃ left right, comparisonSubtree tree p = some (.node () left right) := by
  induction p generalizing tree with
  | nil =>
      cases tree with
      | nil => simp [PlaneNVBTree.isInternalAt, comparisonSubtree]
      | node u left right =>
          cases u
          simp [PlaneNVBTree.isInternalAt, comparisonSubtree]
  | cons b p ih =>
      cases tree with
      | nil => simp [PlaneNVBTree.isInternalAt, comparisonSubtree]
      | node u left right =>
          cases u
          cases b <;> simpa only [PlaneNVBTree.isInternalAt, comparisonSubtree] using ih _

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

/-- Sum the actual comparator leaves below an internal address. At comparator
leaves and all further descendant addresses, keep the original weight. -/
def pricedComparisonMassInternal (S : PlaneNVBRawForestMeshV2 a)
    (w : PlaneNVBNode r → NNReal) (z : PlaneNVBNode r) : NNReal :=
  let rec subtree : BinaryTree Unit → List Bool → Option (BinaryTree Unit)
    | tree, [] => some tree
    | .nil, _ :: _ => none
    | .node () left _, false :: rest => subtree left rest
    | .node () _ right, true :: rest => subtree right rest
  match subtree (S.refinement z.root) z.path with
  | none => w z
  | some tree => ((z.leafNodes tree).map w).sum

private theorem mass_eq_lookup (S : PlaneNVBRawForestMeshV2 a)
    (w : PlaneNVBNode r → NNReal) (z : PlaneNVBNode r) :
    S.pricedComparisonMassInternal w z =
      match comparisonSubtree (S.refinement z.root) z.path with
      | none => w z
      | some tree => ((z.leafNodes tree).map w).sum := by
  have h (tree : BinaryTree Unit) (path : List Bool) :
      pricedComparisonMassInternal.subtree tree path = comparisonSubtree tree path := by
    induction path generalizing tree with
    | nil => simp [pricedComparisonMassInternal.subtree, comparisonSubtree]
    | cons side path ih =>
        cases tree with
        | nil => simp [pricedComparisonMassInternal.subtree, comparisonSubtree]
        | node u left right =>
            cases u
            cases side <;>
              simpa only [pricedComparisonMassInternal.subtree, comparisonSubtree] using ih _
  unfold pricedComparisonMassInternal
  rw [h]

/-- Outside the comparator's split histories, including below its leaves,
the mass is exactly the original weight. -/
theorem pricedComparisonMass_outside_internal (S : PlaneNVBRawForestMeshV2 a)
    (w : PlaneNVBNode r → NNReal) (z : PlaneNVBNode r)
    (hz : ¬ PlaneNVBTree.isInternalAt (S.refinement z.root) z.path) :
    S.pricedComparisonMassInternal w z = w z := by
  cases h : comparisonSubtree (S.refinement z.root) z.path with
  | none => simp only [mass_eq_lookup, h]
  | some tree =>
      cases tree with
      | nil => simp [mass_eq_lookup, h, PlaneNVBNode.leafNodes]
      | node u left right =>
          cases u
          exact (hz ((internal_iff_comparisonSubtree _ _).mpr ⟨left, right, h⟩)).elim

private theorem leaf_sum_le (w : PlaneNVBNode r → NNReal)
    (hsub : ∀ z, w (z.child false) + w (z.child true) ≤ w z)
    (z : PlaneNVBNode r) (tree : BinaryTree Unit) :
    ((z.leafNodes tree).map w).sum ≤ w z := by
  induction tree generalizing z with
  | nil => simp [PlaneNVBNode.leafNodes]
  | node u left right ihl ihr =>
      cases u
      simp only [PlaneNVBNode.leafNodes, List.map_append, List.sum_append]
      exact (add_le_add (ihl _) (ihr _)).trans (hsub z)

/-- Binary subadditivity of the original weights bounds the entire finite
descendant mass, with no finite-support or positivity premise. -/
theorem pricedComparisonMass_le_internal (S : PlaneNVBRawForestMeshV2 a)
    (w : PlaneNVBNode r → NNReal)
    (hsub : ∀ z, w (z.child false) + w (z.child true) ≤ w z)
    (z : PlaneNVBNode r) :
    S.pricedComparisonMassInternal w z ≤ w z := by
  cases h : comparisonSubtree (S.refinement z.root) z.path with
  | none => simp only [mass_eq_lookup, h, le_refl]
  | some tree =>
      simpa only [mass_eq_lookup, h] using leaf_sum_le w hsub z tree

/-- At an internal comparator node the two child masses partition its mass
exactly. -/
theorem pricedComparisonMass_children_eq_internal (S : PlaneNVBRawForestMeshV2 a)
    (w : PlaneNVBNode r → NNReal) (z : PlaneNVBNode r)
    (hz : PlaneNVBTree.isInternalAt (S.refinement z.root) z.path) :
    S.pricedComparisonMassInternal w (z.child false) +
      S.pricedComparisonMassInternal w (z.child true) =
        S.pricedComparisonMassInternal w z := by
  obtain ⟨left, right, h⟩ := (internal_iff_comparisonSubtree _ _).mp hz
  simp only [mass_eq_lookup, PlaneNVBNode.child,
    comparisonSubtree_append, h, Option.bind_some, comparisonSubtree,
    PlaneNVBNode.leafNodes, List.map_append, List.sum_append]

private theorem noninternal_child (tree : BinaryTree Unit) (p : List Bool)
    (hp : ¬ PlaneNVBTree.isInternalAt tree p) (b : Bool) :
    ¬ PlaneNVBTree.isInternalAt tree (p ++ [b]) := by
  intro hc
  obtain ⟨left, right, hh⟩ := (internal_iff_comparisonSubtree _ _).mp hc
  cases h : comparisonSubtree tree p with
  | none => simp [comparisonSubtree_append, h] at hh
  | some t =>
      cases t with
      | nil =>
          cases b <;> simp [comparisonSubtree_append, h, comparisonSubtree] at hh
      | node u l r =>
          cases u
          exact hp ((internal_iff_comparisonSubtree _ _).mpr ⟨l, r, h⟩)

/-- The comparison mass is binary subadditive at every forest node, including
nodes strictly below a comparator leaf. -/
theorem pricedComparisonMass_children_le_internal (S : PlaneNVBRawForestMeshV2 a)
    (w : PlaneNVBNode r → NNReal)
    (hsub : ∀ z, w (z.child false) + w (z.child true) ≤ w z)
    (z : PlaneNVBNode r) :
    S.pricedComparisonMassInternal w (z.child false) +
      S.pricedComparisonMassInternal w (z.child true) ≤
        S.pricedComparisonMassInternal w z := by
  by_cases hz : PlaneNVBTree.isInternalAt (S.refinement z.root) z.path
  · exact (S.pricedComparisonMass_children_eq_internal w z hz).le
  · have hc (b : Bool) :
        ¬ PlaneNVBTree.isInternalAt (S.refinement (z.child b).root) (z.child b).path :=
      noninternal_child _ _ hz b
    rw [S.pricedComparisonMass_outside_internal w z hz,
      S.pricedComparisonMass_outside_internal w _ (hc false),
      S.pricedComparisonMass_outside_internal w _ (hc true)]
    exact hsub z

private theorem comparison_mass_tree_partition (S : PlaneNVBRawForestMeshV2 a)
    (w : PlaneNVBNode r → NNReal) {coarse fine : BinaryTree Unit}
    (h : OneDimTreeRefines coarse fine) (base : PlaneNVBNode r)
    (hbase : comparisonSubtree (S.refinement base.root) base.path = some fine) :
    ((base.leafNodes coarse).map (S.pricedComparisonMassInternal w)).sum =
      ((base.leafNodes fine).map w).sum := by
  induction h generalizing base with
  | leaf fine =>
      simp only [PlaneNVBNode.leafNodes, List.map_singleton, List.sum_singleton,
        mass_eq_lookup, hbase]
  | @node cl cr fl fr hl hr ihl ihr =>
      simp only [PlaneNVBNode.leafNodes, List.map_append, List.sum_append]
      rw [ihl (base.child false), ihr (base.child true)]
      · simp only [PlaneNVBNode.child, comparisonSubtree_append, hbase,
          Option.bind_some, comparisonSubtree]
      · simp only [PlaneNVBNode.child, comparisonSubtree_append, hbase,
          Option.bind_some, comparisonSubtree]

private theorem indexed_sum_eq_list (L : List (PlaneNVBNode r))
    (f : PlaneNVBNode r → NNReal) :
    (∑ i : Fin L.length, f (L.get i)) = (L.map f).sum := by
  rw [← List.sum_ofFn]
  exact congrArg List.sum (List.ofFn_getElem_eq_map L f)

private theorem forest_sum (M : PlaneNVBRawForestMeshV2 a)
    (f : PlaneNVBNode r → NNReal) :
    (M.leafNodes.map f).sum =
      ∑ i : Fin r, (((⟨i, []⟩ : PlaneNVBNode r).leafNodes (M.refinement i)).map f).sum := by
  rw [Fin.sum_univ_def]
  change (((List.finRange r).flatMap _).map f).sum = _
  induction List.finRange r with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, ih]
      rfl

/-- Exact mass partition for any pair of finite forests with nested internal
histories. The premise is structural and is discharged by the history theorem
below, rather than added to the finite-price root. -/
theorem pricedComparisonMass_sum_eq_of_internal_subset_internal
    (F S : PlaneNVBRawForestMeshV2 a) (w : PlaneNVBNode r → NNReal)
    (h : ∀ z : PlaneNVBNode r,
      PlaneNVBTree.isInternalAt (F.refinement z.root) z.path →
        PlaneNVBTree.isInternalAt (S.refinement z.root) z.path) :
    (∑ i : Fin F.leafNodes.length,
      S.pricedComparisonMassInternal w (F.leafNodes.get i)) =
        ∑ i : Fin S.leafNodes.length, w (S.leafNodes.get i) := by
  rw [indexed_sum_eq_list, indexed_sum_eq_list, forest_sum, forest_sum]
  apply Finset.sum_congr rfl
  intro i _
  have href : OneDimTreeRefines (F.refinement i) (S.refinement i) := by
    apply (OneDimTreeRefines.iff_internalPaths_subset _ _).mpr
    intro p hp
    exact (PlaneNVBTree.isInternalAt_iff_mem_internalPaths _ _).mp
      (h ⟨i, p⟩ ((PlaneNVBTree.isInternalAt_iff_mem_internalPaths _ _).mpr hp))
  exact comparison_mass_tree_partition S w href ⟨i, []⟩ (by simp [comparisonSubtree])

/-- The comparator's mass on the floor sums to its exact endpoint leaf sum
for every supplied unpriced fixed-patch history, including the empty history. -/
theorem pricedComparisonMass_floor_sum_internal
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (length : ℕ) (comparator : Fin (length + 1) → PlaneNVBMeshV2 Ω r a)
    (start : comparator 0 = floor)
    (steps : ∀ i : Fin length,
      PlaneNVBMeshV2.FixedPatchStep (comparator i.castSucc) (comparator i.succ)) :
    (∑ i : Fin floor.val.leafNodes.length,
      (comparator (Fin.last length)).val.pricedComparisonMassInternal w
        (floor.val.leafNodes.get i)) =
      ∑ i : Fin (comparator (Fin.last length)).val.leafNodes.length,
        w ((comparator (Fin.last length)).val.leafNodes.get i) := by
  apply pricedComparisonMass_sum_eq_of_internal_subset_internal
  have inclusion (i : Fin (length + 1)) :
      ∀ z : PlaneNVBNode r,
        PlaneNVBTree.isInternalAt ((comparator 0).val.refinement z.root) z.path →
          PlaneNVBTree.isInternalAt ((comparator i).val.refinement z.root) z.path := by
    refine Fin.induction ?_ ?_ i
    · exact fun _ hz => hz
    · intro j ih z hz
      obtain ⟨terminal, _, _, hnext⟩ := steps j
      rw [hnext]
      exact (comparator j.castSucc).val.isInternalAt_splitSelected_of_isInternalAt
        _ z (ih z hz)
  intro z hz
  apply inclusion (Fin.last length) z
  simpa only [start] using hz


private theorem leaf_address (base : PlaneNVBNode r) (tree : BinaryTree Unit)
    (leaf : PlaneNVBNode r) (h : leaf ∈ base.leafNodes tree) :
    leaf.root = base.root ∧ ∃ suffix, leaf.path = base.path ++ suffix := by
  induction tree generalizing base with
  | nil =>
      have he : leaf = base := by simpa only [PlaneNVBNode.leafNodes, List.mem_singleton] using h
      subst leaf
      exact ⟨rfl, [], (List.append_nil _).symm⟩
  | node u left right ihl ihr =>
      cases u
      rcases List.mem_append.mp h with hl | hr
      · obtain ⟨he, p, hp⟩ := ihl (base.child false) hl
        exact ⟨he, false :: p, by simpa [PlaneNVBNode.child, List.append_assoc] using hp⟩
      · obtain ⟨he, p, hp⟩ := ihr (base.child true) hr
        exact ⟨he, true :: p, by simpa [PlaneNVBNode.child, List.append_assoc] using hp⟩

private theorem filter_subtree (base : PlaneNVBNode r) (tree : BinaryTree Unit)
    (path : List Bool) (subtree : BinaryTree Unit)
    (h : comparisonSubtree tree path = some subtree) :
    (base.leafNodes tree).filter
        (fun leaf => decide (base.path ++ path <+: leaf.path)) =
      (⟨base.root, base.path ++ path⟩ : PlaneNVBNode r).leafNodes subtree := by
  induction path generalizing base tree with
  | nil =>
      have he : tree = subtree := by simpa [comparisonSubtree] using h
      subst subtree
      simp only [List.append_nil]
      apply List.filter_eq_self.mpr
      intro leaf hleaf
      obtain ⟨_, suffix, hp⟩ := leaf_address base tree leaf hleaf
      simpa only [decide_eq_true_eq, hp] using List.prefix_append base.path suffix
  | cons side path ih =>
      cases tree with
      | nil => simp [comparisonSubtree] at h
      | node u left right =>
          cases u
          cases side
          · have hl :
                ((base.child false).leafNodes left).filter
                    (fun leaf => decide (base.path ++ (false :: path) <+: leaf.path)) =
                  (⟨base.root, base.path ++ (false :: path)⟩ : PlaneNVBNode r).leafNodes subtree := by
              simpa only [PlaneNVBNode.child, List.append_assoc, List.singleton_append] using
                ih (base.child false) left h
            have hr :
                ((base.child true).leafNodes right).filter
                    (fun leaf => decide (base.path ++ (false :: path) <+: leaf.path)) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro leaf hleaf
              obtain ⟨_, suffix, hp⟩ := leaf_address (base.child true) right leaf hleaf
              simp [hp, PlaneNVBNode.child, List.append_assoc]
            simp only [PlaneNVBNode.leafNodes, List.filter_append, hl, hr, List.append_nil]
          · have hr :
                ((base.child true).leafNodes right).filter
                    (fun leaf => decide (base.path ++ (true :: path) <+: leaf.path)) =
                  (⟨base.root, base.path ++ (true :: path)⟩ : PlaneNVBNode r).leafNodes subtree := by
              simpa only [PlaneNVBNode.child, List.append_assoc, List.singleton_append] using
                ih (base.child true) right h
            have hl :
                ((base.child false).leafNodes left).filter
                    (fun leaf => decide (base.path ++ (true :: path) <+: leaf.path)) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro leaf hleaf
              obtain ⟨_, suffix, hp⟩ := leaf_address (base.child false) left leaf hleaf
              simp [hp, PlaneNVBNode.child, List.append_assoc]
            simp only [PlaneNVBNode.leafNodes, List.filter_append, hl, hr, List.nil_append]

private theorem forest_filtered_sum (S : PlaneNVBRawForestMeshV2 a)
    (p : PlaneNVBNode r → Bool) (w : PlaneNVBNode r → NNReal) :
    ((S.leafNodes.filter p).map w).sum =
      ∑ i : Fin r,
        ((((⟨i, []⟩ : PlaneNVBNode r).leafNodes (S.refinement i)).filter p).map w).sum := by
  rw [Fin.sum_univ_def]
  change ((((List.finRange r).flatMap _).filter p).map w).sum = _
  induction List.finRange r with
  | nil => rfl
  | cons i rest ih =>
      simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append,
        List.map_cons, List.sum_cons, ih]
      rfl

private theorem descendant_sum_eq_lookup (S : PlaneNVBRawForestMeshV2 a)
    (w : PlaneNVBNode r → NNReal) (z : PlaneNVBNode r) (tree : BinaryTree Unit)
    (h : comparisonSubtree (S.refinement z.root) z.path = some tree) :
    ((S.leafNodes.filter
      (fun leaf => decide (leaf.root = z.root ∧ z.path <+: leaf.path))).map w).sum =
        ((z.leafNodes tree).map w).sum := by
  rw [forest_filtered_sum]
  rw [Finset.sum_eq_single z.root]
  · apply congrArg (fun L : List (PlaneNVBNode r) => (L.map w).sum)
    have hf :
        ((⟨z.root, []⟩ : PlaneNVBNode r).leafNodes (S.refinement z.root)).filter
            (fun leaf => decide (leaf.root = z.root ∧ z.path <+: leaf.path)) =
          ((⟨z.root, []⟩ : PlaneNVBNode r).leafNodes (S.refinement z.root)).filter
            (fun leaf => decide (z.path <+: leaf.path)) := by
      apply List.filter_congr
      intro leaf hleaf
      have hr := (leaf_address ⟨z.root, []⟩ (S.refinement z.root) leaf hleaf).1
      simp only [hr, true_and]
    rw [hf]
    simpa only [List.nil_append] using filter_subtree ⟨z.root, []⟩
      (S.refinement z.root) z.path tree h
  · intro i _ hi
    have hf :
        ((⟨i, []⟩ : PlaneNVBNode r).leafNodes (S.refinement i)).filter
          (fun leaf => decide (leaf.root = z.root ∧ z.path <+: leaf.path)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro leaf hleaf
      have hr := (leaf_address ⟨i, []⟩ (S.refinement i) leaf hleaf).1
      simp [hr, hi]
    simp only [hf, List.map_nil, List.sum_nil]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Full internal-node meaning: sum the original weights of precisely the
actual comparator leaves with the same root and the node's path as prefix. -/
theorem pricedComparisonMass_internal (S : PlaneNVBRawForestMeshV2 a)
    (w : PlaneNVBNode r → NNReal) (z : PlaneNVBNode r)
    (hz : PlaneNVBTree.isInternalAt (S.refinement z.root) z.path) :
    S.pricedComparisonMassInternal w z =
      ((S.leafNodes.filter
        (fun leaf => decide (leaf.root = z.root ∧ z.path <+: leaf.path))).map w).sum := by
  obtain ⟨left, right, h⟩ := (internal_iff_comparisonSubtree _ _).mp hz
  rw [mass_eq_lookup, h]
  exact (descendant_sum_eq_lookup S w z _ h).symm

/-- The complete all-node characteristic formula, including arbitrary nodes
strictly below comparator leaves. -/
theorem pricedComparisonMass_characterization (S : PlaneNVBRawForestMeshV2 a)
    (w : PlaneNVBNode r → NNReal) (z : PlaneNVBNode r) :
    S.pricedComparisonMassInternal w z =
      if PlaneNVBTree.isInternalAt (S.refinement z.root) z.path then
        ((S.leafNodes.filter
          (fun leaf => decide (leaf.root = z.root ∧ z.path <+: leaf.path))).map w).sum
      else w z := by
  classical
  by_cases hz : PlaneNVBTree.isInternalAt (S.refinement z.root) z.path
  · rw [ite_eq_left hz]
    exact S.pricedComparisonMass_internal w z hz
  · rw [ite_eq_right hz]
    exact S.pricedComparisonMass_outside_internal w z hz

end PlaneNVBRawForestMeshV2
end SpaceTimeOptimality.Optimality
