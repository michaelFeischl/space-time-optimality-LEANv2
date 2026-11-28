module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedBlockingPatchInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellInteriorFaceIffGlobal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimMarkedCellDiameterInternal
import SpaceTimeOptimality.Optimality.Spatial.OneDimFERefinedCellPolynomialInternal
import Mathlib.Data.Set.Finite.Basic

/-! Local geometry of a terminal singleton midpoint split in a graded
one-dimensional physical forest. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- Every choice of strictly longer adjacent blockers terminates: there is
no infinite physical leaf chain in the finite current forest. -/
theorem OneDimForestMesh.no_infinite_longerNeighbor_chain_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) :
    ¬ ∃ seq : ℕ → SpatialInterval,
      (∀ n, seq n ∈ N.cells) ∧
      (∀ n, N.AreAdjacentCells (seq n) (seq (n+1)) ∧
        (seq n).right - (seq n).left <
          (seq (n+1)).right - (seq (n+1)).left) := by
  classical
  rintro ⟨seq,hmem,hstep⟩
  have hmono : StrictMono (fun n : ℕ => (seq n).right - (seq n).left) :=
    strictMono_nat_of_lt_succ (fun n => (hstep n).2)
  have hinj : Function.Injective seq := by
    intro i j hij
    exact hmono.injective (congrArg (fun c : SpatialInterval => c.right - c.left) hij)
  have hfinite : (Set.range seq).Finite :=
    N.cells.toFinset.finite_toSet.subset (by
      rintro c ⟨n,rfl⟩
      exact List.mem_toFinset.mpr (hmem n))
  exact (Set.infinite_range_of_injective hinj) hfinite

/-- A child of a terminal marked leaf has a two-to-one compatible length
with every old neighbor. -/
theorem OneDimForestMesh.terminal_child_oldNeighbor_length_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (a b : SpatialInterval)
    (hgraded : N.IsTwoToOneGraded)
    (hterm : ∀ c : SpatialInterval, N.AreAdjacentCells a c →
      ¬ (a.right - a.left < c.right - c.left))
    (hab : N.AreAdjacentCells a b) (side : Bool) :
    (a.midpointChild side).right - (a.midpointChild side).left ≤
        2 * (b.right - b.left) ∧
      b.right - b.left ≤
        2 * ((a.midpointChild side).right - (a.midpointChild side).left) := by
  have hlen := a.midpointChild_length side
  have hold := hgraded a b hab
  have hterminal := le_of_not_gt (hterm b hab)
  constructor <;> rw [hlen] <;> linarith

/-- If an old cell meets a midpoint child at an endpoint, then it meets the
parent at an endpoint. The old physical partition rules out a cell at the
new interior midpoint. -/
theorem OneDimForestMesh.adjacent_old_of_adjacent_midpointChild_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (a b : SpatialInterval)
    (ha : a ∈ N.cells) (hb : b ∈ N.cells) (hne : a ≠ b)
    (side : Bool)
    (hchild : (a.midpointChild side).right = b.left ∨
      b.right = (a.midpointChild side).left) :
    N.AreAdjacentCells a b := by
  have hinside := a.midpointChild_inside side
  refine ⟨ha,hb,?_⟩
  rcases hchild with hright | hleft
  · have hxa : (a.midpointChild side).right ∈ Set.Icc a.left a.right :=
      ⟨le_trans hinside.1 (le_of_lt (a.midpointChild side).left_lt_right),hinside.2⟩
    have hxb : (a.midpointChild side).right ∈ Set.Icc b.left b.right := by
      rw [hright]
      exact ⟨le_rfl,le_of_lt b.left_lt_right⟩
    rcases N.cells_intersection_endpoint a b ha hb hne _ hxa hxb with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  · have hxa : (a.midpointChild side).left ∈ Set.Icc a.left a.right :=
      ⟨hinside.1,le_trans (le_of_lt (a.midpointChild side).left_lt_right) hinside.2⟩
    have hxb : (a.midpointChild side).left ∈ Set.Icc b.left b.right := by
      rw [← hleft]
      exact ⟨le_of_lt b.left_lt_right,le_rfl⟩
    rcases N.cells_intersection_endpoint a b ha hb hne _ hxa hxb with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1

private theorem split_singleton_cell_classification
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (a x : SpatialInterval)
    (hx : x ∈ (N.splitMarkedCellsInternal {a}).cells) :
    (∃ side : Bool, x = a.midpointChild side) ∨
      (x ∈ N.cells ∧ x ≠ a) := by
  classical
  rw [N.cells_splitMarkedCellsInternal] at hx
  obtain ⟨c,hc,hxc⟩ := List.mem_flatMap.mp hx
  by_cases hca : c = a
  · subst c
    simp at hxc
    rcases hxc with hleft | hright
    · exact Or.inl ⟨false,hleft⟩
    · exact Or.inl ⟨true,hright⟩
  · have he : x = c := by simpa [hca] using hxc
    exact Or.inr ⟨he ▸ hc,by intro h; exact hca (he.symm.trans h)⟩

/-- A leaf with no strictly longer physical neighbor can be bisected alone
while preserving the source's two-to-one grading. -/
theorem OneDimForestMesh.terminal_singletonSplit_isTwoToOneGraded_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (a : SpatialInterval)
    (hgraded : N.IsTwoToOneGraded) (ha : a ∈ N.cells)
    (hterm : ∀ b : SpatialInterval, N.AreAdjacentCells a b →
      ¬ (a.right - a.left < b.right - b.left)) :
    (N.splitMarkedCellsInternal {a}).IsTwoToOneGraded := by
  intro x y hxy
  have hx := split_singleton_cell_classification N a x hxy.1
  have hy := split_singleton_cell_classification N a y hxy.2.1
  rcases hx with ⟨sx,hxs⟩ | ⟨hxold,hxne⟩
  · subst x
    rcases hy with ⟨sy,hys⟩ | ⟨hyold,hyne⟩
    · subst y
      have hxl := a.midpointChild_length sx
      have hyl := a.midpointChild_length sy
      constructor <;> rw [hxl,hyl] <;> linarith [a.left_lt_right]
    · have hane : a ≠ y := Ne.symm hyne
      have hadj := N.adjacent_old_of_adjacent_midpointChild_internal
        a y ha hyold hane sx hxy.2.2
      exact N.terminal_child_oldNeighbor_length_internal a y hgraded hterm hadj sx
  · rcases hy with ⟨sy,hys⟩ | ⟨hyold,_⟩
    · subst y
      have hane : a ≠ x := Ne.symm hxne
      have hadj := N.adjacent_old_of_adjacent_midpointChild_internal
        a x ha hxold hane sy (hxy.2.2.elim Or.inr Or.inl)
      have hbound := N.terminal_child_oldNeighbor_length_internal
        a x hgraded hterm hadj sy
      exact ⟨hbound.2,hbound.1⟩
    · exact hgraded x y ⟨hxold,hyold,hxy.2.2⟩

/-- A physical mark that is no longer a leaf of the fine forest has no effect
when the same singleton request is applied to that fine forest. -/
theorem OneDimForestMesh.split_absent_leaf_eq_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (U : OneDimForestMesh domain roots) (a : SpatialInterval)
    (ha : a ∉ U.cells) : U.splitMarkedCellsInternal {a} = U := by
  classical
  apply OneDimForestMesh.refines_antisymm
  · intro c hc
    have hca : c ≠ a := fun h => ha (h ▸ hc)
    have hcnew : c ∈ (U.splitMarkedCellsInternal {a}).cells := by
      rw [U.cells_splitMarkedCellsInternal]
      exact List.mem_flatMap.mpr ⟨c,hc,by simp [hca]⟩
    exact ⟨c,hcnew,Set.Subset.rfl⟩
  · exact U.refines_splitMarkedCellsInternal {a}

/-- If a marked coarse physical leaf has become internal in a refinement,
its required first midpoint split is present in that refinement. -/
theorem OneDimForestMesh.split_marked_refines_of_absent_leaf_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N U : OneDimForestMesh domain roots) (a : SpatialInterval)
    (hNU : N.Refines U) (ha : a ∉ U.cells) :
    (N.splitMarkedCellsInternal {a}).Refines U := by
  have h := OneDimForestMesh.splitMarkedCellsInternal_mono hNU
    (show ({a} : Set SpatialInterval) ⊆ {a} from Set.Subset.rfl)
  simpa only [U.split_absent_leaf_eq_internal a ha] using h

/-- A fine leaf ending in the left-open part of a coarse cell lies in that cell. -/
theorem graded_left_leaf_in_parent
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    {N U : OneDimForestMesh domain roots}
    (hNU : N.Refines U)
    (L : {c : SpatialInterval // c ∈ U.cells})
    (a : {c : SpatialInterval // c ∈ N.cells})
    {x : ℝ} (hL : L.val.right = x)
    (hlo : a.val.left < x) (hhi : x ≤ a.val.right) :
    L.val.oneDimClosedCell ⊆ a.val.oneDimClosedCell := by
  obtain ⟨y,hly,hyx⟩ := exists_between (max_lt (hL ▸ L.val.left_lt_right) hlo)
  exact OneDimForestMesh.subset_of_refines_overlap_internal hNU L a
    ⟨(le_max_left _ _).trans_lt hly,hL ▸ hyx⟩
    ⟨(le_max_right _ _).trans_lt hly,hyx.trans_le hhi⟩

/-- A fine leaf starting in the right-open part of a coarse cell lies in that cell. -/
theorem graded_right_leaf_in_parent
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    {N U : OneDimForestMesh domain roots}
    (hNU : N.Refines U)
    (R : {c : SpatialInterval // c ∈ U.cells})
    (a : {c : SpatialInterval // c ∈ N.cells})
    {x : ℝ} (hR : R.val.left = x)
    (hlo : a.val.left ≤ x) (hhi : x < a.val.right) :
    R.val.oneDimClosedCell ⊆ a.val.oneDimClosedCell := by
  obtain ⟨y,hxy,hyr⟩ := exists_between (lt_min (hR ▸ R.val.left_lt_right) hhi)
  exact OneDimForestMesh.subset_of_refines_overlap_internal hNU R a
    ⟨hR ▸ hxy,hyr.trans_le (min_le_left _ _)⟩
    ⟨hlo.trans_lt hxy,hyr.trans_le (min_le_right _ _)⟩

/-- A longer blocking neighbor must also become internal in every graded
refinement that makes the marked old leaf internal. -/
theorem OneDimForestMesh.longerNeighbor_internal_of_mark_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N U : OneDimForestMesh domain roots) (a b : SpatialInterval)
    (hNU : N.Refines U) (hUgraded : U.IsTwoToOneGraded)
    (hab : N.AreAdjacentCells a b)
    (hlen : a.right - a.left < b.right - b.left)
    (haU : a ∉ U.cells) : b ∉ U.cells := by
  classical
  intro hbU
  have hsplit := N.split_marked_refines_of_absent_leaf_internal U a hNU haU
  rcases hab with ⟨haN,hbN,hright | hleft⟩
  · have haInside := N.cell_inside a haN
    have hbInside := N.cell_inside b hbN
    have hxlo : domain.left < b.left := by
      linarith [a.left_lt_right,haInside.1,hright]
    have hxhi : b.left < domain.right := by
      linarith [b.left_lt_right,hbInside.2]
    let B : {c : SpatialInterval // c ∈ U.cells} := ⟨b,hbU⟩
    have hlocal : b.left ∈ U.cellInteriorFaceCoordinates B := by
      change b.left ∈ ({b.left,b.right} : Finset ℝ).filter
        (fun x => domain.left < x ∧ x < domain.right)
      simp [hxlo,hxhi]
    have hglobal := ((oneDimCellInteriorFaceCoordinates_iff_global_internal
      domain roots U B b.left).mp hlocal).1
    obtain ⟨⟨l,r⟩,⟨hl,hr,hlx,hrx⟩,_⟩ :=
      (oneDimInteriorFace_owner_existsUnique domain roots U b.left).mp hglobal
    let L : {c : SpatialInterval // c ∈ U.cells} := ⟨l,hl⟩
    let A : {c : SpatialInterval // c ∈ N.cells} := ⟨a,haN⟩
    have hsub := graded_left_leaf_in_parent hNU L A hlx
      (by linarith [a.left_lt_right,hright]) (by rw [hright])
    have hends := (l.oneDimClosedCell_subset_iff_endpoints a).mp hsub
    let z := (l.left+l.right)/2
    have hzL : z ∈ Set.Ioo l.left l.right := by
      dsimp [z]
      constructor <;> linarith [l.left_lt_right]
    have hzA : z ∈ Set.Ioo a.left a.right := by
      constructor
      · exact lt_of_le_of_lt hends.1 hzL.1
      · linarith [hzL.2,hlx,hright]
    obtain ⟨_,_,hsmall⟩ :=
      OneDimForestMesh.exists_midpointChild_of_refines_marked_internal
        haN hsplit hl hzL hzA
    have hnewAdj : U.AreAdjacentCells l b := ⟨hl,hbU,Or.inl hlx⟩
    have hgraded := (hUgraded l b hnewAdj).2
    linarith
  · have haInside := N.cell_inside a haN
    have hbInside := N.cell_inside b hbN
    have hxlo : domain.left < b.right := by
      linarith [b.left_lt_right,hbInside.1]
    have hxhi : b.right < domain.right := by
      linarith [a.left_lt_right,haInside.2,hleft]
    let B : {c : SpatialInterval // c ∈ U.cells} := ⟨b,hbU⟩
    have hlocal : b.right ∈ U.cellInteriorFaceCoordinates B := by
      change b.right ∈ ({b.left,b.right} : Finset ℝ).filter
        (fun x => domain.left < x ∧ x < domain.right)
      simp [hxlo,hxhi]
    have hglobal := ((oneDimCellInteriorFaceCoordinates_iff_global_internal
      domain roots U B b.right).mp hlocal).1
    obtain ⟨⟨l,r⟩,⟨hl,hr,hlx,hrx⟩,_⟩ :=
      (oneDimInteriorFace_owner_existsUnique domain roots U b.right).mp hglobal
    let R : {c : SpatialInterval // c ∈ U.cells} := ⟨r,hr⟩
    let A : {c : SpatialInterval // c ∈ N.cells} := ⟨a,haN⟩
    have hsub := graded_right_leaf_in_parent hNU R A hrx
      (by rw [← hleft]) (by linarith [a.left_lt_right,hleft])
    have hends := (r.oneDimClosedCell_subset_iff_endpoints a).mp hsub
    let z := (r.left+r.right)/2
    have hzR : z ∈ Set.Ioo r.left r.right := by
      dsimp [z]
      constructor <;> linarith [r.left_lt_right]
    have hzA : z ∈ Set.Ioo a.left a.right := by
      constructor
      · linarith [hzR.1,hrx,hleft]
      · exact lt_of_lt_of_le hzR.2 hends.2
    obtain ⟨_,_,hsmall⟩ :=
      OneDimForestMesh.exists_midpointChild_of_refines_marked_internal
        haN hsplit hr hzR hzA
    have hnewAdj : U.AreAdjacentCells r b := ⟨hr,hbU,Or.inr hrx.symm⟩
    have hgraded := (hUgraded r b hnewAdj).2
    linarith

/-- Every finite chain of longer adjacent blockers is necessary in every
graded target that internalizes its initial mark. This quantifies over every
chain, so it preserves arbitrary choices among tied blockers. -/
theorem OneDimForestMesh.blocking_chain_internal_of_mark_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N U : OneDimForestMesh domain roots) (a b : SpatialInterval)
    (hNU : N.Refines U) (hUgraded : U.IsTwoToOneGraded)
    (hchain : Relation.ReflTransGen
      (fun x y => N.AreAdjacentCells x y ∧
        x.right - x.left < y.right - y.left) a b)
    (haU : a ∉ U.cells) : b ∉ U.cells := by
  induction hchain with
  | refl => exact haU
  | tail _ hstep ih =>
      exact N.longerNeighbor_internal_of_mark_internal U _ _ hNU hUgraded
        hstep.1 hstep.2 ih

/-- Starting at any marked physical leaf of a graded midpoint forest, a
finite chain of coarser blocking neighbors ends in an executable singleton
patch. The same terminal patch is required in every graded refinement that
makes the original marked leaf internal. -/
theorem OneDimForestMesh.exists_executable_necessary_singletonPatch_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (a : SpatialInterval)
    (hgraded : N.IsTwoToOneGraded) (ha : a ∈ N.cells) :
    ∃ b : SpatialInterval, b ∈ N.cells ∧
      Relation.ReflTransGen
        (fun x y => N.AreAdjacentCells x y ∧
          x.right - x.left < y.right - y.left) a b ∧
      (N.splitMarkedCellsInternal {b}).IsTwoToOneGraded ∧
      ∀ U : OneDimForestMesh domain roots, N.Refines U →
        U.IsTwoToOneGraded → a ∉ U.cells →
        (N.splitMarkedCellsInternal {b}).Refines U := by
  obtain ⟨b,hb,hchain,hterm⟩ := N.exists_terminal_longerNeighbor_chain_internal a ha
  refine ⟨b,hb,hchain,N.terminal_singletonSplit_isTwoToOneGraded_internal
    b hgraded hb hterm,?_⟩
  intro U hNU hUgraded haU
  have hbU := N.blocking_chain_internal_of_mark_internal U a b hNU hUgraded hchain haU
  exact N.split_marked_refines_of_absent_leaf_internal U b hNU hbU

end SpaceTimeOptimality.Optimality
