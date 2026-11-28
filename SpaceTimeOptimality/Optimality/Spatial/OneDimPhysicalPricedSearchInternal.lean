module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedSplitInternal
public import Mathlib.Basic.NNReal.Basic
import Mathlib.Data.Finset.Max

/-! The literal one-dimensional local Binev priority and physical singleton
transition. The leaf weight is a parameter for the actual source finite-sum
weight `ê_I(T)`, whose analytic construction is separate. -/

public section

namespace SpaceTimeOptimality.Optimality

open Classical

/-- The source's modified leaf priority, with the specified zero-weight
branch. Penalties and squared local weights are nonnegative. -/
@[expose] noncomputable def oneDimBinevPriorityInternal
    (penalty weight : SpatialInterval → NNReal) (T : SpatialInterval) : NNReal :=
  if weight T = 0 then 0 else (penalty T + (weight T)⁻¹)⁻¹

/-- Exact priority-maximality for a chosen current physical leaf. Every
maximizer is legal, so no tie-break order is built into the predicate. -/
@[expose] def OneDimForestMesh.IsPricedMarkInternal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots)
    (penalty weight : SpatialInterval → NNReal)
    (β : NNReal) (T : SpatialInterval) : Prop :=
  T ∈ N.cells ∧ β < oneDimBinevPriorityInternal penalty weight T ∧
    ∀ S ∈ N.cells,
      oneDimBinevPriorityInternal penalty weight S ≤
        oneDimBinevPriorityInternal penalty weight T

/-- If some current leaf has priority above the price, a maximizing
physical marked leaf exists. The theorem does not select among ties. -/
theorem OneDimForestMesh.exists_pricedMarkInternal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots)
    (penalty weight : SpatialInterval → NNReal) (β : NNReal)
    (hactive : ∃ T ∈ N.cells,
      β < oneDimBinevPriorityInternal penalty weight T) :
    ∃ T, N.IsPricedMarkInternal penalty weight β T := by
  classical
  obtain ⟨T,hT,hprice⟩ := hactive
  have hne : N.cells.toFinset.Nonempty := ⟨T,List.mem_toFinset.mpr hT⟩
  obtain ⟨M,hM,hmax⟩ := Finset.exists_max_image N.cells.toFinset
    (oneDimBinevPriorityInternal penalty weight) hne
  refine ⟨M,List.mem_toFinset.mp hM,?_,?_⟩
  · exact lt_of_lt_of_le hprice (hmax T (List.mem_toFinset.mpr hT))
  · intro S hS
    exact hmax S (List.mem_toFinset.mpr hS)

/-- The marked leaf's penalty increases by the inverse positive local
weight; the executed singleton's children inherit its updated penalty if it
was the mark and its old penalty otherwise. Other values are unchanged. -/
@[expose] noncomputable def oneDimBinevPenaltyAfterSplitInternal
    (penalty : SpatialInterval → NNReal) (marked split : SpatialInterval)
    (markedWeight : NNReal) : SpatialInterval → NNReal := by
  classical
  let updated := penalty marked + markedWeight⁻¹
  exact fun C =>
    if C = split.midpointChild false ∨ C = split.midpointChild true then
      if split = marked then updated else penalty split
    else if C = marked then updated else penalty C

/-- A priority above any nonnegative price is carried by a positive weight,
so the reciprocal used in the penalty update is the source's finite one. -/
theorem OneDimForestMesh.pricedMark_weight_pos_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots)
    (penalty weight : SpatialInterval → NNReal) (β : NNReal)
    (T : SpatialInterval) (h : N.IsPricedMarkInternal penalty weight β T) :
    0 < weight T := by
  by_contra hn
  have hz : weight T = 0 := le_antisymm (le_of_not_gt hn) zero_le
  have hp : oneDimBinevPriorityInternal penalty weight T = 0 := by
    simp [oneDimBinevPriorityInternal,hz]
  have hβ : (0 : NNReal) ≤ β := zero_le
  exact (not_lt_of_ge hβ) (hp ▸ h.2.1)

private theorem splitList_no_mark (L : List SpatialInterval) (b : SpatialInterval)
    (hnot : b ∉ L) :
    (L.flatMap fun c => if c = b then
      [c.midpointChild false,c.midpointChild true] else [c]) = L := by
  induction L with
  | nil => rfl
  | cons c cs ih =>
      have hcb : c ≠ b := by
        intro h
        exact hnot (by simp [h])
      have hnotcs : b ∉ cs := by
        intro h
        exact hnot (List.mem_cons_of_mem _ h)
      simp [hcb,ih hnotcs]

private theorem splitList_length_succ (L : List SpatialInterval) :
    ∀ b : SpatialInterval, b ∈ L → L.Nodup →
      (L.flatMap fun c => if c = b then
        [c.midpointChild false,c.midpointChild true] else [c]).length = L.length + 1 := by
  induction L with
  | nil =>
      intro b hb _
      simp at hb
  | cons c cs ih =>
      intro b hb hnd
      have hnd' := List.nodup_cons.mp hnd
      by_cases hcb : c = b
      · subst c
        have htail := splitList_no_mark cs b hnd'.1
        simp [htail]
      · have hbcs : b ∈ cs := by
          rcases List.mem_cons.mp hb with h | h
          · exact (hcb h.symm).elim
          · exact h
        have htail := ih b hbcs hnd'.2
        simp [hcb,htail]

/-- One actual singleton midpoint patch increases the physical leaf count
by precisely one. Hence its source cost changes from `W` to `W+1`. -/
theorem OneDimForestMesh.split_singleton_cells_length_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (b : SpatialInterval)
    (hb : b ∈ N.cells) :
    (N.splitMarkedCellsInternal {b}).cells.length = N.cells.length + 1 := by
  classical
  rw [N.cells_splitMarkedCellsInternal]
  simpa only [Set.mem_singleton_iff] using
    splitList_length_succ N.cells b hb N.cells_nodup

/-- Every maximizing tie choice has an executable necessary physical
singleton patch. With one free budget slot the retained next mesh has
exactly the source cost increment and exact inherited penalty. -/
theorem OneDimForestMesh.pricedMark_executableStep_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots)
    (hgraded : N.IsTwoToOneGraded)
    (penalty weight : SpatialInterval → NNReal) (β : NNReal)
    (B : ℕ) (hbudget : N.cells.length < B)
    (marked : SpatialInterval)
    (hmark : N.IsPricedMarkInternal penalty weight β marked) :
    ∃ split : SpatialInterval, split ∈ N.cells ∧
      Relation.ReflTransGen
        (fun x y => N.AreAdjacentCells x y ∧
          x.right - x.left < y.right - y.left) marked split ∧
      let N' := N.splitMarkedCellsInternal {split}
      N'.IsTwoToOneGraded ∧
      N'.cells.length = N.cells.length + 1 ∧
      N'.cells.length ≤ B ∧
      (∀ U : OneDimForestMesh domain roots, N.Refines U →
        U.IsTwoToOneGraded → marked ∉ U.cells → N'.Refines U) := by
  obtain ⟨split, hs, hchain, hgraded', hnecessary⟩ :=
    N.exists_executable_necessary_singletonPatch_internal marked hgraded hmark.1
  have hlen := N.split_singleton_cells_length_internal split hs
  refine ⟨split, hs, hchain, hgraded',
    hlen, ?_, hnecessary⟩
  omega

/-- At the budget cap every next necessary singleton patch has cost one
more than the cap, so the source discards the node instead of executing it. -/
theorem OneDimForestMesh.pricedMark_atCap_discard_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain roots) (B : ℕ)
    (hcap : N.cells.length = B) (split : SpatialInterval)
    (hsplit : split ∈ N.cells) :
    B < (N.splitMarkedCellsInternal {split}).cells.length := by
  rw [N.split_singleton_cells_length_internal split hsplit, hcap]
  omega

/-- A complete finite local search. The step constructor admits every
maximizing tie choice and only an actual necessary graded singleton patch.
`none` records a discarded node; `some` stores the stopping mesh and penalty.
The leaf weight remains parametric until the source finite sum is built. -/
inductive OneDimForestMesh.PricedRunInternal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (weight : SpatialInterval → NNReal) (β : NNReal) (B : ℕ) :
    OneDimForestMesh domain roots →
    (SpatialInterval → NNReal) →
    Option (OneDimForestMesh domain roots × (SpatialInterval → NNReal)) → Prop where
  | discardInitial (N) (penalty) (h : B < N.cells.length) :
      PricedRunInternal weight β B N penalty none
  | retain (N) (penalty) (hgraded : N.IsTwoToOneGraded)
      (hbudget : N.cells.length ≤ B)
      (hstop : ∀ T ∈ N.cells,
        oneDimBinevPriorityInternal penalty weight T ≤ β) :
      PricedRunInternal weight β B N penalty (some (N, penalty))
  | discardCap (N) (penalty) (hcap : N.cells.length = B)
      (hactive : ∃ T ∈ N.cells,
        β < oneDimBinevPriorityInternal penalty weight T) :
      PricedRunInternal weight β B N penalty none
  | step (N) (penalty) (marked split) (out)
      (hbudget : N.cells.length < B)
      (hgraded : N.IsTwoToOneGraded)
      (hmark : N.IsPricedMarkInternal penalty weight β marked)
      (hsplit : split ∈ N.cells)
      (hchain : Relation.ReflTransGen
        (fun x y => N.AreAdjacentCells x y ∧
          x.right - x.left < y.right - y.left) marked split)
      (hnextgraded : (N.splitMarkedCellsInternal {split}).IsTwoToOneGraded)
      (hnecessary : ∀ U : OneDimForestMesh domain roots, N.Refines U →
        U.IsTwoToOneGraded → marked ∉ U.cells →
        (N.splitMarkedCellsInternal {split}).Refines U)
      (hnext : PricedRunInternal weight β B
        (N.splitMarkedCellsInternal {split})
        (oneDimBinevPenaltyAfterSplitInternal
          penalty marked split (weight marked)) out) :
      PricedRunInternal weight β B N penalty out

/-- A complete priced run exists from any graded physical forest, for every
nonnegative weight and price. The recursion decreases the number of available
budget slots; all retained and discarded outcomes are explicit above. -/
theorem OneDimForestMesh.exists_pricedRunInternal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    (N₀ : OneDimForestMesh domain roots)
    (hgraded₀ : N₀.IsTwoToOneGraded)
    (penalty₀ weight : SpatialInterval → NNReal) (β : NNReal) (B : ℕ) :
    ∃ out, OneDimForestMesh.PricedRunInternal weight β B N₀ penalty₀ out := by
  classical
  have aux : ∀ fuel : ℕ, ∀ (N : OneDimForestMesh domain roots)
      (penalty : SpatialInterval → NNReal),
      B - N.cells.length = fuel → N.IsTwoToOneGraded →
      ∃ out, OneDimForestMesh.PricedRunInternal weight β B N penalty out := by
    intro fuel
    induction fuel using Nat.strong_induction_on with
    | ind fuel ih =>
      intro N penalty hfuel hgraded
      by_cases hover : B < N.cells.length
      · exact ⟨none, .discardInitial N penalty hover⟩
      by_cases hactive : ∃ T ∈ N.cells,
          β < oneDimBinevPriorityInternal penalty weight T
      · by_cases hroom : N.cells.length < B
        · obtain ⟨marked,hmark⟩ := N.exists_pricedMarkInternal penalty weight β hactive
          obtain ⟨split,hsplit,hchain,hnextgraded,hlen,hcost,hnecessary⟩ :=
            N.pricedMark_executableStep_internal hgraded penalty weight β B
              hroom marked hmark
          have hsmall : B - (N.splitMarkedCellsInternal {split}).cells.length < fuel := by
            omega
          obtain ⟨out,hnext⟩ := ih _ hsmall
            (N.splitMarkedCellsInternal {split})
            (oneDimBinevPenaltyAfterSplitInternal
              penalty marked split (weight marked)) rfl hnextgraded
          exact ⟨out, .step N penalty marked split out hroom hgraded
            hmark hsplit hchain hnextgraded hnecessary hnext⟩
        · have hcap : N.cells.length = B := by omega
          exact ⟨none, .discardCap N penalty hcap hactive⟩
      · have hstop : ∀ T ∈ N.cells,
            oneDimBinevPriorityInternal penalty weight T ≤ β := by
          intro T hT
          exact le_of_not_gt (by intro h; exact hactive ⟨T,hT,h⟩)
        have hbudget : N.cells.length ≤ B := by omega
        exact ⟨some (N,penalty), .retain N penalty hgraded hbudget hstop⟩
  exact aux (B - N₀.cells.length) N₀ penalty₀ rfl hgraded₀

/-- Every retained run, under every maximizing tie choice and every
necessary singleton patch choice, extends the starting physical forest,
remains graded, respects the cap, and has no priority above the price. -/
theorem OneDimForestMesh.PricedRunInternal.retained_properties_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
    {weight : SpatialInterval → NNReal} {β : NNReal} {B : ℕ}
    {N M : OneDimForestMesh domain roots}
    {penalty ν : SpatialInterval → NNReal}
    (hrun : OneDimForestMesh.PricedRunInternal weight β B N penalty (some (M, ν))) :
    N.Refines M ∧ M.IsTwoToOneGraded ∧ M.cells.length ≤ B ∧
      ∀ T ∈ M.cells, oneDimBinevPriorityInternal ν weight T ≤ β := by
  generalize hout : some (M, ν) = out at hrun
  induction hrun generalizing M ν with
  | discardInitial N penalty h => cases hout
  | retain N penalty hgraded hbudget hstop =>
      cases hout
      exact ⟨N.refines_refl, hgraded, hbudget, hstop⟩
  | discardCap N penalty hcap hactive => cases hout
  | step N penalty marked split out hbudget hgraded hmark hsplit hchain
      hnextgraded hnecessary hnext ih =>
      obtain ⟨href,hg,hl,hs⟩ := ih hout
      exact ⟨OneDimForestMesh.refines_trans
          (N.refines_splitMarkedCellsInternal {split}) href,
        hg, hl, hs⟩

end SpaceTimeOptimality.Optimality
