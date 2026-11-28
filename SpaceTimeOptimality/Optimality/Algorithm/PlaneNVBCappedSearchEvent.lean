module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchPrice
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchPriority
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchInheritsPenalties
public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBCappedSearchAction
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CellsAnchor
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2UnmatchedDescent
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2SplitRefinementEdgeStar

/-! Literal core of one capped planar spatial search: Event. -/

@[expose] public section

open Set

namespace SpaceTimeOptimality.Optimality

/-- One literal local event. Mark selection is nondeterministic among all
maximizers; a selected mark is fixed until its patch executes, including
across a cap and resumed budget. No future success is a constructor field. -/
inductive PlaneNVBCappedSearchEvent {Ω : Set NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 Ω r}
    (floor : PlaneNVBMeshV2 Ω r a) (w : PlaneNVBNode r → NNReal)
    (target : {t : NNReal // 0 < t}) :
    PlaneNVBCappedSearchState a → PlaneNVBCappedSearchAction r →
      PlaneNVBCappedSearchState a → Prop where
  | initialize (B : {b : ℕ // 0 < b})
      (fits : floor.val.cells.toFinset.card ≤ B.val) :
      PlaneNVBCappedSearchEvent floor w target ⟨B, .ready⟩ .initialize
        ⟨B, .running ⟨floor, fun _ => 0, floor.val.cells.toFinset.card⟩⟩
  | skip (B : {b : ℕ // 0 < b})
      (tooLarge : B.val < floor.val.cells.toFinset.card) :
      PlaneNVBCappedSearchEvent floor w target ⟨B, .ready⟩ .skip ⟨B, .skipped⟩
  | select (B : {b : ℕ // 0 < b}) (s : PlaneNVBCappedSearchMemory a)
      (mark : s.LiveLeaf)
      (positive : 0 < w mark.val)
      (active : (PlaneNVBCappedSearchState.mk B (.running s)).price target <
        s.priority w mark)
      (maximal : ∀ n : s.LiveLeaf, s.priority w n ≤ s.priority w mark) :
      PlaneNVBCappedSearchEvent floor w target ⟨B, .running s⟩ (.select mark.val)
        ⟨B, .marked s mark⟩
  | cap (B : {b : ℕ // 0 < b}) (s : PlaneNVBCappedSearchMemory a)
      (mark : s.LiveLeaf) (tooLarge : B.val < s.cost + 1) :
      PlaneNVBCappedSearchEvent floor w target ⟨B, .marked s mark⟩ (.cap mark.val)
        ⟨B, .capped s mark⟩
  | execute (B : {b : ℕ // 0 < b}) (s u : PlaneNVBCappedSearchMemory a)
      (mark terminal : s.LiveLeaf)
      (fits : s.cost + 1 ≤ B.val)
      (descent : Relation.ReflTransGen
        (PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val) mark.val terminal.val)
      (matched : ¬ ∃ next : PlaneNVBNode r,
        PlaneNVBRawForestMeshV2.UnmatchedDescent s.mesh.val terminal.val next)
      (split : u.mesh.val = s.mesh.val.splitRefinementEdgeStar terminal.val)
      (penalties : s.inherits_penalties u w mark terminal)
      (cost : u.cost = s.cost + 1) :
      PlaneNVBCappedSearchEvent floor w target ⟨B, .marked s mark⟩
        (.execute mark.val terminal.val) ⟨B, .running u⟩
  | retain (B : {b : ℕ // 0 < b}) (s : PlaneNVBCappedSearchMemory a)
      (stopped : ∀ n : s.LiveLeaf, s.priority w n ≤
        (PlaneNVBCappedSearchState.mk B (.running s)).price target) :
      PlaneNVBCappedSearchEvent floor w target ⟨B, .running s⟩ .retain
        ⟨B, .retained s⟩
  | resumeSkipped (B B' : {b : ℕ // 0 < b}) (doubled : B'.val = 2 * B.val) :
      PlaneNVBCappedSearchEvent floor w target ⟨B, .skipped⟩ .resume ⟨B', .ready⟩
  | resumeCapped (B B' : {b : ℕ // 0 < b}) (s : PlaneNVBCappedSearchMemory a)
      (mark : s.LiveLeaf) (doubled : B'.val = 2 * B.val)
      (fits : s.cost ≤ B'.val) :
      PlaneNVBCappedSearchEvent floor w target ⟨B, .capped s mark⟩ .resume
        ⟨B', .marked s mark⟩
  | resumeRetained (B B' : {b : ℕ // 0 < b}) (s : PlaneNVBCappedSearchMemory a)
      (doubled : B'.val = 2 * B.val) (fits : s.cost ≤ B'.val) :
      PlaneNVBCappedSearchEvent floor w target ⟨B, .retained s⟩ .resume
        ⟨B', .running s⟩

end SpaceTimeOptimality.Optimality
