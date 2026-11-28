module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorBudgetInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBNeighborOverlayInternal

/-! Least conforming completion of a finite set of requested physical
NVB splits, starting at an arbitrary conforming spatial mesh. -/

public section

namespace SpaceTimeOptimality.Optimality

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}
local notation "Mesh" => PlaneNVBMeshV2 Ω r a
local notation "Ref" => Relation.ReflTransGen (PlaneNVBMeshV2.FixedPatchStep (a:=a))

private theorem full_internal_depth (g : ℕ) (p : List Bool) (h : p.length<g) :
    PlaneNVBTree.isInternalAt (PlaneNVBUniformTree.fullTree g) p := by
  induction g generalizing p with
  | zero => omega
  | succ g ih =>
    rw [PlaneNVBUniformTree.fullTree_succ_eq_node]
    cases p with
    | nil => trivial
    | cons b q =>
      have len : q.length<g := by simpa only [List.length_cons,Nat.succ_lt_succ_iff] using h
      cases b <;> exact ih q len

private theorem eq_of_reachable_count (M N : Mesh) (h : Ref M N)
    (cnt : N.val.leafNodes.length≤M.val.leafNodes.length) : N=M := by
  cases h with
  | refl => rfl
  | @tail L _ h patch =>
    obtain ⟨z,hz,_,split⟩ := patch
    have strict := L.val.leafNodes_length_lt_splitRefinementEdgeStar z hz
    rw [← split] at strict
    have mono := M.val.leafNodes_length_le_of_internal_subset L.val ((PlaneNVBMeshV2.fixedPatchReachable_iff_history_internal _ _).mp h)
    omega

/-- A unique least reachable conforming forest splits all requested nodes.
The requests may include a current triangle and an adjacent reduced triangle,
or requests that are already fulfilled in the starting mesh. -/
theorem PlaneNVBMeshV2.existsUnique_markedClosure_internal (M : Mesh) (A : Finset (PlaneNVBNode r)) :
    ∃! S : Mesh,Ref M S ∧ (∀ z∈A,PlaneNVBTree.isInternalAt (S.val.refinement z.root) z.path) ∧
      ∀ N : Mesh,Ref M N → (∀ z∈A,PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path) → Ref S N := by
  classical
  let prop := fun N : Mesh => Ref M N ∧ ∀ z∈A,PlaneNVBTree.isInternalAt (N.val.refinement z.root) z.path
  let count := fun N : Mesh => N.val.leafNodes.length
  have ex : ∃ n,∃ N : Mesh,prop N ∧ count N=n := by
    let h := ∑ i,(M.val.refinement i).height
    let d := ∑ z∈A,z.path.length
    let g := h+d+1
    let U := fullGeneration a g
    refine ⟨count U,U,⟨M.fixedPatchReachable_fullGeneration_of_height_internal _ ?_,?_⟩,rfl⟩
    · intro i
      have hi : (M.val.refinement i).height≤h := Finset.single_le_sum (f:=fun i => (M.val.refinement i).height) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      dsimp only [g]
      omega
    · intro z hz
      have hz' : z.path.length≤d := Finset.single_le_sum (f:=fun z : PlaneNVBNode r => z.path.length) (fun _ _ => Nat.zero_le _) hz
      exact full_internal_depth _ _ (by dsimp only [g]; omega)
  obtain ⟨S,hS,cS⟩ := Nat.find_spec ex
  have least (N : Mesh) (hN : prop N) : Ref S N := by
    let G := S.commonCoarsening N
    have hG : prop G := by
      refine ⟨(fixedPatchReachable_iff_history_internal _ _).mpr (fun z hz =>
        ((commonCoarsening_characterization _ _ _).mp rfl z).mpr
          ⟨(fixedPatchReachable_iff_history_internal _ _).mp hS.1 z hz,(fixedPatchReachable_iff_history_internal _ _).mp hN.1 z hz⟩),
        fun z hz => ((commonCoarsening_characterization _ _ _).mp rfl z).mpr ⟨hS.2 z hz,hN.2 z hz⟩⟩
    have c : count S≤count G := cS ▸ Nat.find_min' ex ⟨G,hG,rfl⟩
    have refS : Ref G S := (fixedPatchReachable_iff_history_internal _ _).mpr fun z hz =>
      (((commonCoarsening_characterization _ _ _).mp rfl z).mp hz).1
    have refN : Ref G N := (fixedPatchReachable_iff_history_internal _ _).mpr fun z hz =>
      (((commonCoarsening_characterization _ _ _).mp rfl z).mp hz).2
    exact eq_of_reachable_count G S refS c ▸ refN
  refine ⟨S,⟨hS.1,hS.2,fun N h req => least N ⟨h,req⟩⟩,?_⟩
  rintro U ⟨hu,req,leastU⟩
  have su := least U ⟨hu,req⟩
  have us := leastU S hS.1 hS.2
  exact eq_of_reachable_count S U su (U.val.leafNodes_length_le_of_internal_subset S.val ((fixedPatchReachable_iff_history_internal _ _).mp us))

end SpaceTimeOptimality.Optimality
