module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformFloorInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2ExhaustiveInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBUniformGenerationV2LeafNodesInternal

/-! Conserved triangle size under arbitrary planar NVB refinements.
This controls the cost of the uniform floor against any admissible competitor. -/

public section

open Set Metric

namespace SpaceTimeOptimality.Optimality

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r}

private theorem leaf_energy_sum (z : PlaneNVBNode r) (tree : BinaryTree Unit) :
    ((z.leafNodes tree).map fun v => (a.nodeTriangle v).legEnergyInternal).sum=
      (a.nodeTriangle z).legEnergyInternal := by
  induction tree generalizing z with
  | nil => simp [PlaneNVBNode.leafNodes]
  | node v l r ihl ihr =>
    cases v
    rw [PlaneNVBNode.leafNodes,List.map_append,List.sum_append,ihl,ihr,
      a.nodeTriangle_child,a.nodeTriangle_child,TwoDimNVBTriangle.legEnergy_selectedChild_internal,
      TwoDimNVBTriangle.legEnergy_selectedChild_internal]
    ring

theorem PlaneNVBMeshV2.leaf_energy_conservation_internal (M : PlaneNVBMeshV2 Ω r a) :
    (M.val.leafNodes.map fun v => (a.nodeTriangle v).legEnergyInternal).sum=a.totalLegEnergyInternal := by
  let f := fun v => (a.nodeTriangle v).legEnergyInternal
  have eq (I : List (Fin r)) :
      ((I.flatMap fun i => (M.val.rootTree i).leafNodes).map f).sum=(I.map fun i => (a.val i).legEnergyInternal).sum := by
    induction I with
    | nil => rfl
    | cons i I ih =>
      simp only [List.flatMap_cons,List.map_append,List.sum_append,List.map_cons,List.sum_cons,ih]
      exact congrArg (· + _) (leaf_energy_sum (a:=a) ⟨i,[]⟩ (M.val.refinement i))
  exact (eq _).trans (Fin.sum_univ_def _).symm

/-- A competitor whose largest squared diameter is at most d has enough
physical triangles to pay for its roots' total size. -/
theorem PlaneNVBMeshV2.root_energy_le_card_internal (M : PlaneNVBMeshV2 Ω r a) (d : ℝ)
    (h : ∀ c∈M.val.cells,diam c^2≤d) : a.totalLegEnergyInternal≤2*d*M.val.cells.toFinset.card := by
  let f := fun v => (a.nodeTriangle v).legEnergyInternal
  have leaf (z) (hz : z∈M.val.leafNodes) : f z≤2*d := by
    have hc : (a.nodeTriangle z).triangle.closedInterior∈M.val.cells := List.mem_map.mpr ⟨z,hz,rfl⟩
    exact (a.nodeTriangle z).legEnergy_diam_bounds_internal.1.trans (mul_le_mul_of_nonneg_left (h _ hc) (by norm_num))
  have sum (L : List (PlaneNVBNode r)) (hh : ∀ z∈L,f z≤2*d) : (L.map f).sum≤2*d*(L.length:ℝ) := by
    induction L with
    | nil => simp
    | cons z l ih =>
      have a := hh z (List.mem_cons_self ..)
      have b := ih (fun y hy => hh y (List.mem_cons_of_mem _ hy))
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith only [a,b]
  rw [← M.leaf_energy_conservation_internal,M.physical_cells_card_eq_leafNodes_length]
  exact sum _ leaf

theorem PlaneNVBMeshV2.fullGeneration_card_internal (a : PlaneNVBInitialV2 Ω r) (g : ℕ) :
    (fullGeneration a g).val.cells.toFinset.card=r*2^g := by
  have leaves (g : ℕ) : (PlaneNVBUniformTree.fullTree g).numLeaves=2^g := by
    induction g with
    | zero => rfl
    | succ n ih =>
      rw [PlaneNVBUniformTree.fullTree_succ_eq_node,BinaryTree.numLeaves,ih,pow_succ]
      omega
  rw [physical_cells_card_eq_leafNodes_length,PlaneNVBRawForestMeshV2.leafNodes_length_eq_sum_numLeaves,← Fin.sum_univ_def]
  change (∑ _ : Fin r,(PlaneNVBUniformTree.fullTree g).numLeaves)=_
  simp [leaves]

end SpaceTimeOptimality.Optimality
