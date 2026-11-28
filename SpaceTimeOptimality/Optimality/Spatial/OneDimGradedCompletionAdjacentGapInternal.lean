module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionPhysicalGradingInternal

/-! Uniform-level geometry for the adjacent-depth contradiction in the
one-dimensional graded completion. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- An actual fine leaf to the right of a shallower leaf has an internal
ancestor at the shallower leaf's generation. That ancestor begins at their
common physical endpoint, even when it belongs to a different uniform root. -/
theorem OneDimForestMesh.adjacent_fine_leaf_parent_right
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain rootCount)
    (I B : SpatialInterval) (hI : I ∈ N.cells) (hB : B ∈ N.cells)
    (r s : Fin rootCount.val) (p q : List Bool)
    (hIaddr : I = domain.oneDimForestCell rootCount r p)
    (hBaddr : B = domain.oneDimForestCell rootCount s q)
    (hdepth : p.length < q.length) (hadj : I.right = B.left) :
    let P := domain.oneDimForestCell rootCount s (q.take p.length)
    P ∈ N.internalCells ∧ I.right = P.left := by
  let P := domain.oneDimForestCell rootCount s (q.take p.length)
  have hP : P ∈ N.internalCells := by
    apply N.internalCell_of_leaf_take s q p.length hdepth
    simpa only [hBaddr] using hB
  have htake : (q.take p.length).length = p.length := by
    simp [List.length_take, Nat.min_eq_left (Nat.le_of_lt hdepth)]
  have hIgen : I ∈ (oneDimUniformGenerationMesh domain rootCount p.length).cells := by
    rw [hIaddr]
    exact domain.oneDimForestCell_mem_uniformGeneration rootCount r p
  have hPgen : P ∈ (oneDimUniformGenerationMesh domain rootCount p.length).cells := by
    simpa only [P, htake] using
      (domain.oneDimForestCell_mem_uniformGeneration rootCount s (q.take p.length))
  have hsub : Set.Icc B.left B.right ⊆ Set.Icc P.left P.right := by
    rw [hBaddr]
    simpa only [P, SpatialInterval.oneDimForestCell, List.take_append_drop] using
      (domain.uniformRoot rootCount s).dyadicDescendant_append_Icc_subset
        (q.take p.length) (q.drop p.length)
  have hPleft : P.left ≤ B.left :=
    (hsub ⟨le_refl _, le_of_lt B.left_lt_right⟩).1
  have hPright : B.right ≤ P.right :=
    (hsub ⟨le_of_lt B.left_lt_right, le_refl _⟩).2
  have hsep := domain.uniformCells_eq_or_separated rootCount p.length I P hIgen hPgen
  refine ⟨hP,?_⟩
  rcases hsep with heq | hright | hleft
  · exact False.elim ((N.not_internalCell_of_mem_cells I hI) (heq ▸ hP))
  · linarith only [hright,hPleft,hadj]
  · exfalso
    linarith only [hleft,hPright,hadj,B.left_lt_right,I.left_lt_right]

/-- With at least two additional fine levels, the first half-cell of the
fine-side level-j parent is itself bisected. This is the precise selected
level-(j+1) cell used in the source's grading contradiction. -/
theorem OneDimForestMesh.adjacent_fine_leaf_firstChild_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain rootCount)
    (I B : SpatialInterval) (hI : I ∈ N.cells) (hB : B ∈ N.cells)
    (r s : Fin rootCount.val) (p q : List Bool)
    (hIaddr : I = domain.oneDimForestCell rootCount r p)
    (hBaddr : B = domain.oneDimForestCell rootCount s q)
    (hdepth : p.length + 1 < q.length) (hadj : I.right = B.left) :
    let J := domain.oneDimForestCell rootCount s (q.take p.length)
    J ∈ N.internalCells ∧ I.right = J.left ∧
      J.midpointChild false ∈ N.internalCells := by
  let j := p.length
  let pre := q.take j
  let J := domain.oneDimForestCell rootCount s pre
  have hparent := N.adjacent_fine_leaf_parent_right I B hI hB r s p q
    hIaddr hBaddr (by omega) hadj
  have hJ : J ∈ N.internalCells := hparent.1
  have hIJ : I.right = J.left := hparent.2
  have hdrop : q.drop j ≠ [] := by
    intro heq
    have hlen := congrArg List.length heq
    simp at hlen
    omega
  cases hs : q.drop j with
  | nil => exact False.elim (hdrop hs)
  | cons side rest =>
      have hq : q = pre ++ side :: rest := by
        simpa only [pre, hs] using (List.take_append_drop j q).symm
      have hrest : rest ≠ [] := by
        intro heq
        have hlen := congrArg List.length hq
        simp [pre, j, heq, List.length_take,
          Nat.min_eq_left (by omega : p.length ≤ q.length)] at hlen
        omega
      cases hr : rest with
      | nil => exact False.elim (hrest hr)
      | cons next tail =>
          let C := domain.oneDimForestCell rootCount s (pre ++ [side])
          have hCeq : C = J.midpointChild side := by
            simpa only [C, J] using
              domain.oneDimForestCell_append_singleton rootCount s pre side
          have hq' : q = (pre ++ [side]) ++ next :: tail := by
            simpa only [hr, List.append_assoc, List.singleton_append] using hq
          have hC : C ∈ N.internalCells := by
            apply N.internalCell_of_leaf_strict_prefix s (pre ++ [side]) tail next
            rw [← hq']
            simpa only [hBaddr] using hB
          have hsub : Set.Icc B.left B.right ⊆ Set.Icc C.left C.right := by
            rw [hBaddr, hq']
            simpa only [C, SpatialInterval.oneDimForestCell] using
              (domain.uniformRoot rootCount s).dyadicDescendant_append_Icc_subset
                (pre ++ [side]) (next :: tail)
          have hCleft : C.left ≤ B.left :=
            (hsub ⟨le_refl _, le_of_lt B.left_lt_right⟩).1
          have hside : side = false := by
            cases side with
            | false => rfl
            | true =>
                have hmid : J.left < (J.midpointChild true).left := by
                  simp [SpatialInterval.midpointChild]
                  linarith [J.left_lt_right]
                have hc := congrArg SpatialInterval.left hCeq
                exfalso
                linarith only [hmid,hc,hCleft,hIJ,hadj]
          subst side
          simpa only [J, pre] using
            (show J ∈ N.internalCells ∧ I.right = J.left ∧
              J.midpointChild false ∈ N.internalCells from
              ⟨hJ,hIJ,hCeq ▸ hC⟩)

/-- The exact neighbor enlargement forbids a two-generation gap when the
shallower actual leaf lies to the left of the finer actual leaf. -/
theorem OneDimForestMesh.gradedCompletion_right_adjacent_depth_le
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount)
    (hCells : N.internalCells = M.gradedCompletionCells)
    (I B : SpatialInterval) (hI : I ∈ N.cells) (hB : B ∈ N.cells)
    (r s : Fin rootCount.val) (p q : List Bool)
    (hIaddr : I = domain.oneDimForestCell rootCount r p)
    (hBaddr : B = domain.oneDimForestCell rootCount s q)
    (hadj : I.right = B.left) :
    q.length ≤ p.length + 1 := by
  by_contra hbad
  have hgap : p.length + 1 < q.length := by omega
  let J := domain.oneDimForestCell rootCount s (q.take p.length)
  have hboundary := N.adjacent_fine_leaf_firstChild_internal I B hI hB
    r s p q hIaddr hBaddr hgap hadj
  have htake : (q.take p.length).length = p.length := by
    simp [List.length_take, Nat.min_eq_left (by omega : p.length ≤ q.length)]
  have hIgen : I ∈ (oneDimUniformGenerationMesh domain rootCount p.length).cells := by
    rw [hIaddr]
    exact domain.oneDimForestCell_mem_uniformGeneration rootCount r p
  have hJgen : J ∈ (oneDimUniformGenerationMesh domain rootCount p.length).cells := by
    simpa only [J, htake] using
      (domain.oneDimForestCell_mem_uniformGeneration rootCount s (q.take p.length))
  have hlen : I.right - I.left = J.right - J.left := by
    rw [oneDimUniformGenerationMesh_cell_length domain rootCount p.length I hIgen,
      oneDimUniformGenerationMesh_cell_length domain rootCount p.length J hJgen]
  have hJuniform : SpatialInterval.IsUniformForestCell domain rootCount J :=
    ⟨s,q.take p.length,rfl⟩
  have hIuniform : SpatialInterval.IsUniformForestCell domain rootCount I :=
    ⟨r,p,hIaddr⟩
  have hCselected : J.midpointChild false ∈ M.gradedCompletionCells := by
    rw [← hCells]
    exact hboundary.2.2
  have hIselected := M.firstChild_selected_forces_left I J
    hIuniform hJuniform hboundary.2.1 hlen hCselected
  exact (M.gradedCompletion_leaf_not_selected N hCells I hI) hIselected

end SpaceTimeOptimality.Optimality
