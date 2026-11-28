module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimGradedCompletionAdjacentGapInternal

/-! Left-oriented physical interface geometry for the exact 1D completion. -/

public section

namespace SpaceTimeOptimality.Optimality

private theorem interval_eq_of_endpoints (A B : SpatialInterval)
    (hl : A.left = B.left) (hr : A.right = B.right) : A = B := by
  cases A with
  | mk al ar ha =>
      cases B with
      | mk bl br hb =>
          dsimp at hl hr
          subst bl
          subst br
          rfl

private theorem interval_sameLevelLeft_right (T : SpatialInterval) :
    T.sameLevelLeft.sameLevelRight = T := by
  apply interval_eq_of_endpoints
  · rfl
  · simp [SpatialInterval.sameLevelLeft, SpatialInterval.sameLevelRight]

private theorem interval_sameLevelRight_left (T : SpatialInterval) :
    T.sameLevelRight.sameLevelLeft = T := by
  apply interval_eq_of_endpoints
  · simp [SpatialInterval.sameLevelLeft, SpatialInterval.sameLevelRight]
  · rfl

/-- The boundary right child of the fine-side equal-length parent has the
touching coarse-side half-cell and its sibling as its two neighbors. -/
theorem SpatialInterval.lastChild_neighbors_at_interface
    (J I : SpatialInterval) (hadj : J.right = I.left)
    (hlen : J.right - J.left = I.right - I.left) :
    (J.midpointChild true).sameLevelRight = I.midpointChild false ∧
      (J.midpointChild true).sameLevelLeft = J.midpointChild false := by
  constructor
  · apply interval_eq_of_endpoints
    · simp [SpatialInterval.sameLevelRight, SpatialInterval.midpointChild]
      linarith
    · simp [SpatialInterval.sameLevelRight, SpatialInterval.midpointChild]
      linarith
  · apply interval_eq_of_endpoints
    · simp [SpatialInterval.sameLevelLeft, SpatialInterval.midpointChild]
      linarith
    · simp [SpatialInterval.sameLevelLeft, SpatialInterval.midpointChild]

/-- Selection propagates across the interface from the fine-side boundary
right child to the equal-length coarse-side parent. -/
theorem OneDimForestMesh.lastChild_selected_forces_right
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (J I : SpatialInterval)
    (hJ : SpatialInterval.IsUniformForestCell domain rootCount J)
    (hI : SpatialInterval.IsUniformForestCell domain rootCount I)
    (hadj : J.right = I.left)
    (hlen : J.right - J.left = I.right - I.left)
    (hC : J.midpointChild true ∈ M.gradedCompletionCells) :
    I ∈ M.gradedCompletionCells := by
  classical
  obtain ⟨rJ,pJ,hJeq⟩ := hJ
  obtain ⟨rI,pI,hIeq⟩ := hI
  have hIuniform : SpatialInterval.IsUniformForestCell domain rootCount I :=
    ⟨rI,pI,hIeq⟩
  have hIright : I = J.sameLevelRight :=
    J.eq_sameLevelRight_of_adjacent_eq_length I hadj hlen.symm
  have hlast := J.lastChild_neighbors_at_interface I hadj hlen
  have hJparent (side : Bool) (hchild : J.midpointChild side ∈ M.internalCells) :
      J ∈ M.internalCells := by
    rw [hJeq] at hchild ⊢
    exact M.internalCell_parent_of_midpointChild rJ pJ side hchild
  have hIparent (hchild : I.midpointChild false ∈ M.internalCells) :
      I ∈ M.internalCells := by
    rw [hIeq] at hchild ⊢
    exact M.internalCell_parent_of_midpointChild rI pI false hchild
  have hJneighbor (hJbase : J ∈ M.internalCells) :
      I ∈ M.gradedCompletionCells :=
    M.sameLevelNeighbor_mem_gradedCompletionCells J I hJbase
      (Or.inr hIright) hIuniform
  simp only [OneDimForestMesh.gradedCompletionCells, Finset.mem_union] at hC
  rcases hC with (hbase | hleft) | hright
  · exact hJneighbor (hJparent true hbase)
  · obtain ⟨B,hBcell,hBC⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hleft).1
    have hBeq : B = (J.midpointChild true).sameLevelRight := by
      calc
        B = B.sameLevelLeft.sameLevelRight := (interval_sameLevelLeft_right B).symm
        _ = (J.midpointChild true).sameLevelRight := congrArg _ hBC
    rw [hBeq,hlast.1] at hBcell
    exact M.internalCells_subset_gradedCompletionCells (hIparent hBcell)
  · obtain ⟨B,hBcell,hBC⟩ := Finset.mem_image.mp (Finset.mem_filter.mp hright).1
    have hBeq : B = (J.midpointChild true).sameLevelLeft := by
      calc
        B = B.sameLevelRight.sameLevelLeft := (interval_sameLevelRight_left B).symm
        _ = (J.midpointChild true).sameLevelLeft := congrArg _ hBC
    rw [hBeq,hlast.2] at hBcell
    exact hJneighbor (hJparent false hBcell)

/-- The level of a fine physical leaf immediately to the left of a
shallower leaf has an internal parent ending at the common endpoint. -/
theorem OneDimForestMesh.adjacent_fine_leaf_parent_left
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain rootCount)
    (I B : SpatialInterval) (hI : I ∈ N.cells) (hB : B ∈ N.cells)
    (r s : Fin rootCount.val) (p q : List Bool)
    (hIaddr : I = domain.oneDimForestCell rootCount r p)
    (hBaddr : B = domain.oneDimForestCell rootCount s q)
    (hdepth : p.length < q.length) (hadj : B.right = I.left) :
    let P := domain.oneDimForestCell rootCount s (q.take p.length)
    P ∈ N.internalCells ∧ P.right = I.left := by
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
  · exfalso
    linarith only [hright,hPleft,hadj,B.left_lt_right,I.left_lt_right]
  · linarith only [hleft,hPright,hadj]

/-- With a two-generation gap on the left, the boundary right half-cell
of the fine-side level-j parent is itself internal. -/
theorem OneDimForestMesh.adjacent_fine_leaf_lastChild_internal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (N : OneDimForestMesh domain rootCount)
    (I B : SpatialInterval) (hI : I ∈ N.cells) (hB : B ∈ N.cells)
    (r s : Fin rootCount.val) (p q : List Bool)
    (hIaddr : I = domain.oneDimForestCell rootCount r p)
    (hBaddr : B = domain.oneDimForestCell rootCount s q)
    (hdepth : p.length + 1 < q.length) (hadj : B.right = I.left) :
    let J := domain.oneDimForestCell rootCount s (q.take p.length)
    J ∈ N.internalCells ∧ J.right = I.left ∧
      J.midpointChild true ∈ N.internalCells := by
  let j := p.length
  let pre := q.take j
  let J := domain.oneDimForestCell rootCount s pre
  have hparent := N.adjacent_fine_leaf_parent_left I B hI hB r s p q
    hIaddr hBaddr (by omega) hadj
  have hJ : J ∈ N.internalCells := hparent.1
  have hJI : J.right = I.left := hparent.2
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
          have hCright : B.right ≤ C.right :=
            (hsub ⟨le_of_lt B.left_lt_right, le_refl _⟩).2
          have hside : side = true := by
            cases side with
            | true => rfl
            | false =>
                have hmid : (J.midpointChild false).right < J.right := by
                  simp [SpatialInterval.midpointChild]
                  linarith [J.left_lt_right]
                have hc := congrArg SpatialInterval.right hCeq
                exfalso
                linarith only [hmid,hc,hCright,hJI,hadj]
          subst side
          simpa only [J, pre] using
            (show J ∈ N.internalCells ∧ J.right = I.left ∧
              J.midpointChild true ∈ N.internalCells from
              ⟨hJ,hJI,hCeq ▸ hC⟩)

/-- The mirror of the right-oriented source contradiction: an actual fine
leaf immediately left of a coarse completion leaf is at most one level
deeper. -/
theorem OneDimForestMesh.gradedCompletion_left_adjacent_depth_le
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M N : OneDimForestMesh domain rootCount)
    (hCells : N.internalCells = M.gradedCompletionCells)
    (I B : SpatialInterval) (hI : I ∈ N.cells) (hB : B ∈ N.cells)
    (r s : Fin rootCount.val) (p q : List Bool)
    (hIaddr : I = domain.oneDimForestCell rootCount r p)
    (hBaddr : B = domain.oneDimForestCell rootCount s q)
    (hadj : B.right = I.left) :
    q.length ≤ p.length + 1 := by
  by_contra hbad
  have hgap : p.length + 1 < q.length := by omega
  let J := domain.oneDimForestCell rootCount s (q.take p.length)
  have hboundary := N.adjacent_fine_leaf_lastChild_internal I B hI hB
    r s p q hIaddr hBaddr hgap hadj
  have htake : (q.take p.length).length = p.length := by
    simp [List.length_take, Nat.min_eq_left (by omega : p.length ≤ q.length)]
  have hIgen : I ∈ (oneDimUniformGenerationMesh domain rootCount p.length).cells := by
    rw [hIaddr]
    exact domain.oneDimForestCell_mem_uniformGeneration rootCount r p
  have hJgen : J ∈ (oneDimUniformGenerationMesh domain rootCount p.length).cells := by
    simpa only [J, htake] using
      (domain.oneDimForestCell_mem_uniformGeneration rootCount s (q.take p.length))
  have hlen : J.right - J.left = I.right - I.left := by
    rw [oneDimUniformGenerationMesh_cell_length domain rootCount p.length J hJgen,
      oneDimUniformGenerationMesh_cell_length domain rootCount p.length I hIgen]
  have hJuniform : SpatialInterval.IsUniformForestCell domain rootCount J :=
    ⟨s,q.take p.length,rfl⟩
  have hIuniform : SpatialInterval.IsUniformForestCell domain rootCount I :=
    ⟨r,p,hIaddr⟩
  have hCselected : J.midpointChild true ∈ M.gradedCompletionCells := by
    rw [← hCells]
    exact hboundary.2.2
  have hIselected := M.lastChild_selected_forces_right J I
    hJuniform hIuniform hboundary.2.1 hlen hCselected
  exact (M.gradedCompletion_leaf_not_selected N hCells I hI) hIselected

end SpaceTimeOptimality.Optimality
