module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimDescendantPrefix

public section

namespace SpaceTimeOptimality.Optimality

private theorem SpatialInterval.full_not_subset_dyadicDescendant_cons
    (I : SpatialInterval) (side : Bool) (rest : List Bool) :
    ¬ Set.Icc I.left I.right ⊆
      Set.Icc (I.dyadicDescendant (side :: rest)).left
        (I.dyadicDescendant (side :: rest)).right := by
  intro h
  let P := (I.midpointChild side).dyadicDescendant rest
  have hP := (I.midpointChild side).dyadicDescendant_inside rest
  have hleft : P.left ≤ I.left := by
    exact (h ⟨le_refl _, le_of_lt I.left_lt_right⟩).1
  have hright : I.right ≤ P.right := by
    exact (h ⟨le_of_lt I.left_lt_right, le_refl _⟩).2
  cases side with
  | false =>
      have hmid : P.right ≤ (I.left + I.right) / 2 := by
        simpa [P, SpatialInterval.midpointChild] using hP.2
      linarith [I.left_lt_right]
  | true =>
      have hmid : (I.left + I.right) / 2 ≤ P.left := by
        simpa [P, SpatialInterval.midpointChild] using hP.1
      linarith [I.left_lt_right]

private theorem SpatialInterval.dyadicDescendant_firstBit_eq
    (I : SpatialInterval) (side₁ side₂ : Bool) (rest₁ rest₂ : List Bool)
    (h : Set.Icc (I.dyadicDescendant (side₂ :: rest₂)).left
          (I.dyadicDescendant (side₂ :: rest₂)).right ⊆
        Set.Icc (I.dyadicDescendant (side₁ :: rest₁)).left
          (I.dyadicDescendant (side₁ :: rest₁)).right) :
    side₁ = side₂ := by
  let P := (I.midpointChild side₁).dyadicDescendant rest₁
  let Q := (I.midpointChild side₂).dyadicDescendant rest₂
  have hP := (I.midpointChild side₁).dyadicDescendant_inside rest₁
  have hQ := (I.midpointChild side₂).dyadicDescendant_inside rest₂
  have hleft : P.left ≤ Q.left := by
    exact (h ⟨le_refl _, le_of_lt Q.left_lt_right⟩).1
  have hright : Q.right ≤ P.right := by
    exact (h ⟨le_of_lt Q.left_lt_right, le_refl _⟩).2
  cases side₁ <;> cases side₂
  · rfl
  · have hpMid : P.right ≤ (I.left + I.right) / 2 := by
      simpa [P, SpatialInterval.midpointChild] using hP.2
    have hqMid : (I.left + I.right) / 2 ≤ Q.left := by
      simpa [Q, SpatialInterval.midpointChild] using hQ.1
    exfalso
    linarith [Q.left_lt_right]
  · have hpMid : (I.left + I.right) / 2 ≤ P.left := by
      simpa [P, SpatialInterval.midpointChild] using hP.1
    have hqMid : Q.right ≤ (I.left + I.right) / 2 := by
      simpa [Q, SpatialInterval.midpointChild] using hQ.2
    exfalso
    linarith [Q.left_lt_right]
  · rfl

/-- Closed dyadic-cell containment forces the coarse path to prefix the fine path. -/
theorem SpatialInterval.dyadicDescendant_prefix_of_Icc_subset
    (I : SpatialInterval) (pre path : List Bool)
    (h : Set.Icc (I.dyadicDescendant path).left
          (I.dyadicDescendant path).right ⊆
        Set.Icc (I.dyadicDescendant pre).left
          (I.dyadicDescendant pre).right) :
    ∃ suffix : List Bool, path = pre ++ suffix := by
  induction pre generalizing I path with
  | nil => exact ⟨path, by simp⟩
  | cons side rest ih =>
      cases path with
      | nil =>
          have hbad := I.full_not_subset_dyadicDescendant_cons side rest
          exact False.elim (hbad (by simpa [SpatialInterval.dyadicDescendant] using h))
      | cons side' rest' =>
          have hside := I.dyadicDescendant_firstBit_eq side side' rest rest' h
          subst side'
          have hchild :
              Set.Icc ((I.midpointChild side).dyadicDescendant rest').left
                  ((I.midpointChild side).dyadicDescendant rest').right ⊆
                Set.Icc ((I.midpointChild side).dyadicDescendant rest).left
                  ((I.midpointChild side).dyadicDescendant rest).right := by
            simpa [SpatialInterval.dyadicDescendant] using h
          obtain ⟨suffix, heq⟩ := ih (I.midpointChild side) rest' hchild
          exact ⟨suffix, by simp [heq]⟩

theorem SpatialInterval.dyadicDescendant_Icc_subset_iff_prefix
    (I : SpatialInterval) (pre path : List Bool) :
    Set.Icc (I.dyadicDescendant path).left
        (I.dyadicDescendant path).right ⊆
      Set.Icc (I.dyadicDescendant pre).left
        (I.dyadicDescendant pre).right ↔
      ∃ suffix : List Bool, path = pre ++ suffix := by
  constructor
  · exact I.dyadicDescendant_prefix_of_Icc_subset pre path
  · rintro ⟨suffix, rfl⟩
    exact I.dyadicDescendant_append_Icc_subset pre suffix

end SpaceTimeOptimality.Optimality
