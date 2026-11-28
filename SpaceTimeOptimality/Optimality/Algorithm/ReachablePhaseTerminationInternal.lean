module

public import SpaceTimeOptimality.Optimality.Algorithm.PlaneNVBPhysicalPhaseAccessibilityInternal

/-! Finite termination of a well-founded phase with progress on all reachable states. -/

public section

namespace SpaceTimeOptimality.Optimality

/-- A well-founded phase which can advance from every unfinished reachable
state reaches a finished state in finitely many steps. -/
theorem exists_reachable_finished_of_accessible_internal {S : Type*}
    (step : S → S → Prop) (finished : S → Prop) (start : S)
    (acc : Acc (fun later earlier => step earlier later) start)
    (progress : ∀ z,Relation.ReflTransGen step start z → finished z ∨ ∃ next,step z next) :
    ∃ z,Relation.ReflTransGen step start z ∧ finished z := by
  have visit (z : S) (a : Acc (fun later earlier => step earlier later) z) :
      Relation.ReflTransGen step start z → ∃ w,Relation.ReflTransGen step start w ∧ finished w := by
    induction a with
    | intro z _ ih =>
      intro reach
      rcases progress z reach with done | ⟨next,move⟩
      · exact ⟨z,reach,done⟩
      · exact ih next move (reach.tail move)
  exact visit start acc .refl

end SpaceTimeOptimality.Optimality
