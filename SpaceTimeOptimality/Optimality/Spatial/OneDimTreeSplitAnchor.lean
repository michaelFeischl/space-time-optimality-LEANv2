module

public import Mathlib.Data.Tree.Basic

public section

namespace SpaceTimeOptimality.Optimality

/-- One midpoint split replaces one leaf by its two unsplit children. -/
inductive OneDimTreeSplit : BinaryTree Unit → BinaryTree Unit → Prop
  | leaf : OneDimTreeSplit .nil (.node () .nil .nil)
  | left {before after right : BinaryTree Unit}
      (step : OneDimTreeSplit before after) :
      OneDimTreeSplit (.node () before right) (.node () after right)
  | right {left before after : BinaryTree Unit}
      (step : OneDimTreeSplit before after) :
      OneDimTreeSplit (.node () left before) (.node () left after)

end SpaceTimeOptimality.Optimality
