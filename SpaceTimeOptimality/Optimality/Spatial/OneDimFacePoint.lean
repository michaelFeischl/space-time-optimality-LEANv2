module

public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

namespace SpaceTimeOptimality.Optimality

def oneDimFacePoint (x : ℝ) : EuclideanSpace ℝ (Fin 1) :=
  PiLp.single 2 (0 : Fin 1) x

end SpaceTimeOptimality.Optimality
