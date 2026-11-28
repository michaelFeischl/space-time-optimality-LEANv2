module

public import SpaceTimeOptimality.Optimality.Spatial.SpatialInterval

public section

namespace SpaceTimeOptimality.Optimality.OneDimUniformFloor

/-- A uniform generation at offset `q` meets the source's squared-diameter floor. -/
@[expose] def qualifies
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (gStar : ℕ) (Cgrad : {c : ℝ // 1 ≤ c})
    (CrCFL : {c : ℝ // 0 < c}) (s : {t : ℝ // 0 < t}) (q : ℕ) : Prop :=
  (((domain.right - domain.left) / (rootCount.val : ℝ)) /
      (2 : ℝ) ^ (gStar + q)) ^ 2 ≤ CrCFL.val * s.val / Cgrad.val

end SpaceTimeOptimality.Optimality.OneDimUniformFloor
