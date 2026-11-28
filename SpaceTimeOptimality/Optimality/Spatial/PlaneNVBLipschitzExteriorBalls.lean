module

public import SpaceTimeOptimality.Optimality.Spatial.PolygonalLipschitzDomain

/-! A planar Lipschitz boundary chart gives exterior balls at every scale. -/

public section

open Set Metric

namespace SpaceTimeOptimality.Optimality

/-- A single direction and relative radius give a family of exterior balls at
a boundary point, for all homothety factors between zero and one. -/
theorem PolygonalLipschitzDomain.exists_exterior_balls
    {Ω : Set NVBPlane} (hΩ : PolygonalLipschitzDomain Ω)
    {z : NVBPlane} (hz : z ∈ frontier Ω) :
    ∃ d : NVBPlane, ∃ R : ℝ, 0 < R ∧
      ∀ s : ℝ, 0 < s → s ≤ 1 → ball (z + s • d) (s * R) ⊆ Ωᶜ := by
  obtain ⟨r,e,L,g,hr,hg,chart⟩ := hΩ.2.2.2.2 z hz
  have z_out := (hΩ.1.frontier_eq ▸ hz).2
  have g0 : 0 ≤ g 0 := by
    by_contra! neg
    have inside : z ∈ Ω ∩ ball z r := by
      rw [chart]
      exact ⟨mem_ball_self hr,by simpa using neg⟩
    exact z_out inside.1
  let D := r/4
  let R := D/(L.val+1)
  let v : NVBPlane := EuclideanSpace.single 1 (-D)
  let d := e.symm v
  have posD : 0<D := by dsimp [D]; positivity
  have den : 0<L.val+1 := by linarith [L.property]
  have posR : 0<R := div_pos posD den
  have prod : R*(L.val+1) = D := div_mul_cancel₀ D den.ne'
  have small : R≤D := by nlinarith [mul_nonneg L.property posR.le]
  have nd : ‖d‖=D := by
    simp [d,v,EuclideanSpace.single,Real.norm_eq_abs,abs_of_pos posD]
  refine ⟨d,R,posR,?_⟩
  intro s hs hs1 x hx hxin
  let y := e (x-z)
  have center : dist (z+s • d) z = s*D := by
    simp [dist_eq_norm,norm_smul,Real.norm_of_nonneg hs.le,nd]
  have loc : x ∈ ball z r := by
    have tri := dist_triangle x (z+s • d) z
    rw [center] at tri
    have hsD := mul_le_of_le_one_left posD.le hs1
    have hsR := mul_le_of_le_one_left posR.le hs1
    change dist x (z+s • d)<s*R at hx
    change dist x z < r
    dsimp [D] at *
    linarith only [hr,tri,hx,hsD,hsR,small]
  have in_chart : x ∈ Ω ∩ ball z r := ⟨hxin,loc⟩
  rw [chart] at in_chart
  have epi : g (y 0)<y 1 := in_chart.2
  have dis : ‖y - s • v‖ < s*R := by
    change dist x (z+s • d)<_ at hx
    rw [dist_eq_norm] at hx
    have ev : e d = v := e.apply_symm_apply v
    rw [←ev]
    change ‖e (x-z) - s • e d‖ < _
    rw [←e.map_smul,←e.map_sub,e.norm_map]
    convert hx using 2; abel
  have comp (j : Fin 2) := (PiLp.norm_apply_le (y-s • v) j).trans_lt dis
  have c0 : |y 0| < s*R := by
    simpa [v,EuclideanSpace.single,PiLp.single_apply,Real.norm_eq_abs] using comp 0
  have c1 : |y 1-s*(-D)| < s*R := by
    simpa [v,EuclideanSpace.single,PiLp.single_apply,Real.norm_eq_abs] using comp 1
  have lip := hg.dist_le_mul (y 0) 0
  rw [Real.dist_eq,Real.dist_eq,sub_zero] at lip
  have lower := (abs_le.mp (lip.trans (mul_le_mul_of_nonneg_left c0.le L.property))).1
  have upper := (abs_lt.mp c1).2
  have exactD : s*R*(L.val+1) = s*D := by rw [mul_assoc,prod]
  have high : y 1 < s*R-s*D := (lt_sub_iff_add_lt).mpr (by
    simpa only [mul_neg,sub_neg_eq_add] using upper)
  have balance : s*R-s*D = -(L.val*(s*R)) := by rw [←exactD]; ring
  have low : -(L.val*(s*R)) ≤ g (y 0) := lower.trans (sub_le_self _ g0)
  exact (not_lt_of_ge low) ((epi.trans high).trans_eq balance)

end SpaceTimeOptimality.Optimality
