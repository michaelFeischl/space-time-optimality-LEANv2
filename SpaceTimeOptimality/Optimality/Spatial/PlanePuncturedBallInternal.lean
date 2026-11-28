module

public import SpaceTimeOptimality.Optimality.Spatial.NVBPlane
public import Mathlib.Analysis.Normed.Module.Connected
public import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-! Punctured physical planar balls remain connected. -/

public section

open Set Metric

namespace SpaceTimeOptimality.Optimality

theorem plane_punctured_ball_isPreconnected_internal (z : NVBPlane) (ε : ℝ) (hε : 0 < ε) :
    IsPreconnected (ball z ε \ {z}) := by
  have rank : 1 < Module.rank ℝ NVBPlane := by
    rw [← Module.finrank_eq_rank]
    norm_num [NVBPlane]
  let e : OpenPartialHomeomorph NVBPlane NVBPlane := OpenPartialHomeomorph.univBall z ε
  have src : e.source = univ := OpenPartialHomeomorph.univBall_source z ε
  have tgt : e.target = ball z ε := OpenPartialHomeomorph.univBall_target z hε
  have e0 : e 0 = z := OpenPartialHomeomorph.univBall_apply_zero z ε
  have image : e '' ({0}ᶜ : Set NVBPlane) = ball z ε \ {z} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      refine ⟨tgt ▸ e.map_source (src ▸ mem_univ y), ?_⟩
      intro he
      have hy0 : e y = e 0 := (mem_singleton_iff.mp he).trans e0.symm
      exact hy (mem_singleton_iff.mpr (e.injOn (src ▸ mem_univ y) (src ▸ mem_univ 0) hy0))
    · rintro ⟨hx, hne⟩
      have ht : x ∈ e.target := tgt.symm ▸ hx
      refine ⟨e.symm x, ?_, e.right_inv ht⟩
      intro hy
      have hy0 : e.symm x = 0 := mem_singleton_iff.mp hy
      exact hne (mem_singleton_iff.mpr ((e.right_inv ht).symm.trans ((congrArg e hy0).trans e0)))
  rw [← image]
  exact (isConnected_compl_singleton_of_one_lt_rank rank (0 : NVBPlane)).isPreconnected.image e
    (OpenPartialHomeomorph.continuous_univBall z ε).continuousOn

end SpaceTimeOptimality.Optimality
