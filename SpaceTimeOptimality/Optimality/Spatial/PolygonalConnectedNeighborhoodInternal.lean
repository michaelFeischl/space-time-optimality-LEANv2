module

public import SpaceTimeOptimality.Optimality.Spatial.PolygonalLipschitzDomain
public import SpaceTimeOptimality.Optimality.Spatial.PlanePuncturedBallInternal
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Algebra.Group.ContinuousDiv

/-! Small connected subsets of a Lipschitz polygon around boundary points.
Flattening the given boundary graph reduces the construction to a convex
half-ball. These sets contain a smaller relative neighborhood of the point. -/

public section

open Set Metric

namespace SpaceTimeOptimality.Optimality

private noncomputable def graphShear (g : ℝ → ℝ) (hg : Continuous g) :
    (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun q := (q.1, q.2 - g q.1)
  invFun q := (q.1, q.2 + g q.1)
  left_inv q := by simp
  right_inv q := by simp
  continuous_toFun := continuous_fst.prodMk (continuous_snd.sub (hg.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk (continuous_snd.add (hg.comp continuous_fst))

theorem polygonal_boundary_connected_neighborhood_internal
    {Ω : Set NVBPlane} (hΩ : PolygonalLipschitzDomain Ω)
    (z : NVBPlane) (hz : z ∈ frontier Ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Set NVBPlane, ∃ δ : ℝ, 0 < δ ∧ IsPreconnected C ∧
      C ⊆ Ω ∩ ball z ε ∧ z ∉ C ∧ Ω ∩ ball z δ ⊆ C := by
  obtain ⟨r, e, L, g, hr, hg, hchart⟩ := hΩ.2.2.2.2 z hz
  let coordinates : NVBPlane ≃ₜ (ℝ × ℝ) :=
    (((Homeomorph.subRight z).trans e.toHomeomorph).trans
      (PiLp.homeomorph 2 (fun _ : Fin 2 => ℝ))).trans (Homeomorph.finTwoArrow (X := ℝ))
  let F := coordinates.trans (graphShear g hg.continuous)
  have second (x : NVBPlane) : (F x).2 = (e (x-z)) 1 - g ((e (x-z)) 0) := rfl
  have chart (x : NVBPlane) (hx : x ∈ ball z r) : x ∈ Ω ↔ 0 < (F x).2 := by
    have eqx := Set.ext_iff.mp hchart x
    simpa only [mem_inter_iff, mem_setOf_eq, hx, and_true, true_and, second, sub_pos] using eqx
  have hopen : IsOpen (F.symm ⁻¹' ball z (min ε r)) := isOpen_ball.preimage F.symm.continuous
  have hcenter : F z ∈ F.symm ⁻¹' ball z (min ε r) := by
    simp only [mem_preimage, F.symm_apply_apply]
    exact mem_ball_self (lt_min hε hr)
  obtain ⟨ρ, hρ, hsmall⟩ := Metric.isOpen_iff.mp hopen (F z) hcenter
  let D : Set (ℝ × ℝ) := ball (F z) ρ ∩ {q | 0 < q.2}
  let C := F ⁻¹' D
  have convexD : Convex ℝ D := (convex_ball _ _).inter
    ((convex_Ioi (0 : ℝ)).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  have connected : IsPreconnected C := F.isPreconnected_preimage.mpr convexD.isPreconnected
  have csub : C ⊆ Ω ∩ ball z ε := by
    intro x hx
    have hball : x ∈ ball z (min ε r) := by simpa only [mem_preimage, F.symm_apply_apply] using hsmall hx.1
    have he := (mem_ball.mp hball).trans_le (min_le_left _ _)
    have hrx := (mem_ball.mp hball).trans_le (min_le_right _ _)
    exact ⟨(chart x hrx).mpr hx.2, he⟩
  have nearOpen : IsOpen ((F ⁻¹' ball (F z) ρ) ∩ ball z r) :=
    (isOpen_ball.preimage F.continuous).inter isOpen_ball
  have nearMem : z ∈ (F ⁻¹' ball (F z) ρ) ∩ ball z r :=
    ⟨mem_ball_self hρ, mem_ball_self hr⟩
  obtain ⟨δ, hδ, hδsub⟩ := Metric.isOpen_iff.mp nearOpen z nearMem
  refine ⟨C, δ, hδ, connected, csub, ?_, ?_⟩
  · intro h
    exact Set.disjoint_left.mp (disjoint_frontier_iff_isOpen.mpr hΩ.1) hz (csub h).1
  · rintro x ⟨hxΩ, hxδ⟩
    have hnear := hδsub hxδ
    exact ⟨hnear.1, (chart x hnear.2).mp hxΩ⟩

/-- Interior punctured balls and boundary graph half-balls give the same
local connectivity property at every point of the polygon's closure. -/
theorem polygonal_connected_punctured_neighborhood_internal
    {Ω : Set NVBPlane} (hΩ : PolygonalLipschitzDomain Ω)
    (z : NVBPlane) (hz : z ∈ closure Ω) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : Set NVBPlane, ∃ δ : ℝ, 0 < δ ∧ IsPreconnected C ∧
      C ⊆ Ω ∩ ball z ε ∧ z ∉ C ∧ (Ω ∩ ball z δ) \ {z} ⊆ C := by
  by_cases inside : z ∈ Ω
  · obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hΩ.1 z inside
    let δ := min r ε
    have hδ : 0 < δ := lt_min hr hε
    refine ⟨ball z δ \ {z}, δ, hδ, plane_punctured_ball_isPreconnected_internal z δ hδ, ?_, ?_, ?_⟩
    · rintro x ⟨hx, _⟩
      exact ⟨hball ((mem_ball.mp hx).trans_le (min_le_left _ _)),
        (mem_ball.mp hx).trans_le (min_le_right _ _)⟩
    · exact fun h => h.2 (mem_singleton z)
    · exact fun _ h => ⟨h.1.2, h.2⟩
  · have boundary : z ∈ frontier Ω := by
      rw [frontier, hΩ.1.interior_eq]
      exact ⟨hz, inside⟩
    obtain ⟨C, δ, hδ, hc, hsub, hnot, hcontains⟩ :=
      polygonal_boundary_connected_neighborhood_internal hΩ z boundary ε hε
    exact ⟨C, δ, hδ, hc, hsub, hnot, fun _ h => hcontains h.1⟩

end SpaceTimeOptimality.Optimality
