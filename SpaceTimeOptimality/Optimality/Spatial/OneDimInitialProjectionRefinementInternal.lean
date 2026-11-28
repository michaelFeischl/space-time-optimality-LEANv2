module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpatialL2ProjectionProperties
public import SpaceTimeOptimality.Optimality.Spatial.OneDimSpaceTimeRefinementPropertiesInternal
import SpaceTimeOptimality.Optimality.Temporal.TimePartitionSlabs

/-! The initial condition in the Radau collocation equations uses the projector
on the current first slab. For admissible data it reproduces the initial datum
on every reachable one-dimensional comparison mesh. -/

public section

open MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
  {tEnd : {t : ℝ // 0 < t}} {k : {d : ℕ // 2 ≤ d}}
  {P Q : OneDimSpaceTimeMesh domain rootCount tEnd}

/-- Restricting a coarse cell polynomial gives a polynomial on each fine cell. -/
theorem oneDimConformingFESpace_subset_of_refines
    (p : {q : ℕ // 1 ≤ q}) {M N : OneDimForestMesh domain rootCount}
    (h : M.Refines N) :
    oneDimConformingFESpace domain rootCount p M ⊆
      oneDimConformingFESpace domain rootCount p N := by
  intro u hu T hT
  obtain ⟨S, hS, hTS⟩ := h T hT
  obtain ⟨q, hq⟩ := hu S hS
  exact ⟨q, hq.filter_mono (ae_mono (Measure.restrict_mono_set _ hTS))⟩

/-- Refining the space-time mesh preserves spatial nesting on the first slab. -/
theorem OneDimSpaceTimeMesh.first_spatial_refines_of_reachable
    (h : P.Reachable k Q) :
    (P.spatial ⟨0, P.time.slabCount_pos⟩).Refines
      (Q.spatial ⟨0, Q.time.slabCount_pos⟩) := by
  let i : Fin P.time.slabCount := ⟨0, P.time.slabCount_pos⟩
  let j : Fin Q.time.slabCount := ⟨0, Q.time.slabCount_pos⟩
  obtain ⟨parent, hsub, href⟩ :=
    (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k P Q h).2 j
  have hP : P.time.cut i.castSucc = 0 := P.time.cut_zero
  have hQ : Q.time.cut j.castSucc = 0 := Q.time.cut_zero
  let x := min (P.time.cut i.succ) (Q.time.cut j.succ)
  have hx : 0 < x := lt_min (hP ▸ P.time.cut_strictMono i.castSucc_lt_succ)
    (hQ ▸ Q.time.cut_strictMono j.castSucc_lt_succ)
  have hxP : x ∈ P.time.slab i := ⟨hP ▸ hx, min_le_left _ _⟩
  have hxQ : x ∈ Q.time.slab j := ⟨hQ ▸ hx, min_le_right _ _⟩
  have heq : parent = i := by
    by_contra hne
    exact Set.disjoint_left.mp (P.time.slabs_disjoint _ _ hne) (hsub hxQ) hxP
  rw [heq] at href
  exact href

/-- Projecting data resolved on the initial first mesh onto the current first
mesh reproduces the datum, as required by the Radau initial equation. -/
theorem OneDimSpaceTimeMesh.initial_projection_eq_of_reachable
    (p : {q : ℕ // 1 ≤ q}) (h : P.Reachable k Q)
    (u₀ : SpatialL2 ⟨1, by decide⟩ domain.openDomain)
    (hu₀ : u₀ ∈ oneDimConformingFESpaceL2 domain rootCount p
      (P.spatial ⟨0, P.time.slabCount_pos⟩)) :
    oneDimSpatialL2Projection domain rootCount p
      (Q.spatial ⟨0, Q.time.slabCount_pos⟩) u₀ = u₀ := by
  apply oneDimSpatialL2Projection_apply_of_mem
  obtain ⟨v, hv, rfl⟩ := hu₀
  exact ⟨v, oneDimConformingFESpace_subset_of_refines p
    (first_spatial_refines_of_reachable h) hv, rfl⟩

end SpaceTimeOptimality.Optimality
