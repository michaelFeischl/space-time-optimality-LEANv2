module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPrismCountV2
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBMeshV2CountInternal
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Bulk marking on the true planar slab and prism tags. Every subset
meeting the squared-indicator inequality is an allowed mark. -/

@[expose] public section

namespace SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2

variable {Ω : Set NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 Ω r} {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 Ω r a T)

abbrev PrismTagInternal := Σ i : Fin Q.time.slabCount,Fin (Q.spatial i).val.leafNodes.length

abbrev BulkTagInternal := Fin Q.time.slabCount ⊕ Q.PrismTagInternal

theorem prismTag_card_internal : Fintype.card Q.PrismTagInternal=Q.prismCount := by
  rw [Fintype.card_sigma]
  simp only [Fintype.card_fin,prismCount,← Fin.sum_univ_def,PlaneNVBMeshV2.physical_cells_card_eq_leafNodes_length]

/-- The finite marking set is arbitrary, including all ties. -/
def IsBulkMarkingInternal (weight : Q.BulkTagInternal → ℝ) (θ : ℝ) (S : Finset Q.BulkTagInternal) : Prop :=
  θ*(∑ t,weight t)≤∑ t∈S,weight t

theorem bulk_all_internal (weight : Q.BulkTagInternal → ℝ) (hn : ∀ t,0≤weight t) {θ : ℝ} (hθ : θ≤1) :
    Q.IsBulkMarkingInternal weight θ Finset.univ := by
  exact mul_le_of_le_one_left (Finset.sum_nonneg fun t _ => hn t) hθ

theorem bulk_nonempty_internal {weight : Q.BulkTagInternal → ℝ} {θ : ℝ} {S : Finset Q.BulkTagInternal}
    (hθ : 0<θ) (hp : 0<∑ t,weight t) (h : Q.IsBulkMarkingInternal weight θ S) :
    ∃ t∈S,0<weight t := by
  by_contra! neg
  exact (not_le_of_gt (mul_pos hθ hp)) (h.trans (Finset.sum_nonpos neg))

end SpaceTimeOptimality.Optimality.PlaneNVBSpaceTimeMeshV2
