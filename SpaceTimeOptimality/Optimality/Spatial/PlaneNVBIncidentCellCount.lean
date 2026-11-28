module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPhysicalShapeInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellContainersUniqueInternal
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Analysis.Convex.Measure

/-! Shape-uniform cardinality of all cells containing a point of a planar mesh. -/

public section

open Set Metric MeasureTheory Filter TopologicalSpace
open scoped Topology

namespace SpaceTimeOptimality.Optimality

/-- The number of closed leaf triangles incident at any one physical point is
at most the squared-diameter/area bound times the unit disk area. -/
theorem PlaneNVBMeshV2.incident_count_le
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) {σ : ℝ} (hs : 0<σ)
    (shape : ∀ i : Fin M.val.leafNodes.length, let K := (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior
      diam K^2 ≤ σ*volume.real K) (z : NVBPlane) :
    (Nat.card {i : Fin M.val.leafNodes.length // z ∈ (a.nodeTriangle (M.val.leafNodes.get i)).triangle.closedInterior} : ℝ)
      ≤ σ*volume.real (closedBall (0:NVBPlane) 1) := by
  classical
  let T (i : Fin M.val.leafNodes.length) := a.nodeTriangle (M.val.leafNodes.get i)
  let K i := (T i).triangle.closedInterior
  let A := {i : Fin M.val.leafNodes.length // z∈K i}
  let : Fintype A := Fintype.ofFinite _
  have pos (i) : 0<diam (K i) := by
    by_contra! hn
    have hz := le_antisymm hn diam_nonneg
    have h := (T i).area_le_diam_sq_internal
    change volume.real (K i)≤diam (K i)^2/2 at h
    rw [hz] at h
    linarith [(T i).area_pos_internal]
  have small : ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ i : A,t<diam (K i.val) :=
    eventually_all.mpr fun i => eventually_nhdsWithin_of_eventually_nhds (gt_mem_nhds (pos _))
  have positive : ∀ᶠ t : ℝ in 𝓝[>] 0, t ∈ Ioi (0:ℝ) := self_mem_nhdsWithin
  obtain ⟨ρ,hρ,all⟩ := (positive.and small).exists
  change 0<ρ at hρ
  let U (i : A) := interior (K i.val) ∩ closedBall z ρ
  have cv i : Convex ℝ (K i) := by change Convex ℝ (T i).triangle.closedInterior; rw [←(T i).triangle.convexHull_eq_closedInterior]; exact convex_convexHull ..
  have lb (i : A) : ρ^2 ≤ σ*volume.real (U i) := by
    let c := ρ/diam (K i.val)
    have hc : 0<c := div_pos hρ (pos _)
    have hle : c≤1 := (div_le_one (pos _)).mpr (all i).le
    have ce : c*diam (K i.val)=ρ := div_mul_cancel₀ ρ (pos _).ne'
    let G := AffineMap.homothety z c
    have sub : G '' interior (K i.val) ⊆ U i := by
      rintro _ ⟨x,hx,rfl⟩
      have eq : G x=z+c • (x-z) := by simp [G,AffineMap.homothety_apply,add_comm]
      rw [eq]
      refine ⟨(cv _).add_smul_sub_mem_interior i.property hx ⟨hc,hle⟩,?_⟩
      rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_of_nonneg hc.le,←ce]
      exact mul_le_mul_of_nonneg_left (dist_le_diam_of_mem (T i.val).triangle.isCompact_closedInterior.isBounded
        (interior_subset hx) i.property) hc.le
    have hf : volume (U i) ≠⊤ := (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top).ne
    have cmp := measureReal_mono sub hf
    have eqμ : volume.real (interior (K i.val))=volume.real (K i.val) :=
      congrArg ENNReal.toReal (measure_congr (interior_ae_eq_of_null_frontier ((cv _).addHaar_frontier volume)))
    have eq : volume.real (G '' interior (K i.val))=c^2*volume.real (K i.val) := by
      change (volume (AffineMap.homothety z c '' interior (K i.val))).toReal=_
      rw [Measure.addHaar_image_homothety,finrank_euclideanSpace_fin,abs_of_nonneg (sq_nonneg _),
        ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
      exact congrArg (c^2*·) eqμ
    rw [eq] at cmp
    calc
      ρ^2 = c^2*diam (K i.val)^2 := by rw [←mul_pow,ce]
      _ ≤ c^2*(σ*volume.real (K i.val)) := mul_le_mul_of_nonneg_left (shape i.val) (sq_nonneg _)
      _ = σ*(c^2*volume.real (K i.val)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left cmp hs.le
  have dis : Pairwise fun i j : A => Disjoint (U i) (U j) := by
    intro i j h
    apply Set.disjoint_left.mpr
    intro x hi hj
    apply h
    apply Subtype.ext
    apply M.cell_containers_eq_internal (K i.val ∩ K j.val) _ i.val j.val inter_subset_left inter_subset_right
    exact ⟨x,by rw [interior_inter]; exact ⟨hi.1,hj.1⟩⟩
  have area : volume.real (closedBall z ρ) = ρ^2*volume.real (closedBall (0:NVBPlane) 1) := by
    conv_lhs => rw [←mul_one ρ]
    rw [measureReal_def,Measure.addHaar_closedBall_mul_of_pos volume z hρ,finrank_euclideanSpace_fin,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  have sum := Finset.sum_le_sum (fun (i:A) (_ : i∈Finset.univ) => lb i)
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←Finset.mul_sum] at sum
  rw [←measureReal_iUnion_fintype dis (fun _ => isOpen_interior.measurableSet.inter measurableSet_closedBall)
    (fun i => (lt_of_le_of_lt (measure_mono inter_subset_right) measure_closedBall_lt_top).ne)] at sum
  have upper := measureReal_mono (μ:=volume) (iUnion_subset (fun i : A => (inter_subset_right : U i ⊆ closedBall z ρ))) measure_closedBall_lt_top.ne
  rw [area] at upper
  change (Nat.card A:ℝ)≤_
  rw [Nat.card_eq_fintype_card]
  apply (le_of_mul_le_mul_right _ (sq_pos_of_pos hρ))
  exact sum.trans ((mul_le_mul_of_nonneg_left upper hs.le).trans_eq (by ring))

end SpaceTimeOptimality.Optimality
