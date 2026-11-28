module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialRegularEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedSpatialMassInternal

/-! Uniform spatial reduction from the cited companion estimates and the
proved geometry of each planar marked refinement, evaluated at loads
that are weakly H¹ on every actual coarse time slab. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

/-- The two cited spatial constants give one squared-mass bound for all
realizations of all marking sets in the fixed planar family. -/
theorem planeNVB_citedSpatialRegular_markedMass_internal
    (Ω : Opens NVBPlane) (r : ℕ) (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    (j : ℕ) (p : {n : ℕ // 1 ≤ n}) (Cr : {c : ℝ // 0 < c})
    (cited : PlaneNVBCitedSpatialRegularEstimatesInternal Ω r a j p Cr) :
    letI : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a.property.1.2.1⟩
    ∃ Λ1 Λ2 : ℝ, 0 < Λ1 ∧ 0 < Λ2 ∧
    ∀ {T : {t : ℝ // 0 < t}} (Cg : {c : ℝ // 1 ≤ c})
      (P : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
      (hP : P.IsAdmissibleInternal Cg Cr)
      (Q : P.ComparisonMeshInternal ⟨j+2, by omega⟩ Cg Cr)
      (x : SpatialH10 ⟨2, by omega⟩ Ω)
      (hxP : x ∈ planeNVBConformingFESpace p (P.spatial ⟨0, P.time.slabCount_pos⟩))
      (f : Lp (SpatialL2 ⟨2, by omega⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
      (hfCurrent : HeatModelLoadHasInitialH1 ⟨2, by omega⟩ Ω T P.time f)
      (S : Finset P.BulkTagInternal),
      (∀ q, ∃ i, Q.val.time.slab q ⊆ P.time.slab i ∧
        ∀ z ∈ P.markedSpatialRequestsInternal S i,
          PlaneNVBTree.isInternalAt ((Q.val.spatial q).val.refinement z.root) z.path) →
      ∀ δ : ℝ, 0 < δ →
      let hxQ := P.first_fe_of_reachable_internal ⟨j+2, by omega⟩ Q.property.1 p hxP
      let marked := Finset.univ.filter (fun b : P.PrismTagInternal => Sum.inr b ∈ S)
      let mass := fun b : P.PrismTagInternal =>
        (planeNVBSpatialIndicatorSqInternal P.time P.spatial j p x hxP f b.1 b.2).val
      (∑ q : Q.val.PrismTagInternal,
        (planeNVBSpatialIndicatorSqInternal Q.val.time Q.val.spatial j p x hxQ f q.1 q.2).val) ≤
        (1+δ) * ((∑ b ∈ markedᶜ, mass b) + Real.sqrt (1/2 : ℝ) * ∑ b ∈ marked, mass b) +
        (1+1/δ) * (Λ1^2+Λ2^2) *
          ‖planeNVBSelectedGraphPointInternal Q.val.time Q.val.spatial j p x hxQ f -
            planeNVBSelectedGraphPointInternal P.time P.spatial j p x hxP f‖^2 := by
  classical
  let : Fact (Bornology.IsBounded (Ω : Set NVBPlane)) := ⟨a.property.1.2.1⟩
  obtain ⟨Λ1, Λ2, positive1, positive2, estimates⟩ := cited
  refine ⟨Λ1, Λ2, positive1, positive2, ?_⟩
  intro T Cg P hP Q x hxP f hfCurrent S realizes δ positiveδ hxQ marked mass
  have stability := (estimates Cg P hP Q x hxP f hfCurrent markedᶜ).1
  have reduction := (estimates Cg P hP Q x hxP f hfCurrent marked).2
  have strict : ∀ b ∈ marked, ∀ q : Q.val.PrismTagInternal,
      P.IsPrismParentInternal Q.val b q →
      let z := (P.spatial b.1).val.leafNodes.get b.2
      let D := planeNVBReducedSpatialInternal P.time P.spatial b.1
      let old := D.val.leafNodes.get (planeNVBReducedCellIndexInternal P.time P.spatial b.1 b.2)
      PlaneNVBTree.isInternalAt ((Q.val.spatial q.1).val.refinement z.root) z.path ∧
        PlaneNVBTree.isInternalAt
          ((planeNVBReducedSpatialInternal Q.val.time Q.val.spatial q.1).val.refinement old.root) old.path := by
    intro b hb q parent
    exact P.strict_marked_histories_internal Q.val _ S Q.property.1 realizes b
      (Finset.mem_filter.mp hb).2 q.1 parent.1
  exact P.citedSpatial_mass_of_patchEstimates_internal Q.val Q.property.1 j p x hxP hxQ f
    marked Λ1 Λ2 δ positive1.le positive2.le positiveδ
    (sub_le_iff_le_add'.mp stability) (sub_le_iff_le_add'.mp (reduction strict))

end SpaceTimeOptimality.Optimality
