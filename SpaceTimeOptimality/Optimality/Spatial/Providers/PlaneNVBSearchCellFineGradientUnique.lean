module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellFineSlabGradientCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeLpActualSlabGluingInternal

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace SpaceTimeOptimality.Optimality.Providers

theorem existsUnique_planeNVBSearchCellFineGradient
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    {I : TimePartition T} {M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a}
    {j : ℕ} {p : {q : ℕ // 1≤q}} {x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω}
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩) := by assumption)
    {f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val))} :
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
    ∃! g : Lp (SpatialVectorL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)),
      ∀ i : Fin I.slabCount, ∀ᵐ t ∂volume.restrict (I.slab i), g t =
      SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t (P i)) := by
  intro P
  let w := planeNVBSearchCellFineSlabGradientInternal I M j p x hx f
  obtain ⟨g, hg, _⟩ := heatTimeLp_actualSlab_restrictions_existsUnique_internal T I w
  have hspec : ∀ i, ∀ᵐ t ∂volume.restrict (I.slab i), g t =
      SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω (PolynomialModule.eval t (P i)) := by
    intro i
    let hle : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
      exact heatTimeSlabMeasure_le_global_internal T I i
    have hrep := ((Lp.memLp g).mono_measure hle).coeFn_toLp
    have hrestrict := hg i
    rw [hrestrict] at hrep
    exact hrep.symm.trans ((planeNVBSearchCellFineSlabGradient_eq_iff I M j p x hx f i (w i)).mp rfl)
  refine ⟨g, hspec, ?_⟩
  intro v hv
  apply heatTimeLp_actualSlab_restrictions_injective_internal T I v g
  intro i
  let hle : volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
    exact heatTimeSlabMeasure_le_global_internal T I i
  apply Lp.ext
  exact ((Lp.memLp v).mono_measure hle).coeFn_toLp.trans
    ((Filter.EventuallyEq.trans (hv i) (Filter.EventuallyEq.symm (hspec i))).trans ((Lp.memLp g).mono_measure hle).coeFn_toLp.symm)

end SpaceTimeOptimality.Optimality.Providers
