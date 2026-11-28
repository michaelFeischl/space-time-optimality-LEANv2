module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellForestPriceInternal

/-! The actually retained Binev score is bounded by the whole physical
projection-error price on its candidate time slab and spatial forest. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem energy_temporal_subset {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {T : {t : ℝ // 0<t}} (I K : TimePartition T) (s : Fin K.slabCount)
    (S : Finset (Fin I.slabCount)) (hS : ∀ i∈S,I.slab i⊆K.slab s) (L : E →L[ℝ] F)
    (g : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    (∑ i∈S,planeNVBSearchCellTimeEnergyInternal I i L g)≤planeNVBSearchCellTimeEnergyInternal K s L g := by
  let φ := fun t => ‖L (g t)‖^2
  have hμ : volume.restrict (K.slab s) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T K s]
    exact heatTimeSlabMeasure_le_global_internal T K s
  have hi : IntegrableOn φ (K.slab s) volume :=
    (L.comp_memLp' ((Lp.memLp g).mono_measure hμ)).integrable_norm_pow (p:=2) (by decide)
  have dis : Set.Pairwise (↑S) (fun i j => Disjoint (I.slab i) (I.slab j)) := fun _ _ _ _ h => I.slabs_disjoint _ _ h
  have hu : (⋃ i∈S,I.slab i)⊆K.slab s := by
    intro t ht
    obtain ⟨i,hi⟩ := mem_iUnion.mp ht
    obtain ⟨his,hit⟩ := mem_iUnion.mp hi
    exact hS i his hit
  have bound : (∑ i∈S,∫ t in I.slab i,φ t)≤∫ t in K.slab s,φ t := by
    rw [← integral_biUnion_finset (s:=I.slab) S (fun _ _ => measurableSet_Ioc) dis (fun i hi' => hi.mono_set (hS i hi'))]
    exact setIntegral_mono_set hi (Filter.Eventually.of_forall fun _ => sq_nonneg _) (Filter.Eventually.of_forall hu)
  exact_mod_cast (show (∑ i∈S,(planeNVBSearchCellTimeEnergyInternal I i L g : ℝ))≤
    (planeNVBSearchCellTimeEnergyInternal K s L g : ℝ) by simpa only [planeNVBSearchCellTimeEnergy_eq_internal] using bound)

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (K : TimePartition T) (s : Fin K.slabCount) (n : PlaneNVBNode r)

theorem planeNVBSearchCellTruncatedPrice_le_internal :
    planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s n ≤
      planeNVBSearchCellPriceInternal I M j p x hx f K s n := by
  classical
  let S := Finset.univ.filter fun i : Fin I.slabCount => I.slab i⊆K.slab s ∧
    PlaneNVBTree.isInternalAt ((M i).val.refinement n.root) n.path
  have hS (i) (hi : i∈S) : I.slab i⊆K.slab s := (Finset.mem_filter.mp hi).2.1
  let B := a.nodeTriangle n
  let R := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) ℝ
  let G := planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
  let D := (ContinuousLinearMap.id ℝ _-B.searchGradientProjectorInternal p.val).comp G
  let V := (ContinuousLinearMap.id ℝ _-B.searchValueProjectorInternal p.val).comp R
  let u := planeNVBSearchCellFineGradientInternal I M j p x hx f
  let A : NNReal := ⟨volume.real B.triangle.closedInterior,B.area_pos_internal.le⟩
  have hsum : planeNVBSearchCellTruncatedPriceInternal I M j p x hx f K s n=
      ∑ i∈S, planeNVBSearchCellPriceInternal I M j p x hx f I i n := by
    unfold planeNVBSearchCellTruncatedPriceInternal S
    rw [Finset.sum_filter]
  rw [hsum]
  change (∑ i∈S,(planeNVBSearchCellTimeEnergyInternal I i D u+A*planeNVBSearchCellTimeEnergyInternal I i V f))≤
    planeNVBSearchCellTimeEnergyInternal K s D u+A*planeNVBSearchCellTimeEnergyInternal K s V f
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  exact add_le_add (energy_temporal_subset I K s S hS D u)
    (mul_le_mul_of_nonneg_left (energy_temporal_subset I K s S hS V f) (by positivity))

theorem planeNVBSearchCellTruncatedForestPrice_le_internal (S : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) :
    planeNVBSearchCellTruncatedForestPriceInternal I M j p x hx f K s S≤
      planeNVBSearchCellForestPriceInternal I M j p x hx f K s S :=
  Finset.sum_le_sum fun m _ => planeNVBSearchCellTruncatedPrice_le_internal I M j p x hx f K s (S.val.leafNodes.get m)

end SpaceTimeOptimality.Optimality
