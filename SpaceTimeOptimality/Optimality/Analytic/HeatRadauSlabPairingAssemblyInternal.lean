module

public import SpaceTimeOptimality.Optimality.Analytic.HeatAmbientGraphBilinearInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointTestSpaceInternal

/-! Equalities between physical slab integrals and global Hilbert pairings
for independent, possibly discontinuous representatives on each slab. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T)

/-- Sum the actual slab integrals to get the global Hilbert L² inner product. -/
theorem TimePartition.sum_slab_inner_of_ae_internal {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : Lp E 2 (volume.restrict (Ioo 0 T.val))) (f g : Fin P.slabCount → ℝ → E)
    (hf : ∀ i, ⇑u =ᵐ[volume.restrict (P.slab i)] f i)
    (hg : ∀ i, ⇑v =ᵐ[volume.restrict (P.slab i)] g i) :
    (∑ i, ∫ t in P.cut i.castSucc..P.cut i.succ, inner ℝ (f i t) (g i t))=inner ℝ u v := by
  have he (i) : (∫ t in P.cut i.castSucc..P.cut i.succ, inner ℝ (f i t) (g i t)) =
      ∫ t in P.slab i, inner ℝ (u t) (v t) := by
    rw [intervalIntegral.integral_of_le (P.cut_strictMono i.castSucc_lt_succ).le]
    apply integral_congr_ae
    filter_upwards [hf i,hg i] with t hu hv
    rw [hu,hv]
  have hi (i) : IntegrableOn (fun t => inner ℝ (u t) (v t)) (P.slab i) :=
    (L2.integrable_inner (𝕜:=ℝ) u v).mono_measure (P.radauAdjoint_slab_measure_le_global_internal i)
  simp_rw [he]
  rw [← integral_iUnion_fintype (s:=P.slab) (fun _ => measurableSet_Ioc) P.slabs_disjoint hi,
    P.iUnion_slab_eq_Ioc,integral_Ioc_eq_integral_Ioo,L2.inner_def]

/-- In particular arbitrary full spatial dual loads retain their true
pairing with the actual time-space test when assembled slab by slab. -/
theorem TimePartition.sum_slab_dual_of_ae_internal (n : {d : ℕ // 0<d})
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    (u : Lp (SpatialH10Dual n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (v : Lp (SpatialH10 n Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (f : Fin P.slabCount → ℝ → SpatialH10Dual n Ω) (g : Fin P.slabCount → ℝ → SpatialH10 n Ω)
    (hf : ∀ i, ⇑u =ᵐ[volume.restrict (P.slab i)] f i)
    (hg : ∀ i, ⇑v =ᵐ[volume.restrict (P.slab i)] g i) :
    (∑ i, ∫ t in P.cut i.castSucc..P.cut i.succ, (show SpatialH10 n Ω →L[ℝ] ℝ from f i t) (g i t)) =
      heatTimeDualPairingInternal n Ω T u v := by
  let R : SpatialH10Dual n Ω →L[ℝ] SpatialH10 n Ω := (InnerProductSpace.toDual ℝ (SpatialH10 n Ω)).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hau (i) : ⇑(heatTimeRieszInverseInternal n Ω T u) =ᵐ[volume.restrict (P.slab i)] fun t => R (f i t) := by
    filter_upwards [ae_mono (P.radauAdjoint_slab_measure_le_global_internal i) (R.coeFn_compLpL u),hf i] with t ht h
    exact ht.trans (congrArg R h)
  have h := P.sum_slab_inner_of_ae_internal (heatTimeRieszInverseInternal n Ω T u) v _ g hau hg
  have hp (f : SpatialH10Dual n Ω) (g : SpatialH10 n Ω) :
      inner ℝ (R f) g = (show SpatialH10 n Ω →L[ℝ] ℝ from f) g := InnerProductSpace.toDual_symm_apply
  simpa only [hp,heatTimeRieszInverse_pair_internal] using h

end SpaceTimeOptimality.Optimality
