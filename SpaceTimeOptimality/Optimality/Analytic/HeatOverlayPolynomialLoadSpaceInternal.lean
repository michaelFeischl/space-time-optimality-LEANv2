module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauSlabPairingAssemblyInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTemporalPolynomialCoeffProductInternal

/-! The auxiliary broken degree-k load space on a fixed spatial overlay.
All time meshes embed into the same ambient Bochner space. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (k : ℕ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (S : Submodule ℝ E)

theorem heatOverlayLoadCoefficients_glue_internal (c : Fin P.slabCount → Fin (k+1) → S) :
    ∃! g : Lp E 2 (volume.restrict (Ioo 0 T.val)), ∀ i,
      ⇑g =ᵐ[volume.restrict (P.slab i)] fun t => ∑ n : Fin (k+1), t^n.val • (c i n).val := by
  let F (i) := heatTemporalPolynomial_ofCoeffs k (fun n => (c i n).val)
  let h (i : Fin P.slabCount) := heatPolynomialModule_eval_memLp_Ioc_internal (F i) _ _ (P.cut_strictMono i.castSucc_lt_succ)
  obtain ⟨u,hu,hu'⟩ := heatTimeLp_actualSlab_restrictions_existsUnique_internal T P (fun i => (h i).toLp (fun t => PolynomialModule.eval t (F i)))
  have he (i t) : PolynomialModule.eval t (F i) = ∑ n : Fin (k+1), t^n.val • (c i n).val := heatTemporalPolynomial_ofCoeffs_eval k _ t
  refine ⟨u,fun i => ?_,fun z hz => hu' z (fun i => (MemLp.toLp_eq_toLp_iff ..).mpr ?_)⟩
  · simpa only [he] using (MemLp.toLp_eq_toLp_iff ..).mp (hu i)
  · simpa only [he] using hz i

/-- Assembly of freely chosen overlay-valued polynomial coefficients on each
slab. Coordinates are physical time monomials, independent of the mesh. -/
noncomputable def TimePartition.overlayLoadCoefficientLinearInternal :
    (Fin P.slabCount → Fin (k+1) → S) →ₗ[ℝ] Lp E 2 (volume.restrict (Ioo 0 T.val)) where
  toFun c := (heatOverlayLoadCoefficients_glue_internal P k S c).choose
  map_add' c d := by
    symm
    apply (heatOverlayLoadCoefficients_glue_internal P k S (c+d)).choose_spec.2
    intro i
    filter_upwards [ae_mono (P.radauAdjoint_slab_measure_le_global_internal i) (Lp.coeFn_add (heatOverlayLoadCoefficients_glue_internal P k S c).choose (heatOverlayLoadCoefficients_glue_internal P k S d).choose),
      (heatOverlayLoadCoefficients_glue_internal P k S c).choose_spec.1 i,(heatOverlayLoadCoefficients_glue_internal P k S d).choose_spec.1 i] with t h hc hd
    simpa only [Pi.add_apply,Submodule.coe_add,smul_add,Finset.sum_add_distrib,hc,hd] using h
  map_smul' r c := by
    symm
    apply (heatOverlayLoadCoefficients_glue_internal P k S (r • c)).choose_spec.2
    intro i
    filter_upwards [ae_mono (P.radauAdjoint_slab_measure_le_global_internal i) (Lp.coeFn_smul r (heatOverlayLoadCoefficients_glue_internal P k S c).choose),
      (heatOverlayLoadCoefficients_glue_internal P k S c).choose_spec.1 i] with t h hc
    refine h.trans ?_
    change r • (heatOverlayLoadCoefficients_glue_internal P k S c).choose t = ∑ n, t^n.val • (r • (c i n).val)
    rw [hc,Finset.smul_sum]
    exact Finset.sum_congr rfl (fun n _ => smul_comm r (t^n.val) _)

noncomputable def TimePartition.overlayPolynomialLoadSpaceInternal :
    Submodule ℝ (Lp E 2 (volume.restrict (Ioo 0 T.val))) :=
  (P.overlayLoadCoefficientLinearInternal k S).range

/-- Membership exactly means being an ordinary spatial-overlay-valued
polynomial of degree at most k independently on each physical slab. -/
theorem TimePartition.overlayPolynomialLoadSpace_mem_iff_internal
    (g : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    g∈P.overlayPolynomialLoadSpaceInternal k S ↔ ∀ i, ∃ c : Fin (k+1) → S,
      ⇑g =ᵐ[volume.restrict (P.slab i)] fun t => ∑ n : Fin (k+1), t^n.val • (c n).val := by
  constructor
  · rintro ⟨c,rfl⟩ i
    exact ⟨c i,(heatOverlayLoadCoefficients_glue_internal P k S c).choose_spec.1 i⟩
  · intro h
    choose c hc using h
    exact ⟨c,((heatOverlayLoadCoefficients_glue_internal P k S c).choose_spec.2 g hc).symm⟩

theorem TimePartition.overlayPolynomialLoadSpace_finiteDimensional_internal [FiniteDimensional ℝ S] :
    FiniteDimensional ℝ (P.overlayPolynomialLoadSpaceInternal k S) :=
  Module.Finite.range _

/-- Time refinement on the fixed spatial overlay only restricts the very
same polynomial, so the source auxiliary load spaces are nested. -/
theorem TimePartition.overlayPolynomialLoadSpace_mono_internal (U : TimePartition T)
    (h : ∀ i : Fin U.slabCount, ∃ j : Fin P.slabCount, U.slab i ⊆ P.slab j) :
    P.overlayPolynomialLoadSpaceInternal k S ≤ U.overlayPolynomialLoadSpaceInternal k S := by
  intro g hg
  apply (U.overlayPolynomialLoadSpace_mem_iff_internal k S g).mpr
  intro i
  obtain ⟨j,hij⟩ := h i
  obtain ⟨c,hc⟩ := (P.overlayPolynomialLoadSpace_mem_iff_internal k S g).mp hg j
  exact ⟨c,hc.filter_mono (ae_mono (Measure.restrict_mono_set volume hij))⟩

end SpaceTimeOptimality.Optimality
