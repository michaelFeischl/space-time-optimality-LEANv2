module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPrismMatchingSlicesClosedInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPrismMatchingSlicesDistanceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauPrismResidualInternal

/-! Product representatives of genuine nested Bochner L² classes, including
the unprojected heat residual on each physical interval prism. -/

public section

open MeasureTheory Set Filter
open scoped Topology

namespace SpaceTimeOptimality.Optimality

/-- Each nested real spatial L² class on a finite time measure has exactly one
product L² class agreeing with it on almost every spatial slice. -/
theorem heatPrismProductRepresentative_existsUnique_internal
    {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [SFinite ν]
    (F : Lp (Lp ℝ 2 ν) 2 μ) :
    ∃! f : Lp ℝ 2 (μ.prod ν), ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (F t : Lp ℝ 2 ν) x = f (t,x) := by
  classical
  have hd : DenseRange ((↑) : Lp.simpleFunc (Lp ℝ 2 ν) 2 μ → Lp (Lp ℝ 2 ν) 2 μ) :=
    Lp.simpleFunc.denseRange (by norm_num)
  obtain ⟨U,hU,hlim⟩ := mem_closure_iff_seq_limit.mp (hd F)
  have hrepr (n : ℕ) : ∃ g : α × β → ℝ, MemLp g 2 (μ.prod ν) ∧
      ∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (U n t : Lp ℝ 2 ν) x = g (t,x) := by
    obtain ⟨s,hs⟩ := hU n
    rw [← hs]
    exact heatPrismSimple_jointRepresentative_internal μ ν s
  obtain ⟨u,f,hm,hf⟩ := heatPrismMatchingSlices_exists_product_limit_internal μ ν U F hlim hrepr
  have h := heatPrismMatchingSlices_tendsto_internal μ ν U u F f hlim hf hm
  refine ⟨f,h,?_⟩
  intro g hg
  apply dist_eq_zero.mp
  rw [heatPrismMatchingSlices_dist_internal μ ν F F g f hg h, dist_self]

/-- On a physical prism the nested energy is the squared product norm of the
unique product class realizing its slices. No representative is an input. -/
theorem oneDimPrismNestedL2_productEnergy_existsUnique_internal
    (a b : ℝ) (T : SpatialInterval)
    (F : Lp (Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) 2 (volume.restrict (Ioc a b))) :
    let μ := volume.restrict (Ioc a b)
    let ν := volume.restrict T.oneDimClosedCell
    ∃! f : Lp ℝ 2 (μ.prod ν), (∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      (F t : Lp ℝ 2 ν) x = f (t,x)) ∧ ‖F‖^2 = ∫ z, ‖f z‖^2 ∂(μ.prod ν) := by
  intro μ ν
  obtain ⟨f,h,hu⟩ := heatPrismProductRepresentative_existsUnique_internal μ ν F
  exact ⟨f,⟨h,oneDimPrismNestedL2_norm_sq_eq_product_internal a b T F f (Lp.memLp f) h⟩,
    fun g hg => hu g hg.1⟩

/-- The raw physical cell residual has a product L² representative and the
cell energy used by the spatial indicator equals its product integral. -/
theorem oneDimRadauPrismResidual_productEnergy_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (Q : OneDimSpaceTimeMesh domain rootCount tEnd) (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (u : OneDimRadauTrialGlobalLpIntersection domain rootCount tEnd Q p k) (i : Fin Q.time.slabCount)
    (T : {c : SpatialInterval // c ∈ (Q.spatial i).cells})
    (load : Lp (SpatialL2 ⟨1, Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val))) :
    let r := oneDimRadauPrismResidualInternal domain rootCount tEnd Q p k u i T load
    let μ := volume.restrict (Q.time.slab i)
    let ν := volume.restrict T.val.oneDimClosedCell
    ∃! f : Lp ℝ 2 (μ.prod ν), (∀ᵐ t ∂μ, ∀ᵐ x ∂ν,
      (r t : Lp ℝ 2 ν) x = f (t,x)) ∧ ‖r‖^2 = ∫ z, ‖f z‖^2 ∂(μ.prod ν) := by
  intro r μ ν
  exact oneDimPrismNestedL2_productEnergy_existsUnique_internal _ _ T.val r

end SpaceTimeOptimality.Optimality
