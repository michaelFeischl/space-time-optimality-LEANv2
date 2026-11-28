module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalSearchWeightInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPrismProductRepresentativeInternal

/-! The coarsening weight is the sum of the two actual product-prism L² energies. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

private theorem search_product_energy {a b : ℝ} (T : SpatialInterval)
    (g : ℝ → Lp ℝ 2 (volume.restrict T.oneDimClosedCell)) (hg : MemLp g 2 (volume.restrict (Ioc a b))) :
    let μ := volume.restrict (Ioc a b)
    let ν := volume.restrict T.oneDimClosedCell
    ∃ G : Lp ℝ 2 (μ.prod ν),
      (∀ᵐ t ∂μ, ∀ᵐ x ∂ν, g t x = G (t,x)) ∧
       (∫ t, ‖g t‖^2 ∂μ) = ‖G‖^2 := by
  intro μ ν
  let F := hg.toLp g
  obtain ⟨G,⟨hG,hE⟩,_⟩ := oneDimPrismNestedL2_productEnergy_existsUnique_internal a b T F
  refine ⟨G,?_,?_⟩
  · filter_upwards [hg.coeFn_toLp,hG] with t ht h
    exact ht ▸ h
  · calc
      _ = ∫ t, ‖F t‖^2 ∂μ := integral_congr_ae (hg.coeFn_toLp.symm.mono fun t ht => congrArg (fun v => ‖v‖^2) ht)
      _ = ‖F‖^2 := by dsimp only [μ]; rw [← real_inner_self_eq_norm_sq F,L2.inner_def]; simp only [real_inner_self_eq_norm_sq]
      _ = _ := hE.trans (by rw [← real_inner_self_eq_norm_sq G,L2.inner_def]; simp only [real_inner_self_eq_norm_sq])

/-- On every supported spatial interval, the gradient and load defects admit
joint product-measurable L² representatives, with exactly the source weight. -/
theorem oneDimPhysicalSearchWeight_productEnergy_internal
    {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}} {tEnd : {t : ℝ // 0 < t}}
    (F : OneDimSpaceTimeMesh domain roots tEnd) (p : {n : ℕ // 1 ≤ n}) (k : {n : ℕ // 2 ≤ n})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots tEnd F p k)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (j : Fin F.time.slabCount) (T : SpatialInterval) (hT : T.oneDimClosedCell ⊆ domain.oneDimClosedCell) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let R := domain.searchCellRestrictionInternal T hT
    let C := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 1 => ℝ) 0
    let G := fun t => R (C.compLp (oneDimGradientCLM_internal domain (u.val.val t)))
    let f := fun t => R (load t)
    let μ := volume.restrict (F.time.slab j)
    let ν := volume.restrict T.oneDimClosedCell
    ∃ G' f' : Lp ℝ 2 (μ.prod ν),
      (∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (G t - T.searchCellProjectorInternal p.val true (G t)) x = G' (t,x)) ∧
      (∀ᵐ t ∂μ, ∀ᵐ x ∂ν, (f t - T.searchCellProjectorInternal p.val false (f t)) x = f' (t,x)) ∧
      (oneDimPhysicalSearchWeightInternal F p k u load j T : ℝ) = ‖G'‖^2 + (volume T.oneDimClosedCell).toReal^2 * ‖f'‖^2 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro R C G f μ ν
  have hμ : μ ≤ volume.restrict (Ioo 0 tEnd.val) := by
    dsimp [μ]
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal tEnd F.time j]
    exact heatTimeSlabMeasure_le_global_internal tEnd F.time j
  have hG : MemLp G 2 μ := ((R.comp ((C.compLpL 2 _).comp (oneDimGradientCLM_internal domain))).comp_memLp u.val.val).mono_measure hμ
  have hf : MemLp f 2 μ := (R.comp_memLp load).mono_measure hμ
  obtain ⟨G',hsG,heG⟩ := search_product_energy (a := F.time.cut j.castSucc) (b := F.time.cut j.succ) T _
    (hG.sub ((T.searchCellProjectorInternal p.val true).comp_memLp' hG))
  obtain ⟨f',hsf,hef⟩ := search_product_energy (a := F.time.cut j.castSucc) (b := F.time.cut j.succ) T _
    (hf.sub ((T.searchCellProjectorInternal p.val false).comp_memLp' hf))
  refine ⟨G',f',hsG,hsf,?_⟩
  exact (oneDimPhysicalSearchWeightInternal_eq F p k u load j T hT).2.2.trans
    (congrArg₂ (fun x y : ℝ => x + (volume T.oneDimClosedCell).toReal^2*y) heG hef)

end SpaceTimeOptimality.Optimality
