module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchPrismGalerkinEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimUniformCitedPriceResidualInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauGlobalSeparatedMassInternal

/-! Sum the two actual search projection errors over the prisms of an
admissible comparison mesh, using its own selected Galerkin solution. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain

open Classical in
/-- The restricted gradient energies add up to exactly the spatial
H₀¹ norm for every spatial mesh, irrespective of neighbor sizes. -/
theorem OneDimForestMesh.sum_searchGradientRestriction_sq_internal
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    (M : OneDimForestMesh domain roots) (w : SpatialH10 n₁ Ω) :
    (∑ c : M.cells.toFinset, ‖oneDimSearchGradientRestrictionInternal M ⟨c.val,List.mem_toFinset.mp c.property⟩ w‖^2) = ‖w‖^2 := by
  classical
  let G : Lp (EuclideanSpace ℝ (Fin 1)) 2 (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := SpatialH10.gradient n₁ Ω w
  calc
    _ = ∑ c : M.cells.toFinset, ∫ y in c.val.oneDimClosedCell, ((G y) 0)^2 := by
      apply Finset.sum_congr rfl
      intro c _
      let v := (⟨c.val,List.mem_toFinset.mp c.property⟩ : {s // s∈M.cells})
      rw [oneDimSearchGradientRestriction_apply_internal]
      let g := oneDimFECellGradientCoordinateInternal domain roots M w v
      change ‖g‖^2=_
      rw [← real_inner_self_eq_norm_sq g,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [oneDimFECellGradientCoordinateInternal_ae domain roots M w v] with y hy
      change inner ℝ (g y) (g y)=_
      rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,show g y=_ from hy,oneDimH10GradientCoordinatePointwise_eq]
    _ = _ := M.sum_cell_weak_gradient_sq_internal w

variable {T : {t : ℝ // 0<t}}
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- Untruncated physical search error of a global field and load on
one comparison prism. The two space–time meshes need not be nested. -/
noncomputable def oneDimSearchPrismComparisonEnergyInternal (x : Lp (SpatialH10 n₁ Ω) 2 μT)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (s : Q.PrismTag) : ℝ :=
  let c := Q.cellAtPrismTagInternal s
  let G := oneDimSearchGradientRestrictionInternal (Q.spatial s.1) c
  let R := oneDimCellL2RestrictionInternal (Q.spatial s.1) c
  let D := c.val.searchCellProjectorInternal p.val true
  let A := c.val.searchCellProjectorInternal p.val false
  let h := (volume c.val.oneDimClosedCell).toReal
  ∫ t in Q.time.slab s.1, ‖G (x t)-D (G (x t))‖^2+h^2*‖R (f t)-A (R (f t))‖^2

/-- When a comparison slab coincides with a leaf of the fine time
partition, its physical comparison integral is exactly the implemented
untruncated fine-leaf search weight on this spatial comparison cell. -/
theorem oneDimSearchPrismComparisonEnergy_eq_physicalSearchWeight_internal
    (F : OneDimSpaceTimeMesh domain roots T) (v : OneDimRadauTrialGlobalLpIntersection domain roots T F p k)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (s : Q.PrismTag) (j : Fin F.time.slabCount) (ht : Q.time.slab s.1=F.time.slab j) :
    oneDimSearchPrismComparisonEnergyInternal Q p v.val.val f s=
      (oneDimPhysicalSearchWeightInternal F p k v f j (Q.cellAtPrismTagInternal s).val : ℝ) := by
  let c := Q.cellAtPrismTagInternal s
  let M := Q.spatial s.1
  have hc := (c.val.oneDimClosedCell_subset_iff_endpoints domain).mpr (M.cell_inside c.val c.property)
  obtain ⟨hg,hf,h⟩ := oneDimPhysicalSearchWeightInternal_eq F p k v f j c.val hc
  rw [oneDimSearchCell_restriction_eq_internal M c hc] at hg hf h
  rw [h]
  unfold oneDimSearchPrismComparisonEnergyInternal
  rw [ht,← integral_const_mul,← integral_add hg (hf.const_mul ((volume c.val.oneDimClosedCell).toReal^2))]
  rfl

/-- Global form of the comparison: sum the actual projection errors on
all of Q's prisms using its genuine Galerkin trial as competitor. -/
theorem oneDimSearchMesh_galerkinComparisonEnergy_internal
    (u : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k)
    (x : Lp (SpatialH10 n₁ Ω) 2 μT) (f : Lp (SpatialL2 n₁ Ω) 2 μT) :
    (∑ s : Q.PrismTag, oneDimSearchPrismComparisonEnergyInternal Q p x f s) ≤
      ‖x-u.val.val‖^2 + ∑ s : Q.PrismTag, oneDimPrismWeightedResidualSqInternal Q p k u f s := by
  classical
  let d (t : ℝ) := x t-u.val.val t
  let D (i : Fin Q.time.slabCount) (c : {S // S∈(Q.spatial i).cells}) (t : ℝ) :=
    oneDimSearchGradientRestrictionInternal (Q.spatial i) c (d t)
  have hμ (i : Fin Q.time.slabCount) : volume.restrict (Q.time.slab i)≤μT := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i]
    exact heatTimeSlabMeasure_le_global_internal T Q.time i
  have hmem (i : Fin Q.time.slabCount) (c : {S // S∈(Q.spatial i).cells}) :
      IntegrableOn (fun t => ‖D i c t‖^2) (Q.time.slab i) :=
    ((oneDimSearchGradientRestrictionInternal (Q.spatial i) c).comp_memLp'
      (((Lp.memLp x).sub (Lp.memLp u.val.val)).mono_measure (hμ i))).integrable_norm_pow (p:=2) (by decide)
  let J (i : Fin Q.time.slabCount) (c : {S // S∈(Q.spatial i).cells}) := ∫ t in Q.time.slab i, ‖D i c t‖^2
  have hs (i : Fin Q.time.slabCount) :
      (∑ c : (Q.spatial i).cells.toFinset, J i ⟨c.val,List.mem_toFinset.mp c.property⟩) = ∫ t in Q.time.slab i, ‖d t‖^2 := by
    dsimp only [J]
    let v (c : (Q.spatial i).cells.toFinset) := (⟨c.val,List.mem_toFinset.mp c.property⟩ : {S // S∈(Q.spatial i).cells})
    rw [← integral_finsetSum (μ:=volume.restrict (Q.time.slab i)) (f:=fun (c : (Q.spatial i).cells.toFinset) t => ‖D i (v c) t‖^2)
      Finset.univ (fun c _ => hmem i (v c))]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (Q.spatial i).sum_searchGradientRestriction_sq_internal (d t))
  have htotal : (∑ s : Q.PrismTag, J s.1 (Q.cellAtPrismTagInternal s))=‖x-u.val.val‖^2 := by
    rw [Q.sum_prismTags_eq_cellSum_internal J]
    simp_rw [hs]
    have hd (i : Fin Q.time.slabCount) : ⇑(x-u.val.val) =ᵐ[volume.restrict (Q.time.slab i)] d :=
      (Lp.coeFn_sub x u.val.val).filter_mono (ae_mono (hμ i))
    have h := Q.time.sum_slab_energy_of_ae_internal (x-u.val.val) (fun _ => d) hd
    apply Eq.trans _ h
    apply Finset.sum_congr rfl
    intro i _
    exact (intervalIntegral.integral_of_le (f:=fun t => ‖d t‖^2) (Q.time.cut_strictMono i.castSucc_lt_succ).le).symm
  rw [← htotal,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro s _
  have h := oneDimSearchPrism_galerkinComparison_integral_internal Q p k u s.1 (Q.cellAtPrismTagInternal s) x f
  simpa only [oneDimSearchPrismComparisonEnergyInternal,oneDimPrismWeightedResidualSqInternal,SpatialInterval.oneDimClosedCell_volume_toReal,J,D,d] using h

/-- On the selected solutions of two eligible comparison meshes the sum of
both untruncated projection errors on Q is bounded by the two measured
estimators. The constant is chosen before meshes and data. -/
theorem oneDimUniformCited_searchMeshComparison_internal
    (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) (hQ : Q.IsAdmissible Cg Cr)
    (hr : OneDimUniformCitedReliabilityInternal p k) :
    ∃ C : {a : ℝ // 0<a}, ∀ (Cstb : {c : ℝ // 0<c})
      (F M : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr Q),
      OneDimUniformCitedUsedProjectorsInternal p Cstb F.val →
      OneDimUniformCitedUsedProjectorsInternal p Cstb M.val →
      ∀ (u₀ : SpatialH10 n₁ Ω) (_h₀ : u₀∈oneDimConformingFESpace domain roots p (Q.spatial ⟨0,Q.time.slabCount_pos⟩))
        (f : Lp (SpatialL2 n₁ Ω) 2 μT) (hf : OneDimModelLoadHasInitialH1Internal domain roots T Q f),
        let s (N : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr Q) :=
          oneDimRadauSolution domain roots T p k Cg Cr Q hQ N f u₀.value.val
        let η (N : OneDimAdmissibleComparisonMesh domain roots T k Cg Cr Q) :=
          oneDimRadauModelEstimatorInternal domain roots T p k Cg Cr Q hQ N f u₀.value.val hf
        (∑ q : M.val.PrismTag, oneDimSearchPrismComparisonEnergyInternal M.val p (s F).val.val f q) ≤
          C.val*(η F+η M)^2 := by
  obtain ⟨C,hC⟩ := oneDimUniformCited_priceComparisonResidual_internal Q p k Cg Cr hQ hr
  refine ⟨C,?_⟩
  intro Cstb F M hF hM u₀ h₀ f hf s η
  exact (oneDimSearchMesh_galerkinComparisonEnergy_internal M.val p k (s M) (s F).val.val f).trans
    (hC Cstb F M hF hM u₀ h₀ f hf)

end SpaceTimeOptimality.Optimality
