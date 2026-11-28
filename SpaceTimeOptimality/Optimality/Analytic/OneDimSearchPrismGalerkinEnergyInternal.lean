module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchPrismGalerkinComparisonInternal

/-! Integrated best approximation on an actual comparison prism for the
two untruncated search errors. The field to approximate may live on an
independent time partition. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain

/-- On an actual leaf the search forest and the Galerkin discretization
restrict the very same spatial L² class. -/
theorem oneDimSearchCell_restriction_eq_internal (M : OneDimForestMesh domain roots)
    (c : {S : SpatialInterval // S∈M.cells}) (hc : c.val.oneDimClosedCell⊆domain.oneDimClosedCell) :
    domain.searchCellRestrictionInternal c.val hc=oneDimCellL2RestrictionInternal M c := by
  ext1 f
  exact Lp.ext ((domain.searchCellRestrictionInternal_ae c.val hc f).trans (oneDimCellL2RestrictionInternal_ae M c f).symm)

/-- Take the actual weak spatial derivative in the single interval
coordinate and restrict it to a physical leaf. -/
noncomputable def oneDimSearchGradientRestrictionInternal
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    (M : OneDimForestMesh domain roots) (c : {S : SpatialInterval // S∈M.cells}) :
    SpatialH10 n₁ Ω →L[ℝ] Lp ℝ 2 (volume.restrict c.val.oneDimClosedCell) :=
  let C := PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 1 => ℝ) 0
  (oneDimCellL2RestrictionInternal M c).comp ((C.compLpL 2 _).comp (oneDimGradientCLM_internal domain))

theorem oneDimSearchGradientRestriction_apply_internal
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
    (M : OneDimForestMesh domain roots) (c : {S : SpatialInterval // S∈M.cells}) (v : SpatialH10 n₁ Ω) :
    oneDimSearchGradientRestrictionInternal M c v=oneDimFECellGradientCoordinateInternal domain roots M v c := by
  let C := PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 1 => ℝ) 0
  let G := SpatialH10.gradient n₁ Ω v
  change oneDimCellL2RestrictionInternal M c (C.compLp (oneDimGradientCLM_internal domain v))=_
  rw [oneDimGradientCLM_internal_apply]
  apply Lp.ext
  filter_upwards [oneDimCellL2RestrictionInternal_ae M c (C.compLp G),
    (C.coeFn_compLp G).filter_mono (ae_mono (M.leaf_volume_restrict_le_domain c)),
    oneDimFECellGradientCoordinateInternal_ae domain roots M v c] with y ha hb hg
  rw [hg,oneDimH10GradientCoordinatePointwise_eq]
  exact ha.trans hb

variable {T : {t : ℝ // 0<t}}
  (Q : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
  (u : OneDimRadauTrialGlobalLpIntersection domain roots T Q p k) (i : Fin Q.time.slabCount)
  (c : {S : SpatialInterval // S∈(Q.spatial i).cells})

local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- The two physical projection-error integrals on one comparison prism
are bounded by the local L² gradient distance and the weighted residual
of the actual comparison Galerkin trial. The argument x can be the
selected solution on any other admissible space–time mesh. -/
theorem oneDimSearchPrism_galerkinComparison_integral_internal
    (x : Lp (SpatialH10 n₁ Ω) 2 μT) (f : Lp (SpatialL2 n₁ Ω) 2 μT) :
    let G := oneDimSearchGradientRestrictionInternal (Q.spatial i) c
    let R := oneDimCellL2RestrictionInternal (Q.spatial i) c
    let D := c.val.searchCellProjectorInternal p.val true
    let A := c.val.searchCellProjectorInternal p.val false
    let h := (volume c.val.oneDimClosedCell).toReal
    let r := oneDimRadauPrismResidualInternal domain roots T Q p k u i c f
    (∫ t in Q.time.slab i, ‖G (x t)-D (G (x t))‖^2+h^2*‖R (f t)-A (R (f t))‖^2) ≤
      (∫ t in Q.time.slab i, ‖G (x t-u.val.val t)‖^2)+h^2*‖r‖^2 := by
  intro G R D A h r
  let μ := volume.restrict (Q.time.slab i)
  have hμ : μ≤μT := by
    change volume.restrict (Q.time.slab i)≤μT
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i]
    exact heatTimeSlabMeasure_le_global_internal T Q.time i
  have hg : Integrable (fun t => ‖G (x t-u.val.val t)‖^2) μ := (G.comp_memLp' (((Lp.memLp x).sub (Lp.memLp u.val.val)).mono_measure hμ)).integrable_norm_pow (p:=2) (by decide)
  have hres : Integrable (fun t => ‖r t‖^2) μ := (Lp.memLp r).integrable_norm_pow (p:=2) (by decide)
  have hr : (∫ t, ‖r t‖^2 ∂μ)=‖r‖^2 := by
    rw [← real_inner_self_eq_norm_sq r,L2.inner_def]
    exact integral_congr_ae (Filter.Eventually.of_forall fun t => (real_inner_self_eq_norm_sq (r t)).symm)
  rw [← hr,← integral_const_mul]
  change _ ≤ (∫ t, ‖G (x t-u.val.val t)‖^2 ∂μ)+(∫ t, h^2*‖r t‖^2 ∂μ)
  rw [← integral_add hg (hres.const_mul (h^2))]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _)))
    (hg.add (hres.const_mul _))
  filter_upwards [oneDimSearchPrism_galerkinCompetitors_ae_internal Q p k u i c f] with t hcomp
  change _≤‖G (x t-u.val.val t)‖^2+h^2*‖r t‖^2
  rw [map_sub]
  have hg' := hcomp.1 (G (x t))
  rw [← oneDimSearchGradientRestriction_apply_internal] at hg'
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hg' 2)
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hcomp.2 2) (sq_nonneg _))

end SpaceTimeOptimality.Optimality
