module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimPhysicalSearchWeightRefinementInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchMeshGalerkinEnergyInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchForestWeightMonotonicityInternal

/-! The physical, pointwise search-error density of a cell or forest.
Integrating it gives the untruncated spatial price on any time region. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain

/-- The two actual spatial orthogonal-projection errors in one physical
cell. All forest leaves are contained in the domain. -/
noncomputable def oneDimSearchCellDensityInternal (domain : SpatialInterval) (p : {q : ℕ // 1≤q})
    (g f : SpatialL2 n₁ domain.openDomain) (c : SpatialInterval) : ℝ := by
  classical
  exact if h : c.oneDimClosedCell⊆domain.oneDimClosedCell then
    let R := domain.searchCellRestrictionInternal c h
    ‖R g-c.searchCellProjectorInternal p.val true (R g)‖^2+
      (volume c.oneDimClosedCell).toReal^2*‖R f-c.searchCellProjectorInternal p.val false (R f)‖^2 else 0

theorem oneDimSearchCellDensity_nonneg_internal (p : {q : ℕ // 1≤q}) (g f : SpatialL2 n₁ Ω) (c : SpatialInterval) :
    0≤oneDimSearchCellDensityInternal domain p g f c := by
  unfold oneDimSearchCellDensityInternal
  split
  · exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
  · exact le_rfl

/-- Spatial refinement decreases the literal physical density at each
time before any time partition or finite search truncation is used. -/
theorem oneDimSearchCellDensity_midpoint_internal (p : {q : ℕ // 1≤q}) (g f : SpatialL2 n₁ Ω) (s : SpatialInterval)
    (hs : s.oneDimClosedCell⊆domain.oneDimClosedCell) :
    let w := oneDimSearchCellDensityInternal domain p g f
    w (s.midpointChild false)+w (s.midpointChild true)≤w s := by
  classical
  intro w
  let c := s.midpointChild
  have hc b : (c b).oneDimClosedCell⊆domain.oneDimClosedCell := (s.midpointChild_closed_subset_internal b).trans hs
  let E (a : SpatialInterval) (ha : a.oneDimClosedCell⊆domain.oneDimClosedCell) (d : Bool) (z : SpatialL2 n₁ Ω) :=
    let r := domain.searchCellRestrictionInternal a ha z
    ‖r-a.searchCellProjectorInternal p.val d r‖^2
  have hsub (d) (z) : E (c false) (hc false) d z+E (c true) (hc true) d z≤E s hs d z := by
    have hres b : oneDimSubcellL2RestrictionInternal s (c b) (s.midpointChild_closed_subset_internal b)
        (domain.searchCellRestrictionInternal s hs z)=domain.searchCellRestrictionInternal (c b) (hc b) z := by
      apply Lp.ext
      exact ((oneDimSubcellL2RestrictionInternal_ae ..).trans
        ((domain.searchCellRestrictionInternal_ae s hs z).filter_mono
          (ae_mono (Measure.restrict_mono_set volume (s.midpointChild_closed_subset_internal b))))).trans
        (domain.searchCellRestrictionInternal_ae (c b) (hc b) z).symm
    simpa only [E,← hres] using s.searchCellProjector_midpoint_error_internal p.val d (domain.searchCellRestrictionInternal s hs z)
  let H (a : SpatialInterval) := (volume a.oneDimClosedCell).toReal^2
  have hH b : H (c b)≤H s := by
    simp only [H,c,SpatialInterval.oneDimClosedCell_volume_toReal,s.midpointChild_length]
    nlinarith only [sq_nonneg (s.right-s.left)]
  have hf' := mul_le_mul_of_nonneg_left (hsub false f) (sq_nonneg (volume s.oneDimClosedCell).toReal)
  change H s*(_+_)≤H s*_ at hf'
  rw [mul_add] at hf'
  have eqn (a ha) : w a=E a ha true g+H a*E a ha false f := dif_pos ha
  rw [eqn _ (hc false),eqn _ (hc true),eqn _ hs]
  linarith only [hsub true g,hf',mul_le_mul_of_nonneg_right (hH false) (sq_nonneg _ : 0≤E (c false) (hc false) false f),
    mul_le_mul_of_nonneg_right (hH true) (sq_nonneg _ : 0≤E (c true) (hc true) false f)]

/-- Sum of the two physical projection errors on the spatial cells of M. -/
noncomputable def oneDimSearchForestDensityInternal (p : {q : ℕ // 1≤q})
    (g f : SpatialL2 n₁ Ω) (M : OneDimForestMesh domain roots) : ℝ := by
  classical
  exact ∑ c∈M.cells.toFinset,oneDimSearchCellDensityInternal domain p g f c

theorem oneDimSearchForestDensity_mono_internal (p : {q : ℕ // 1≤q}) (g f : SpatialL2 n₁ Ω)
    {M N : OneDimForestMesh domain roots} (href : M.Refines N) :
    oneDimSearchForestDensityInternal p g f N≤oneDimSearchForestDensityInternal p g f M :=
  OneDimForestMesh.searchWeight_sum_mono_internal href _ (oneDimSearchCellDensity_midpoint_internal p g f)

variable {T : {t : ℝ // 0<t}} [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- The actual scalar gradient coordinate of a global V field, on the
global physical spatial L² domain used by all cell projections. -/
noncomputable def oneDimSearchGlobalGradientInternal :
    SpatialH10 n₁ Ω →L[ℝ] SpatialL2 n₁ Ω :=
  let C := PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 1 => ℝ) 0
  (C.compLpL 2 _).comp (oneDimGradientCLM_internal domain)

/-- Every cell of the forest has integrable physical density over the
whole time cylinder and on each measurable subregion. -/
theorem oneDimSearchCellDensity_integrable_internal (p : {q : ℕ // 1≤q}) (x : Lp (SpatialH10 n₁ Ω) 2 μT)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (c : SpatialInterval) :
    Integrable (fun t => oneDimSearchCellDensityInternal domain p (oneDimSearchGlobalGradientInternal (x t)) (f t) c) μT := by
  classical
  by_cases hc : c.oneDimClosedCell⊆domain.oneDimClosedCell
  · let R := domain.searchCellRestrictionInternal c hc
    let G := R.comp (oneDimSearchGlobalGradientInternal (domain:=domain))
    have hg := G.comp_memLp x
    have hf := R.comp_memLp f
    have hgrad := (hg.sub ((c.searchCellProjectorInternal p.val true).comp_memLp' hg)).integrable_norm_pow (p:=2) (by decide)
    have hload := (hf.sub ((c.searchCellProjectorInternal p.val false).comp_memLp' hf)).integrable_norm_pow (p:=2) (by decide)
    apply (hgrad.add (hload.const_mul ((volume c.oneDimClosedCell).toReal^2))).congr
    apply Filter.Eventually.of_forall
    intro t
    simp only [oneDimSearchCellDensityInternal,dite_eq_left hc,Pi.add_apply,Pi.sub_apply,Function.comp_apply,G,ContinuousLinearMap.comp_apply,R]
  · simp only [oneDimSearchCellDensityInternal,dif_neg hc]
    exact integrable_zero _ _ _

theorem oneDimSearchForestDensity_integrable_internal (p : {q : ℕ // 1≤q}) (x : Lp (SpatialH10 n₁ Ω) 2 μT)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) (M : OneDimForestMesh domain roots) :
    Integrable (fun t => oneDimSearchForestDensityInternal p (oneDimSearchGlobalGradientInternal (x t)) (f t) M) μT := by
  classical
  exact integrable_finsetSum _ (fun c _ => oneDimSearchCellDensity_integrable_internal p x f c)

end SpaceTimeOptimality.Optimality
