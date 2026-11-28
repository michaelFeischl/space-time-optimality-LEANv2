module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10NodalResidualDualInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauCollocationPropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialEndpointFEMeetInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRightRadauPhysicalNodePropertiesInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10NormInstances

/-! The interval Galerkin residual bound on each selected physical Radau
node, with the right-endpoint mesh prescribed by the actual solver. -/

public section

open Set MeasureTheory Polynomial Classical
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {D : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    [Fact (Bornology.IsBounded (D.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "V" => SpatialH10 n₁ D.openDomain
local notation "H" => SpatialL2 n₁ D.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- The bound uses the actual projected load and polynomial time derivative
even when the spatial comparator is ungraded. Both the trial membership in
the correct nodal forest and its equation are derived from the selected solve. -/
theorem oneDimRadauCollocation_nodalResidualReliability_internal
    (Q : OneDimSpaceTimeMesh D roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (f : Lp H 2 μT) (x : H) (u : OneDimRadauTrialGlobalLpIntersection D roots T Q p k)
    (hu : oneDimRadauCollocationEquation D roots T Q p k f x u) (i : Fin Q.time.slabCount)
    (j : Fin (k.val-2+2)) :
    let P := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal D roots T Q p k u i).choose
    let M := if j=Fin.last (k.val-2+1) then Q.reducedSpatial i else Q.spatial i
    let t := Q.time.rightRadauNode i (k.val-2) j
    let W := PolynomialModule.eval t P
    let load := heatTemporalProjectLoadOnSlab n₁ D.openDomain T Q.time k.val f i
    let g : H := PolynomialModule.eval t load.val-(PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal P)).value.val
    ∃ hW : W∈oneDimConformingFESpace D roots p M,
      let q := fun c : M.cells.toFinset => (oneDimFECellPolynomial D roots p M W hW ⟨c.val,List.mem_toFinset.mp c.property⟩).val
      ∀ v : V,|⟪g,v.value.val⟫_ℝ-⟪W,v⟫_ℝ|≤
        2*Real.sqrt (∑ c : M.cells.toFinset,(c.val.right-c.val.left)^2*
          ∫ y in Ioo c.val.left c.val.right,((D.coordinatePullbackInternal g y:ℝ)+(q c).derivative.derivative.eval y)^2)*‖v‖ := by
  intro P M t W load g
  obtain ⟨hdeg,hFE,htrace⟩ := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal D roots T Q p k u i).choose_spec.1
  obtain ⟨early,last⟩ := hu.2 i P hdeg hFE htrace
  have hW : W∈oneDimConformingFESpace D roots p M := by
    by_cases h : j=Fin.last (k.val-2+1)
    · obtain ⟨v,⟨hv,hr⟩,_⟩ := oneDimRadauTrial_continuousRepresentative_endpointFE_existsUnique_internal D roots T Q p k u
      rw [(oneDimRadauTrialContinuousRepresentative_iff D roots T Q p k u v).mpr hv] at hr
      have endpt := hr i
      rw [htrace _ ⟨(Q.time.cut_strictMono i.castSucc_lt_succ).le,le_rfl⟩] at endpt
      simpa only [W,t,M,h,if_pos,Q.time.rightRadauNode_last] using endpt
    · simpa only [W,t,M,if_neg h] using hFE _ (Q.time.rightRadauNode_mem_slab i (k.val-2) j)
  let K := D.coordinatePullbackInternal (E:=ℝ)
  have isom (v : V) : ⟪K g,D.h10CoordinateValueInternal v⟫_ℝ=⟪g,v.value.val⟫_ℝ :=
    K.inner_map_map g v.value.val
  have galerkin (v : V) (hv : v∈oneDimConformingFESpace D roots p M) : ⟪K g,D.h10CoordinateValueInternal v⟫_ℝ=⟪W,v⟫_ℝ := by
    rw [isom,spatialH10_inner_eq_gradientInner,← oneDimRadauCollocationEquation_gradient_pairing_internal]
    dsimp only [g,W,t,load]
    rw [inner_sub_left,← oneDimRadauCollocationEquation_fderiv_apply_one_internal]
    by_cases h : j=Fin.last (k.val-2+1)
    · rw [h,Q.time.rightRadauNode_last]
      have hm : v∈oneDimConformingFESpace D roots p (Q.reducedSpatial i) := by simpa only [M,if_pos h] using hv
      linarith only [last v hm]
    · have hm : v∈oneDimConformingFESpace D roots p (Q.spatial i) := by simpa only [M,if_neg h] using hv
      linarith only [early j h v hm]
  refine ⟨hW,?_⟩
  intro q v
  rw [← isom]
  exact M.nodalGalerkinResidual_dualBound_internal p W hW (K g) galerkin v

end SpaceTimeOptimality.Optimality
