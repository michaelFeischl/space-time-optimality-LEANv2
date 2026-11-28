module

public import SpaceTimeOptimality.Optimality.Analytic.HeatNestedProjectedLoadEndpointInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimCommonShiftedDualLoadInternal

/-! The change in the projected full dual load is bounded by the ordinary
unshifted data approximation on the starting mesh. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}}

theorem TimePartition.overlayOpenRestrict_sub_internal {E : Type*} [NormedAddCommGroup E] (P : TimePartition T)
    (i : Fin P.slabCount) (x y : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    P.overlayOpenRestrictInternal i (x-y)=P.overlayOpenRestrictInternal i x-P.overlayOpenRestrictInternal i y := by
  let R := P.overlayOpenRestrictInternal (E:=E) i
  have h (s : Lp E 2 (volume.restrict (Ioo 0 T.val))) : ⇑(R s)=ᵐ[_] s :=
    MemLp.coeFn_toLp ((Lp.memLp s).mono_measure (heatTimeSlabMeasure_le_global_internal T P i))
  apply Lp.ext
  filter_upwards [h (x-y),ae_mono (heatTimeSlabMeasure_le_global_internal T P i) (Lp.coeFn_sub x y),
    Lp.coeFn_sub (R x) (R y),h x,h y] with t hd hg hs hx hy
  exact hd.trans (hg.trans ((congrArg₂ (·-·) hx.symm hy.symm).trans hs.symm))

theorem TimePartition.norm_sq_sum_open_restrictions_internal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : TimePartition T) (g : Lp E 2 (volume.restrict (Ioo 0 T.val))) :
    ‖g‖^2=∑ i, ‖P.overlayOpenRestrictInternal i g‖^2 := by
  rw [← P.sum_slab_energy_of_ae_internal g (fun _ => g) (fun _ => Filter.EventuallyEq.rfl)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,intervalIntegral.integral_of_le (P.cut_strictMono i.castSucc_lt_succ).le,integral_Ioc_eq_integral_Ioo]
  apply integral_congr_ae
  filter_upwards [MemLp.coeFn_toLp ((Lp.memLp g).mono_measure (heatTimeSlabMeasure_le_global_internal T P i))] with t ht
  exact (congrArg (fun a : E => ‖a‖^2) ht.symm).trans (real_inner_self_eq_norm_sq _).symm

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}}
    (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- The common lift has no contribution to the data estimate. The endpoint
change is controlled on the starting slabs by the full-dual degree-k time
projection error of the original unshifted physical forcing. -/
theorem oneDimProjectedData_endpoint_sq_le_internal
    (u₀ : SpatialH10 n₁ Ω) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (Q U : OneDimSpaceTimeMesh domain roots T) (hQ : P.Reachable k Q) (hU : Q.Reachable k U)
    (f : Lp (SpatialL2 n₁ Ω) 2 μT) :
    letI := spatialH10DualRieszInnerInternal n₁ Ω
    letI : CompleteSpace (SpatialH10Dual n₁ Ω) := by unfold SpatialH10Dual; infer_instance
    let d A h := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ A h f).choose
    let f₀ i := (spatialGelfandPivotCLMInternal n₁ Ω).compLp (heatRestrictLoadToSlab n₁ Ω T Q.time f i)
    let π i := heatHilbertSlabPolynomialProjection_internal (E:=SpatialH10Dual n₁ Ω) k.val _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
    ‖d U (hQ.trans hU)-d Q hQ‖^2 ≤ ∑ i, ‖f₀ i-π i (f₀ i)‖^2 := by
  let := spatialH10DualRieszInnerInternal n₁ Ω
  let : CompleteSpace (SpatialH10Dual n₁ Ω) := by unfold SpatialH10Dual; infer_instance
  intro d f₀ π
  let g := oneDimCommonShiftedLoadInternal P p k u₀ h₀ f
  have h := Q.time.projectedLoad_endpoint_distance_internal U.time k.val (fun l => by
    obtain ⟨i,hi,_⟩ := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k Q U hU).2 l
    exact ⟨i,hi⟩) (d Q hQ) (d U (hQ.trans hU)) g
    (oneDimShiftedProjectedDualLoad_eq_projection_internal P p k u₀ h₀ Q hQ f)
    (oneDimShiftedProjectedDualLoad_eq_projection_internal P p k u₀ h₀ U (hQ.trans hU) f)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans_eq
  rw [Q.time.norm_sq_sum_open_restrictions_internal]
  apply Finset.sum_congr rfl
  intro i _
  let w := oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ i
  have hw : π i w=w := oneDimFirstSlabLiftingFunctional_projected_internal P p k u₀ h₀ Q hQ i
  have hlocal := oneDimCommonShiftedLoad_restrict_internal P p k u₀ h₀ Q hQ f i
  have hd := oneDimShiftedProjectedDualLoad_eq_projection_internal P p k u₀ h₀ Q hQ f i
  apply congrArg (fun z => ‖z‖^2)
  rw [Q.time.overlayOpenRestrict_sub_internal]
  change Q.time.overlayOpenRestrictInternal i g=f₀ i-w at hlocal
  change Q.time.overlayOpenRestrictInternal i (d Q hQ)=π i (Q.time.overlayOpenRestrictInternal i g) at hd
  rw [hd,hlocal,map_sub,hw]
  abel

end SpaceTimeOptimality.Optimality
