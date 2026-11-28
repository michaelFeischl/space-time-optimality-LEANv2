module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimShiftedAlternateGalerkinEquationInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadOscillationRefinementInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatOverlayTemporalProjectionPairingInternal

/-! One common full dual-valued load before time projection. Its correction
is fixed by the initial mesh; each refined solver load is its actual
orthogonal time projection on the refined slabs. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "μ" => volume.restrict (Ioo 0 T.val)
local notation "V" => SpatialH10 n₁ Ω
local notation "D" => SpatialH10Dual n₁ Ω


/-- On the initial mesh fix the global function (∂t+A)w represented by the
true derivative and weak elliptic form of the common lift. -/
theorem oneDimCommonLiftDual_existsUnique_internal
    (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩)) :
    ∃! d : Lp D 2 μ, ∀ i, ⇑d =ᵐ[volume.restrict (P.time.slab i)] fun t =>
      PolynomialModule.eval t (oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ P .refl i) := by
  let W := oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ P .refl
  let h (i : Fin P.time.slabCount) := heatPolynomialModule_eval_memLp_Ioc_internal (W i) _ _ (P.time.cut_strictMono i.castSucc_lt_succ)
  obtain ⟨d,hd,hu⟩ := heatTimeLp_actualSlab_restrictions_existsUnique_internal T P.time (fun i => (h i).toLp (fun t => PolynomialModule.eval t (W i)))
  exact ⟨d,fun i => (MemLp.toLp_eq_toLp_iff ..).mp (hd i),fun y hy => hu y (fun i => (MemLp.toLp_eq_toLp_iff ..).mpr (hy i))⟩

/-- The same class equals the local correction on the open interval of
every reachable refined slab, including slabs strictly inside the first. -/
theorem oneDimCommonLiftDual_on_refinement_internal
    (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩)) (Q : OneDimSpaceTimeMesh domain roots T)
    (hQ : P.Reachable k Q) (j : Fin Q.time.slabCount) :
    let d := (oneDimCommonLiftDual_existsUnique_internal P p k u₀ h₀).choose
    ⇑d =ᵐ[volume.restrict (Ioo (Q.time.cut j.castSucc) (Q.time.cut j.succ))]
      (oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ j) := by
  intro d
  obtain ⟨i,hij,_⟩ := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k P Q hQ).2 j
  let ends := (Ioc_subset_Ioc_iff (Q.time.cut_strictMono j.castSucc_lt_succ)).mp hij
  let W := oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ P .refl i
  have h := (oneDimCommonLiftDual_existsUnique_internal P p k u₀ h₀).choose_spec.1 i
  rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T P.time i] at h
  have hc := oneDimFirstSlabLiftingFunctionalLpInternal_ae P p k u₀ h₀ P .refl i
  have hco := (h.trans hc.symm).filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo ends.2 ends.1)))
  have he := oneDimFirstSlabLiftingFunctional_restrict_internal P p k u₀ h₀ P .refl Q hQ i j hij
  have hf := heatSubintervalL2RestrictInternal_ae ends.2 ends.1 W
  rw [show heatSubintervalL2RestrictInternal ends.2 ends.1 W = _ from he] at hf
  exact hco.trans hf.symm

/-- The unprojected shifted load has no level index. -/
noncomputable def oneDimCommonShiftedLoadInternal
    (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩)) (f : Lp (SpatialL2 n₁ Ω) 2 μ) : Lp D 2 μ :=
  (spatialGelfandPivotCLMInternal n₁ Ω).compLp f - (oneDimCommonLiftDual_existsUnique_internal P p k u₀ h₀).choose

/-- Restricting the common data really subtracts the physical lift functional
on this slab, including when the initial slab has been subdivided. -/
theorem oneDimCommonShiftedLoad_restrict_internal
    (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (Q : OneDimSpaceTimeMesh domain roots T) (hQ : P.Reachable k Q) (f : Lp (SpatialL2 n₁ Ω) 2 μ)
    (i : Fin Q.time.slabCount) :
    Q.time.overlayOpenRestrictInternal i (oneDimCommonShiftedLoadInternal P p k u₀ h₀ f) =
      (spatialGelfandPivotCLMInternal n₁ Ω).compLp (heatRestrictLoadToSlab n₁ Ω T Q.time f i) -
        oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ i := by
  let J := spatialGelfandPivotCLMInternal n₁ Ω
  let W := (oneDimCommonLiftDual_existsUnique_internal P p k u₀ h₀).choose
  let w := oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ i
  let f₀ := heatRestrictLoadToSlab n₁ Ω T Q.time f i
  let M := ae_mono (heatTimeSlabMeasure_le_global_internal T Q.time i)
  apply Lp.ext
  filter_upwards [MemLp.coeFn_toLp ((Lp.memLp (J.compLp f-W)).mono_measure (heatTimeSlabMeasure_le_global_internal T Q.time i)),
    M (Lp.coeFn_sub (J.compLp f) W),M (J.coeFn_compLp f),oneDimCommonLiftDual_on_refinement_internal P p k u₀ h₀ Q hQ i,
    Lp.coeFn_sub (J.compLp f₀) w,J.coeFn_compLp f₀,heatRestrictLoadToSlab_ae n₁ Ω T Q.time f i] with t h1 h2 h3 h4 h5 h6 h7
  exact h1.trans (h2.trans ((congrArg₂ (·-·) (h3.trans ((congrArg J h7.symm).trans h6.symm)) h4).trans h5.symm))

/-- For every level, the full global dual load appearing in its conforming heat
equation is precisely the degree-k time projection of the same shifted forcing. -/
theorem oneDimShiftedProjectedDualLoad_eq_projection_internal
    (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (Q : OneDimSpaceTimeMesh domain roots T) (hQ : P.Reachable k Q) (f : Lp (SpatialL2 n₁ Ω) 2 μ)
    (i : Fin Q.time.slabCount) :
    letI := spatialH10DualRieszInnerInternal n₁ Ω
    letI : CompleteSpace D := by unfold SpatialH10Dual; infer_instance
    let π := heatHilbertSlabPolynomialProjection_internal (E:=D) k.val _ _ (Q.time.cut_strictMono i.castSucc_lt_succ)
    let d := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ Q hQ f).choose
    Q.time.overlayOpenRestrictInternal i d =
      π (Q.time.overlayOpenRestrictInternal i (oneDimCommonShiftedLoadInternal P p k u₀ h₀ f)) := by
  let := spatialH10DualRieszInnerInternal n₁ Ω
  let : CompleteSpace D := by unfold SpatialH10Dual; infer_instance
  intro π d
  rw [oneDimCommonShiftedLoad_restrict_internal P p k u₀ h₀ Q hQ f i]
  have hd := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ Q hQ f).choose_spec.1 i
  rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T Q.time i] at hd
  apply Lp.ext
  exact (MemLp.coeFn_toLp ((Lp.memLp d).mono_measure (heatTimeSlabMeasure_le_global_internal T Q.time i))).trans
    (hd.trans (oneDimFirstSlabShiftedLoadPolynomial_projection_internal P p k u₀ h₀ Q hQ f i).2.symm)

end SpaceTimeOptimality.Optimality
