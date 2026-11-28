module

public import SpaceTimeOptimality.Optimality.Analytic.HeatOverlayPolynomialLoadSpaceInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatOverlayLoadRieszInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimShiftedAlternateGalerkinEquationInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauAdjointNestingInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimQuasiOrthogonalityOverlayInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFEStageDimensionInternal

/-! The discrete elliptic inverse of the actual shifted load on the common
spatial overlay belongs to the source auxiliary data space and preserves
all alternate test pairings. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
  (Q F : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  [Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))]

local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {d : ℕ // 0<d})
local notation "Ω" => domain.openDomain
local notation "V" => SpatialH10 n₁ Ω
local notation "S" => oneDimConformingFESpaceSubmodule domain roots p F.quasiOrthogonalityOverlayInternal
local notation "μT" => volume.restrict (Ioo 0 T.val)

/-- Alternating the ordinary time test creates no new spatial direction.
All actual tests up to the terminal mesh lie pointwise in its spatial overlay. -/
theorem oneDimAlternateTest_ae_mem_overlay_internal (hF : Q.Reachable k F)
    (v : Q.radauAdjointTestSpaceInternal p k) : ∀ᵐ t ∂μT, v.val t∈S := by
  have localmem (i : Fin Q.time.slabCount) : ∀ᵐ t ∂volume.restrict (Q.time.slab i), v.val t∈S := by
    obtain ⟨ψ,hψ,hv⟩ := v.property i
    filter_upwards [hv] with t ht
    rw [ht]
    apply Q.time.radauAdjointLocal_mem_submodule_internal i (k.val-2) ψ S _ t
    intro s hs
    apply (Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) _).mpr
    apply (OneDimSpaceTimeMesh.fe_subset_quasiOrthogonalityOverlay_internal k p Q F hF i).1
    exact (Set.ext_iff.mp (oneDimConformingFESpaceSubmodule_coe domain roots p _) _).mp (hψ.2.1 s hs)
  have h := (ae_restrict_iUnion_iff (μ:=volume) Q.time.slab (fun t => v.val t∈S)).mpr localmem
  rwa [Q.time.iUnion_slab_eq_Ioc,← restrict_Ioo_eq_restrict_Ioc] at h

/-- Localizing any global full dual load by the overlay elliptic inverse
preserves its global RHS on every alternate test in the phase. -/
theorem oneDimRestrictedOverlayLoad_pair_internal (hF : Q.Reachable k F)
    (d : Lp (SpatialH10Dual n₁ Ω) 2 μT) (v : Q.radauAdjointTestSpaceInternal p k) :
    letI : FiniteDimensional ℝ S := oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
    inner ℝ ((heatOverlayLoadRieszInternal S).compLp d) v.val=heatTimeDualPairingInternal n₁ Ω T d v.val := by
  letI : FiniteDimensional ℝ S := oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
  rw [L2.inner_def,heatTimeDualPairingInternal_eq_integral n₁ Ω T d v.val]
  apply integral_congr_ae
  filter_upwards [(heatOverlayLoadRieszInternal S).coeFn_compLp d,oneDimAlternateTest_ae_mem_overlay_internal Q F p k hF v] with t hr ht
  exact (congrArg (fun a : V => inner ℝ a (v.val t)) hr).trans ((heatOverlayLoadRiesz_pair_internal S (d t) (v.val t) ht).trans (heatTimeDualPairingIntegrandInternal_apply n₁ Ω T d v.val t).symm)

/-- The restricted actual data is an element of the prescribed finite
degree-k time-polynomial space with coefficients in the common overlay. -/
theorem oneDimShiftedRestrictedOverlayLoad_mem_internal
    (P : OneDimSpaceTimeMesh domain roots T) (u₀ : V)
    (h₀ : u₀∈oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
    (hQ : P.Reachable k Q) (f : Lp (SpatialL2 n₁ Ω) 2 μT) :
    letI : FiniteDimensional ℝ S := oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
    let d := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ Q hQ f).choose
    (heatOverlayLoadRieszInternal S).compLp d ∈ Q.time.overlayPolynomialLoadSpaceInternal k.val S := by
  letI : FiniteDimensional ℝ S := oneDimConformingFESpaceSubmodule_finiteDimensional domain roots p _
  intro d
  let R : SpatialH10Dual n₁ Ω →L[ℝ] V := heatOverlayLoadRieszInternal S
  apply (Q.time.overlayPolynomialLoadSpace_mem_iff_internal k.val S _).mpr
  intro i
  let D := oneDimFirstSlabShiftedLoadPolynomialInternal P p k u₀ h₀ Q hQ f i
  let c (n : Fin (k.val+1)) := D.coeff n.val
  have hpoly : heatTemporalPolynomial_ofCoeffs k.val c = D := by
    apply PolynomialModule.ext
    ext m
    change (heatTemporalPolynomial_ofCoeffs k.val c).coeff m = D.coeff m
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    by_cases h : m<k.val+1
    · simp only [h, ↓reduceDIte]; rfl
    · simp only [h, ↓reduceDIte]
      exact ((oneDimFirstSlabShiftedLoadPolynomial_projection_internal P p k u₀ h₀ Q hQ f i).1 m (by omega)).symm
  refine ⟨fun n => ⟨R (c n),heatOverlayLoadRiesz_mem_internal S _⟩,?_⟩
  have hD := (oneDimShiftedProjectedDualLoad_existsUnique_internal P p k u₀ h₀ Q hQ f).choose_spec.1 i
  filter_upwards [ae_mono (Q.time.radauAdjoint_slab_measure_le_global_internal i) (R.coeFn_compLp d),hD] with t ht hs
  change R.compLp d t = ∑ n : Fin (k.val+1), t^n.val • R (c n)
  change d t=PolynomialModule.eval t D at hs
  refine ht.trans ((congrArg R hs).trans ?_)
  refine (congrArg R ((congrArg (PolynomialModule.eval t) hpoly.symm).trans (heatTemporalPolynomial_ofCoeffs_eval k.val c t))).trans ?_
  exact (map_sum R (fun n : Fin (k.val+1) => t^n.val • c n) Finset.univ).trans
    (Finset.sum_congr rfl (fun n _ => R.map_smul _ _))

end SpaceTimeOptimality.Optimality
