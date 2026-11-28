module

public import SpaceTimeOptimality.Optimality.Analytic.HeatEndpointComplementProjection
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule

/-! Restriction to the rightmost time descendant preserves the vanishing
right endpoint of every admissible test polynomial. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable {Z : Type*} [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]

/-- Restriction of a time Bochner L² class to a physical half-open child. -/
noncomputable def heatIocL2RestrictionInternal {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b) :
    Lp Z 2 (volume.restrict (Ioc a b)) →L[ℝ] Lp Z 2 (volume.restrict (Ioc c d)) := by
  let μ := volume.restrict (Ioc a b)
  let ν := volume.restrict (Ioc c d)
  have hle : ν ≤ μ := Measure.restrict_mono_set volume (Ioc_subset_Ioc hac hdb)
  let r (f : Lp Z 2 μ) : Lp Z 2 ν := ((Lp.memLp f).mono_measure hle).toLp f
  have hr (f : Lp Z 2 μ) : ⇑(r f) =ᵐ[ν] f := MemLp.coeFn_toLp _
  let L : Lp Z 2 μ →ₗ[ℝ] Lp Z 2 ν := {
    toFun := r
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hr (f+g), (Lp.coeFn_add f g).filter_mono (ae_mono hle),
        Lp.coeFn_add (r f) (r g), hr f,hr g] with t h₁ h₂ h₃ h₄ h₅
      simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply]
    map_smul' := by
      intro s f
      apply Lp.ext
      filter_upwards [hr (s • f), (Lp.coeFn_smul s f).filter_mono (ae_mono hle),
        Lp.coeFn_smul s (r f),hr f] with t h₁ h₂ h₃ h₄
      simpa only [Pi.smul_apply,RingHom.id_apply] using h₁.trans
        (h₂.trans ((congrArg (s • ·) h₄.symm).trans h₃.symm)) }
  exact L.mkContinuous 1 fun f => by
    change ‖((Lp.memLp f).mono_measure hle).toLp f‖ ≤ 1 * ‖f‖
    rw [one_mul,Lp.norm_toLp,Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_mono_measure f hle)

theorem heatIocL2RestrictionInternal_ae {a b c d : ℝ} (hac : a ≤ c) (hdb : d ≤ b)
    (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    ⇑(heatIocL2RestrictionInternal hac hdb g) =ᵐ[volume.restrict (Ioc c d)] g :=
  ((Lp.memLp g).mono_measure (Measure.restrict_mono_set volume (Ioc_subset_Ioc hac hdb))).coeFn_toLp

/-- The squared-residual comparison on the final time child follows from the
stronger identity that its endpoint complement kills the restricted parent
polynomial component. Both intervals have physical right endpoint b. -/
theorem heatEndpointComplementProjection_finalChild_internal {a b c : ℝ}
    (hac : a ≤ c) (hcb : c < b) (k : ℕ) (g : Lp Z 2 (volume.restrict (Ioc a b))) :
    let R := heatIocL2RestrictionInternal (Z := Z) hac (le_refl b)
    let E := heatEndpointComplementProjection Z a b (hac.trans_lt hcb) k
    let E' := heatEndpointComplementProjection Z c b hcb k
    E' (R g) = E' (R (E g)) ∧ ‖E' (R g)‖ ≤ ‖R (E g)‖ := by
  intro R E E'
  let P := heatEndpointZeroTemporalPolynomialSubmodule Z a b (hac.trans_lt hcb) k
  let S := heatEndpointZeroTemporalPolynomialSubmodule Z c b hcb k
  let L := E'.comp R
  have hspan : P ≤ L.ker := by
    apply Submodule.span_le.mpr
    rintro _ ⟨q,hq,hzero,rfl⟩
    let v := heatPolynomialModule_evalLp_Ioc_internal a b (hac.trans_lt hcb) q
    let w := heatPolynomialModule_evalLp_Ioc_internal c b hcb q
    have hv : ⇑v =ᵐ[volume.restrict (Ioc a b)] fun t => PolynomialModule.eval t q := MemLp.coeFn_toLp _
    have hw : ⇑w =ᵐ[volume.restrict (Ioc c b)] fun t => PolynomialModule.eval t q := MemLp.coeFn_toLp _
    have hr : R v = w := Lp.ext ((heatIocL2RestrictionInternal_ae hac (le_refl b) v).trans
      ((hv.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioc_subset_Ioc hac le_rfl)))).trans hw.symm))
    change Sᗮ.starProjection (R v) = 0
    rw [hr]
    apply S.starProjection_orthogonal_apply_eq_zero
    exact Submodule.subset_span ⟨q,hq,hzero,rfl⟩
  have hpoly : g - E g ∈ P.topologicalClosure := by
    rw [← P.orthogonal_orthogonal_eq_closure]
    exact Pᗮ.sub_starProjection_mem_orthogonal g
  have hker := P.topologicalClosure_minimal hspan L.isClosed_ker hpoly
  change L (g-E g) = 0 at hker
  rw [map_sub,sub_eq_zero] at hker
  refine ⟨hker,?_⟩
  change ‖L g‖ ≤ ‖R (E g)‖
  rw [hker]
  exact Sᗮ.norm_starProjection_apply_le _

end SpaceTimeOptimality.Optimality
