module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLeafMeasureInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2NormedSpaceInstance

/-! Restriction of the global spatial L² class to an actual planar
physical triangle. The triangle boundary is Lebesgue null. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

@[expose] noncomputable def PlaneNVBMeshV2.cellL2RestrictionInternal
    {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (node : PlaneNVBNode r) (hnode : node ∈ M.val.leafNodes) :
    SpatialL2 ⟨2, Nat.zero_lt_succ 1⟩ Ω →L[ℝ]
      Lp ℝ 2 (volume.restrict (a.nodeTriangle node).triangle.closedInterior) := by
  let μ := volume.restrict (Ω : Set NVBPlane)
  let ν := volume.restrict (a.nodeTriangle node).triangle.closedInterior
  have hle : ν ≤ μ := M.leaf_volume_restrict_le_domain_internal node hnode
  let R (f : Lp ℝ 2 μ) : Lp ℝ 2 ν := ((Lp.memLp f).mono_measure hle).toLp f
  have hR (f : Lp ℝ 2 μ) : (R f : NVBPlane → ℝ) =ᵐ[ν] f :=
    ((Lp.memLp f).mono_measure hle).coeFn_toLp
  let L : (Lp ℝ 2 μ) →ₗ[ℝ] Lp ℝ 2 ν := {
    toFun := R
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hR (f+g), (Lp.coeFn_add f g).filter_mono (ae_mono hle),
        Lp.coeFn_add (R f) (R g), hR f, hR g] with x h₁ h₂ h₃ h₄ h₅
      simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [hR (c • f), (Lp.coeFn_smul c f).filter_mono (ae_mono hle),
        Lp.coeFn_smul c (R f), hR f] with x h₁ h₂ h₃ h₄
      simpa only [Pi.smul_apply, RingHom.id_apply] using h₁.trans
        (h₂.trans ((congrArg (c • ·) h₄.symm).trans h₃.symm)) }
  exact L.mkContinuous 1 fun f => by
    change ‖((Lp.memLp f).mono_measure hle).toLp f‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_mono_measure f hle)

end SpaceTimeOptimality.Optimality
