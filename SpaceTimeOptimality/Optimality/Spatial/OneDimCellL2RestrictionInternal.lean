module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERepresentativeAE
public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMeshPartition
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2NormedSpaceInstance
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-! Restrict scalar spatial H data to the physical closed leaf used by the
space-time residual. Domain-boundary points have zero Lebesgue measure. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

theorem OneDimForestMesh.leaf_volume_restrict_le_domain
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (T : {c : SpatialInterval // c ∈ M.cells}) :
    volume.restrict T.val.oneDimClosedCell ≤
      volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
  rw [← Measure.restrict_congr_set (oneDimFE_openCell_ae_eq_closedCell T.val)]
  obtain ⟨hl,hr⟩ := M.cell_inside T.val T.property
  exact Measure.restrict_mono_set volume (fun x hx => ⟨hl.trans_lt hx.1, hx.2.trans_le hr⟩)

/-- Restriction of a global spatial L² class to an actual physical leaf. -/
noncomputable def oneDimCellL2RestrictionInternal
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (T : {c : SpatialInterval // c ∈ M.cells}) :
    SpatialL2 ⟨1, by decide⟩ domain.openDomain →L[ℝ] Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell) := by
  let μ := volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  let ν := volume.restrict T.val.oneDimClosedCell
  have hle : ν ≤ μ := M.leaf_volume_restrict_le_domain T
  let r (f : Lp ℝ 2 μ) : Lp ℝ 2 ν := ((Lp.memLp f).mono_measure hle).toLp f
  have hr (f : Lp ℝ 2 μ) : (r f : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[ν] f :=
    ((Lp.memLp f).mono_measure hle).coeFn_toLp
  let L : (Lp ℝ 2 μ) →ₗ[ℝ] Lp ℝ 2 ν := {
    toFun := r
    map_add' := by
      intro f g
      apply Lp.ext
      filter_upwards [hr (f+g), (Lp.coeFn_add f g).filter_mono (ae_mono hle),
        Lp.coeFn_add (r f) (r g), hr f, hr g] with x h₁ h₂ h₃ h₄ h₅
      simp only [h₁,h₂,h₃,h₄,h₅,Pi.add_apply]
    map_smul' := by
      intro c f
      apply Lp.ext
      filter_upwards [hr (c • f), (Lp.coeFn_smul c f).filter_mono (ae_mono hle),
        Lp.coeFn_smul c (r f), hr f] with x h₁ h₂ h₃ h₄
      simpa only [Pi.smul_apply, RingHom.id_apply] using h₁.trans
        (h₂.trans ((congrArg (c • ·) h₄.symm).trans h₃.symm)) }
  exact L.mkContinuous 1 fun f => by
    change ‖((Lp.memLp f).mono_measure hle).toLp f‖ ≤ 1 * ‖f‖
    rw [one_mul, Lp.norm_toLp, Lp.norm_def]
    exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne (eLpNorm_mono_measure f hle)

theorem oneDimCellL2RestrictionInternal_ae
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) (T : {c : SpatialInterval // c ∈ M.cells})
    (f : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    (oneDimCellL2RestrictionInternal M T f : EuclideanSpace ℝ (Fin 1) → ℝ) =ᵐ[
      volume.restrict T.val.oneDimClosedCell]
      (show Lp ℝ 2 (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) from f) :=
  ((Lp.memLp _).mono_measure (M.leaf_volume_restrict_le_domain T)).coeFn_toLp

end SpaceTimeOptimality.Optimality
