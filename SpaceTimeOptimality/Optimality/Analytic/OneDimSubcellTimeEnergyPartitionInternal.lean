module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimSubcellEnergyPartitionInternal
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-! The physical subcell energy partition lifted to a Bochner time slab. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {n : ℕ // 0 < n}}
  {P U : OneDimForestMesh domain roots}

private theorem lp_norm_sq_integral {Z : Type*}
    [NormedAddCommGroup Z] [InnerProductSpace ℝ Z] [CompleteSpace Z]
    (a b : ℝ) (F : Lp Z 2 (volume.restrict (Ioc a b))) :
    ‖F‖ ^ 2 = ∫ t in Ioc a b, ‖F t‖ ^ 2 ∂volume := by
  rw [← real_inner_self_eq_norm_sq F, L2.inner_def]
  simp only [real_inner_self_eq_norm_sq]

/-- On an actual physical time slab, the coarse-cell Bochner `L²` energy is
the sum of its restrictions to all fine spatial descendants. -/
theorem oneDimSubcellTimeL2_energy_partition_internal
    (href : P.Refines U) (T : {v : SpatialInterval // v ∈ P.cells})
    (a b : ℝ) (_hab : a < b)
    (F : Lp (Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell)) 2
      (volume.restrict (Ioc a b))) :
    ‖F‖ ^ 2 =
      ∑ J : {J : SpatialInterval // J ∈ oneDimCellDescendantsInternal U T.val},
        ‖(oneDimSubcellL2RestrictionInternal T.val J.val
          (oneDimCellDescendants_subset_internal U T.val J.val J.property)).compLp F‖ ^ 2 := by
  classical
  let D := oneDimCellDescendantsInternal U T.val
  let R (J : {J : SpatialInterval // J ∈ D}) :=
    oneDimSubcellL2RestrictionInternal T.val J.val
      (oneDimCellDescendants_subset_internal U T.val J.val J.property)
  have hAE : ∀ᵐ t ∂(volume.restrict (Ioc a b)),
      ∀ J : {J : SpatialInterval // J ∈ D},
        ((R J).compLp F) t = R J (F t) := by
    have h := (Filter.eventually_all_finset (Finset.univ :
      Finset {J : SpatialInterval // J ∈ D})).2 (by
        intro J hJ
        exact (R J).coeFn_compLp F)
    simpa only [Finset.mem_univ, forall_const] using h
  have hInt : ∀ J : {J : SpatialInterval // J ∈ D},
      Integrable (fun t => ‖((R J).compLp F) t‖ ^ 2)
        (volume.restrict (Ioc a b)) := by
    intro J
    simpa only [real_inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜 := ℝ) ((R J).compLp F) ((R J).compLp F))
  rw [lp_norm_sq_integral a b F]
  calc
    (∫ t in Ioc a b, ‖F t‖ ^ 2 ∂volume) =
        ∫ t in Ioc a b,
          ∑ J : {J : SpatialInterval // J ∈ D},
            ‖((R J).compLp F) t‖ ^ 2 ∂volume := by
      apply integral_congr_ae
      filter_upwards [hAE] with t ht
      rw [oneDimSubcellL2_energy_partition_internal href T (F t)]
      apply Finset.sum_congr rfl
      intro J hJ
      rw [ht J]
    _ = ∑ J : {J : SpatialInterval // J ∈ D},
          ∫ t in Ioc a b, ‖((R J).compLp F) t‖ ^ 2 ∂volume := by
      exact integral_finsetSum Finset.univ (fun J _ => hInt J)
    _ = ∑ J : {J : SpatialInterval // J ∈ D}, ‖(R J).compLp F‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro J hJ
      exact (lp_norm_sq_integral a b ((R J).compLp F)).symm

end SpaceTimeOptimality.Optimality
