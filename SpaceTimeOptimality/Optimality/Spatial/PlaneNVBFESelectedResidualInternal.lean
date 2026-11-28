module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFEResidualTimeFieldsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBPrismVolumeResidualInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSelectedSlabFacetJumpInternal

/-! Exact agreement of the arbitrary-FE-polynomial residual fields with
the residual and jump of the actual selected physical Radau solution. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (I : TimePartition T) (M : Fin I.slabCount → PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (j : ℕ) (p : {q : ℕ // 1≤q}) (x : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
    (hx : x∈planeNVBConformingFESpace p (M ⟨0,I.slabCount_pos⟩))
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (i : Fin I.slabCount)

/-- The unique FE lift has the same physical time derivative as the selected
V-valued polynomial, by uniqueness of differentiation. -/
theorem planeNVBProjectedTimeFELift_derivative_internal (t : ℝ) :
    let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
    let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
    (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W)).val =
      PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)) := by
  intro W P
  let S := planeNVBConformingFESubmoduleInternal p (M i)
  have hd := S.subtypeL.hasFDerivAt.comp_hasDerivAt t
    (heatPolynomialModule_hasDerivAt_eval_internal W t)
  have he : (fun s => S.subtypeL (PolynomialModule.eval s W)) =
      (fun s => PolynomialModule.eval s (P i)) :=
    funext (planeNVBProjectedTimeFELift_spec_internal I M j p x hx f i).2.1
  change HasDerivAt (fun s => S.subtypeL (PolynomialModule.eval s W))
    (S.subtypeL (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W))) t at hd
  rw [he] at hd
  exact hd.unique (heatPolynomialModule_hasDerivAt_eval_internal (P i) t)

/-- The literal generic FE residual is precisely the installed selected
volume residual, including the original load rather than a projected RHS. -/
theorem planeNVBFECellResidualTime_selected_internal (n : Fin (M i).val.leafNodes.length) :
    planeNVBFECellResidualTimeInternal I (M i) p
      (planeNVBProjectedTimeFELiftInternal I M j p x hx f i) f i n =
      planeNVBPrismVolumeResidualInternal I M j p x hx f i
        ((M i).val.leafNodes.get n) (List.get_mem _ n) := by
  let W := planeNVBProjectedTimeFELiftInternal I M j p x hx f i
  let P := (planeNVB_projectedTime_existsUnique_internal I M j p x hx f).choose
  let R := (M i).cellL2RestrictionInternal ((M i).val.leafNodes.get n) (List.get_mem _ n)
  let V := spatialH10ValueContinuousInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω
  apply Lp.ext
  filter_upwards [planeNVBFECellResidualTime_ae_internal I (M i) p W f i n,
    planeNVBPrismVolumeResidual_ae_internal I M j p x hx f i
      ((M i).val.leafNodes.get n) (List.get_mem _ n)] with t h₁ h₂
  rw [h₁,h₂]
  change R (f t) - R (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W)).val.value.val +
      (M i).cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n) (PolynomialModule.eval t W) =
    R (f t) - R (V (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)))) +
      (M i).cellCoordinateLaplacianLp_internal p _ (List.get_mem _ n) (PolynomialModule.eval t W)
  have hd := planeNVBProjectedTimeFELift_derivative_internal I M j p x hx f i t
  change (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal W)).val =
    PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P i)) at hd
  rw [hd]
  have hv (v : SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω) : V v=v.value.val :=
    spatialH10ValueLinear_apply ..
  rw [hv]

/-- The generic directed jump is exactly the selected physical jump on
that incidence; both definitions use the same true FE polynomial. -/
theorem planeNVBFEFacetJumpTime_selected_internal
    (n : Fin (M i).val.leafNodes.length) (l : Fin 3)
    (s : (M i).facetNeighborsInternal n l) :
    planeNVBFEFacetJumpTimeInternal I (M i) p
      (planeNVBProjectedTimeFELiftInternal I M j p x hx f i) i ⟨n,l,s⟩ =
      planeNVBSelectedSlabFacetJumpInternal I M j p x hx f i n l s := by
  rfl

end SpaceTimeOptimality.Optimality
