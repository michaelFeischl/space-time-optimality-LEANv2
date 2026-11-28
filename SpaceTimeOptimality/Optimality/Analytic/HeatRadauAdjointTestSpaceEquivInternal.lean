module

public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointTestSpaceInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalInjectiveInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauAdjointLocalStabilityInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPiecewisePolynomialFTCInternal

/-! The linear bijection from the constrained polynomial family to the global
alternate Hilbert test space and its mesh-independent stability estimate. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {T : {t : ℝ // 0<t}} (P : TimePartition T) (j : ℕ) {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (S Sred : Fin P.slabCount → Submodule ℝ E)

/-- The chosen unique global alternate image of a physical test family. -/
noncomputable def TimePartition.radauAdjointFamilyImageInternal (ψ : ((i : Fin P.slabCount) → P.radauAdjointTestPolynomialSpaceInternal j S Sred i)) :
    P.radauAdjointTestSpaceInternal j S Sred :=
  ⟨(P.radauAdjointTestSpace_glue_internal j S Sred ψ).choose,
    (P.radauAdjointTestSpace_glue_internal j S Sred ψ).choose_spec.1.2⟩

/-- The class represented by the piecewise image has exactly the prescribed
almost-everywhere value on each slab. -/
theorem TimePartition.radauAdjointFamilyImage_ae_internal (ψ : ((i : Fin P.slabCount) → P.radauAdjointTestPolynomialSpaceInternal j S Sred i)) (i : Fin P.slabCount) :
    ((P.radauAdjointFamilyImageInternal j S Sred ψ).val : ℝ → E) =ᵐ[volume.restrict (P.slab i)]
      P.radauAdjointLocalInternal i j (ψ i).val :=
  (P.radauAdjointTestSpace_glue_internal j S Sred ψ).choose_spec.1.1 i

/-- Linearity, injectivity and surjectivity hold for the actual meshwise
images in the common global Hilbert space. -/
noncomputable def TimePartition.radauAdjointTestFamilyEquivInternal :
    ((i : Fin P.slabCount) → P.radauAdjointTestPolynomialSpaceInternal j S Sred i) ≃ₗ[ℝ] P.radauAdjointTestSpaceInternal j S Sred := by
  let G := P.radauAdjointFamilyImageInternal j S Sred
  let f : ((i : Fin P.slabCount) → P.radauAdjointTestPolynomialSpaceInternal j S Sred i) →ₗ[ℝ] P.radauAdjointTestSpaceInternal j S Sred := {
    toFun := G
    map_add' := by
      intro u v
      apply Subtype.ext
      apply Eq.symm
      apply (P.radauAdjointTestSpace_glue_internal j S Sred (u+v)).choose_spec.2
      refine ⟨fun i => ?_,(G u+G v).property⟩
      have ha := P.radauAdjointFamilyImage_ae_internal j S Sred u i
      have hb := P.radauAdjointFamilyImage_ae_internal j S Sred v i
      have hl := (P.radauAdjointLinearInternal (E:=E) i j).map_add (u i).val (v i).val
      change (↑((G u).val+(G v).val) : ℝ → E) =ᵐ[_] P.radauAdjointLocalInternal i j ((u i).val+(v i).val)
      rw [show P.radauAdjointLocalInternal i j ((u i).val+(v i).val)=_ from hl]
      exact Filter.EventuallyEq.trans (ae_mono (P.radauAdjoint_slab_measure_le_global_internal i) (Lp.coeFn_add ..)) (ha.add hb)
    map_smul' := by
      intro r u
      apply Subtype.ext
      apply Eq.symm
      apply (P.radauAdjointTestSpace_glue_internal j S Sred (r • u)).choose_spec.2
      refine ⟨fun i => ?_,(r • G u).property⟩
      have ha := P.radauAdjointFamilyImage_ae_internal j S Sred u i
      have hl := (P.radauAdjointLinearInternal (E:=E) i j).map_smul r (u i).val
      change (↑(r • (G u).val) : ℝ → E) =ᵐ[_] P.radauAdjointLocalInternal i j (r • (u i).val)
      rw [show P.radauAdjointLocalInternal i j (r • (u i).val)=_ from hl]
      exact Filter.EventuallyEq.trans (ae_mono (P.radauAdjoint_slab_measure_le_global_internal i) (Lp.coeFn_smul ..)) (ha.const_smul r) }
  apply LinearEquiv.ofBijective f
  constructor
  · intro u v h
    funext i
    apply Subtype.ext
    apply P.radauAdjointLocal_eq_of_ae_internal i j (u i).val (v i).val (u i).property.1 (v i).property.1
    have hu := P.radauAdjointFamilyImage_ae_internal j S Sred u i
    have hv := P.radauAdjointFamilyImage_ae_internal j S Sred v i
    change G u=G v at h
    change ((G u).val : ℝ → E)=ᵐ[_] _ at hu
    rw [h] at hu
    exact hu.symm.trans hv
  · intro z
    choose ψ hm he using z.property
    let u : ((i : Fin P.slabCount) → P.radauAdjointTestPolynomialSpaceInternal j S Sred i) := fun i => ⟨ψ i,hm i⟩
    refine ⟨u,Subtype.ext ?_⟩
    exact ((P.radauAdjointTestSpace_glue_internal j S Sred u).choose_spec.2 z.val ⟨he,z.property⟩).symm

/-- Summing the physical local inequalities gives the genuine global L²
operator bound against the ordinary globally assembled test. -/
theorem TimePartition.radauAdjointTest_global_norm_le_internal
    (u v : Lp E 2 (volume.restrict (Ioo 0 T.val))) (ψ : Fin P.slabCount → PolynomialModule ℝ E)
    (hψ : ∀ i n, j+1<n → (ψ i).coeff n=0)
    (hu : ∀ i, (u : ℝ → E) =ᵐ[volume.restrict (P.slab i)] fun t => PolynomialModule.eval t (ψ i))
    (hv : ∀ i, (v : ℝ → E) =ᵐ[volume.restrict (P.slab i)] P.radauAdjointLocalInternal i j (ψ i)) :
    ‖v‖≤heatRadauAdjointOperatorBoundInternal j*‖u‖ := by
  let C := heatRadauAdjointOperatorBoundInternal j
  have hC : 0≤C := (heatRadauAdjointOperatorBoundInternal_pos j).le
  let A i := P.radauAdjointLocalInternal i j (ψ i)
  let O (i : Fin P.slabCount) (t : ℝ) := PolynomialModule.eval t (ψ i)
  have localNorm (i : Fin P.slabCount) (f : ℝ → E) (hf : MemLp f 2 (volume.restrict (P.slab i))) :
      ‖hf.toLp f‖^2=∫ t in P.cut i.castSucc..P.cut i.succ, ‖f t‖^2 := by
    rw [← real_inner_self_eq_norm_sq (hf.toLp f),L2.inner_def,intervalIntegral.integral_of_le (P.cut_strictMono i.castSucc_lt_succ).le]
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with t ht
    rw [real_inner_self_eq_norm_sq,ht]
  have hI (i : Fin P.slabCount) : (∫ t in P.cut i.castSucc..P.cut i.succ, ‖A i t‖^2) ≤
      C^2*(∫ t in P.cut i.castSucc..P.cut i.succ, ‖O i t‖^2) := by
    have ha := P.radauAdjointLocal_memLp_internal i j (ψ i)
    have ho := heatPolynomialModule_eval_memLp_Ioc_internal (ψ i) _ _ (P.cut_strictMono i.castSucc_lt_succ)
    rw [← localNorm i (A i) ha,← localNorm i (O i) ho,← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (P.radauAdjointLocal_L2_norm_le_internal i j (ψ i) (hψ i)) 2
  apply le_of_sq_le_sq _ (mul_nonneg hC (norm_nonneg _))
  change ‖v‖^2≤(C*‖u‖)^2
  rw [mul_pow,← P.sum_slab_energy_of_ae_internal v A hv,← P.sum_slab_energy_of_ae_internal u O hu,Finset.mul_sum]
  exact Finset.sum_le_sum (fun i _ => hI i)

end SpaceTimeOptimality.Optimality
