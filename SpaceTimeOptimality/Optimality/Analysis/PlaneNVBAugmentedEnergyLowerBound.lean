module

public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBAugmentedRadauInfSupInternal
import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialRadauEnergyInternal
import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSelectedRuleSolvabilityInternal

/-! The discrete elliptic test and Radau energy estimate in the proof of
Theorem 3.5 of the Radau companion paper. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0 < t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})

local notation "n₂" => (Subtype.mk 2 (Nat.zero_lt_succ 1) : {n : ℕ // 0 < n})
local notation "V₂" => SpatialH10 n₂ Ω
local notation "μT" => volume.restrict (Ioo (0 : ℝ) T.val)

private theorem exists_ordinary_interpolant (P : Q.trialStageInternal p k) :
    ∃ u : Q.radauOrdinaryTestSpaceInternal p k, ∀ i,
      ⇑u.val =ᵐ[volume.restrict (Q.time.slab i)] fun t =>
        PolynomialModule.eval t (Q.time.radauInterpolantPolynomialInternal i (k.val-2) (P.val i)).val := by
  let j := k.val-2
  let R i := Q.time.radauInterpolantPolynomialInternal i j (P.val i)
  let active i := planeNVBConformingFESubmoduleInternal p (Q.spatial i)
  let reduced i := planeNVBConformingFESubmoduleInternal p
    (planeNVBReducedSpatialInternal Q.time Q.spatial i)
  have hnode i := (Q.time.radauInterpolantPolynomial_characterization_internal i j (P.val i)).2
  have hcoeff (i) : ∀ m, (R i).val.coeff m ∈ active i := by
    apply heatPolynomialModule_coeff_mem_submodule_of_fin_node_values_internal (active i)
      (Q.time.rightRadauNode i j) _ (Q.time.rightRadauNode_injective i j)
      (fun m hm => (R i).property m (by omega))
    intro l
    rw [hnode]
    exact P.property.2.1 _ _ (Ioc_subset_Icc_self (Q.time.rightRadauNode_mem_slab i j l))
  have hr (i) : PolynomialModule.eval (Q.time.cut i.succ) (R i).val ∈ reduced i := by
    rw [← Q.time.rightRadauNode_last i j, hnode, Q.time.rightRadauNode_last]
    exact P.property.2.2.1 i
  let ψ (i) : Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) j active reduced i :=
    ⟨(R i).val, (R i).property,
      fun t _ => heatPolynomialModule_eval_mem_submodule_internal _ _ (hcoeff i) t, hr i⟩
  exact (Q.radauOrdinary_family_existsUnique_internal p k ψ).exists

private theorem pivot_energy (P : Q.trialStageInternal p k) :
    let first : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩;
    -‖(PolynomialModule.eval (Q.time.cut first.castSucc) (P.val first)).value.val‖^2 / 2 ≤
      ∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ
        (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))).value.val
        (PolynomialModule.eval t (Q.time.radauInterpolantPolynomialInternal i (k.val-2)
          (P.val i)).val).value.val := by
  intro first
  let j := k.val-2
  let L := spatialH10ValueContinuousInternal n₂ Ω
  let cutmem (q : Fin (Q.time.slabCount+1)) : Q.time.cut q ∈ Icc 0 T.val :=
    ⟨Q.time.cut_zero ▸ Q.time.cut_strictMono.monotone (Fin.zero_le q),
     Q.time.cut_last ▸ Q.time.cut_strictMono.monotone (Fin.le_last q)⟩
  let w (q : Fin (Q.time.slabCount+1)) :=
    L ((Q.trialStageAmbientInternal p k P).1 ⟨Q.time.cut q,cutmem q⟩)
  have valI := ((Q.trialStageAmbient_iff p k P _).2 rfl).1
  have hleft (i : Fin Q.time.slabCount) :
      L (PolynomialModule.eval (Q.time.cut i.castSucc) (P.val i)) = w i.castSucc :=
    congrArg L (valI i _ ⟨le_rfl,(Q.time.cut_strictMono i.castSucc_lt_succ).le⟩ _).symm
  have hright (i : Fin Q.time.slabCount) :
      L (PolynomialModule.eval (Q.time.cut i.succ) (P.val i)) = w i.succ :=
    congrArg L (valI i _ ⟨(Q.time.cut_strictMono i.castSucc_lt_succ).le,le_rfl⟩ _).symm
  have hslab (i : Fin Q.time.slabCount) :
      (‖w i.succ‖^2-‖w i.castSucc‖^2)/2 ≤
      ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ
        (L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))))
        (L (PolynomialModule.eval t (Q.time.radauInterpolantPolynomialInternal i j (P.val i)).val)) := by
    let rule := Q.time.rightRadauSelectedPhysicalRuleAllInternal i j
    let S := (Q.time.radauInterpolantPolynomialInternal i j (P.val i)).val
    let mapP := PolynomialModule.map ℝ L.toLinearMap
    have heval (A : PolynomialModule ℝ V₂) (t : ℝ) :
        PolynomialModule.eval t (mapP A) = L (PolynomialModule.eval t A) :=
      PolynomialModule.eval_map ℝ L.toLinearMap A t
    have hd (t : ℝ) :
        PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (mapP (P.val i))) =
          L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))) := by
      apply (heatPolynomialModule_hasDerivAt_eval_internal _ t).unique
      rw [funext (heval (P.val i))]
      exact L.hasFDerivAt.comp_hasDerivAt t (heatPolynomialModule_hasDerivAt_eval_internal _ t)
    have degP (m) (hm : j+2<m) : (mapP (P.val i)).coeff m = 0 := by
      change L ((P.val i).coeff m) = 0
      rw [P.property.1 i m (by dsimp [j] at hm; have := k.property; omega),map_zero]
    have degS (m) (hm : j+2-1<m) : (mapP S).coeff m = 0 := by
      change L (S.coeff m) = 0
      rw [(Q.time.radauInterpolantPolynomialInternal i j (P.val i)).property m (by omega),map_zero]
    have node (l : Fin (j+2)) : PolynomialModule.eval (rule.node l) (mapP (P.val i)) =
        PolynomialModule.eval (rule.node l) (mapP S) := by
      have e := congrFun (Q.time.rightRadauSelectedPhysicalRuleAllInternal_node i j) l
      change rule.node l = _ at e
      rw [e,heval,heval]
      exact congrArg L ((Q.time.radauInterpolantPolynomial_characterization_internal i j (P.val i)).2 l).symm
    have h := rule.integral_derivative_inner_interpolant _ _ degP degS node
    simp only [hd,heval,hright,hleft] at h
    rw [show (∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ
        (L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))))
        (L (PolynomialModule.eval t S))) = _ from h]
    exact div_le_div_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) (by norm_num)
  have ht : ∑ i : Fin Q.time.slabCount, (‖w i.succ‖^2-‖w i.castSucc‖^2)/2 =
      (‖w (Fin.last _)‖^2-‖w 0‖^2)/2 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    have h := Fin.sum_univ_succ (fun q : Fin (Q.time.slabCount+1) => ‖w q‖^2)
    have h' := Fin.sum_univ_castSucc (fun q : Fin (Q.time.slabCount+1) => ‖w q‖^2)
    linarith only [h,h']
  apply le_trans _ (Finset.sum_le_sum (fun i _ => hslab i))
  rw [ht]
  change -‖L (PolynomialModule.eval _ _)‖^2 / 2 ≤ _
  rw [hleft first]
  change -‖w 0‖^2/2 ≤ _
  linarith only [sq_nonneg ‖w (Fin.last _)‖]

private theorem ordinary_finite :
    FiniteDimensional ℝ (Q.radauOrdinaryTestSpaceInternal p k) := by
  let active i := planeNVBConformingFESubmoduleInternal p (Q.spatial i)
  let reduced i := planeNVBConformingFESubmoduleInternal p
    (planeNVBReducedSpatialInternal Q.time Q.spatial i)
  let F := (i : Fin Q.time.slabCount) →
    Q.time.radauAdjointTestPolynomialSpaceInternal (E:=V₂) (k.val-2) active reduced i
  let D := Q.radauOrdinaryTestSpaceInternal p k
  let A := Q.time.radauAdjointTestSpaceInternal (E:=V₂) (k.val-2) active reduced
  let : FiniteDimensional ℝ A := (Q.homogeneousGalerkinPair_finite_same_finrank_internal p k).2.1
  let : FiniteDimensional ℝ F :=
    (Q.time.radauAdjointTestFamilyEquivInternal (k.val-2) active reduced).symm.finiteDimensional
  let e := Q.radauOrdinaryFamilyEquivInternal p k
  have hae (v : D) (i) : ⇑v.val =ᵐ[volume.restrict (Q.time.slab i)]
      fun t => PolynomialModule.eval t (e v i).val :=
    (Q.radauOrdinary_polynomial_existsUnique_internal p k v i).choose_spec.1
  let f : D →ₗ[ℝ] F := {
    toFun := e
    map_add' := by
      intro v u
      funext i
      exact ((Q.radauOrdinary_polynomial_existsUnique_internal p k (v+u) i).choose_spec.2
        (e v i + e u i) (by
          filter_upwards [ae_mono (Q.time.radauAdjoint_slab_measure_le_global_internal i)
            (Lp.coeFn_add v.val u.val),hae v i,hae u i] with t h hv hu
          exact h.trans ((congrArg₂ (·+·) hv hu).trans (map_add _ _ _).symm))).symm
    map_smul' := by
      intro c v
      funext i
      exact ((Q.radauOrdinary_polynomial_existsUnique_internal p k (c • v) i).choose_spec.2
        (c • e v i) (by
          filter_upwards [ae_mono (Q.time.radauAdjoint_slab_measure_le_global_internal i)
            (Lp.coeFn_smul c v.val),hae v i] with t h hv
          exact h.trans ((congrArg (c • ·) hv).trans (map_smul _ _ _).symm))).symm }
  exact FiniteDimensional.of_injective f e.injective

/-- For every full planar trial there is a discrete elliptic representative of
its time derivative. Adding its right-Radau interpolant gives the temporal
factor of the energy test in Theorem 3.5. The same pair also gives the source
upper estimate on the squared norm of the full test. -/
theorem PlaneNVBSpaceTimeMeshV2.exists_radau_energy_test
    (P : Q.trialStageInternal p k) :
    let D := Q.radauOrdinaryTestSpaceInternal p k
    let du := (Q.trialStageAmbientInternal p k P).2.val.2.val.2
    let first : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    let u₀ := (PolynomialModule.eval (Q.time.cut first.castSucc) (P.val first)).value.val
    ∃ z u : D,
      (∀ v : D, inner ℝ z.val v.val = heatTimeDualPairingInternal n₂ Ω T du v.val) ∧
      (∀ i, ⇑u.val =ᵐ[volume.restrict (Q.time.slab i)] fun t =>
        PolynomialModule.eval t (Q.time.radauInterpolantPolynomialInternal i (k.val-2) (P.val i)).val) ∧
      (∀ v : D, planeNVBOrdinaryRadauResidualInternal Q p k P
          (Q.radauOrdinaryFamilyEquivInternal p k v) = inner ℝ z.val v.val + inner ℝ u.val v.val) ∧
      ‖z.val‖^2 + ‖u.val‖^2 + ‖u₀‖^2 ≤
        inner ℝ u₀ ((2:ℝ) • u₀) + planeNVBOrdinaryRadauResidualInternal Q p k P
          (Q.radauOrdinaryFamilyEquivInternal p k (z+u)) ∧
      ‖(2:ℝ) • u₀‖^2 + ‖(z+u).val‖^2 ≤
        4*(‖z.val‖^2 + ‖u.val‖^2 + ‖u₀‖^2) := by
  intro D du first u₀
  let : FiniteDimensional ℝ D := ordinary_finite Q p k
  let : CompleteSpace D := FiniteDimensional.completeSpace ℝ D
  let z := D.orthogonalProjectionOnto (heatTimeRieszInverseInternal n₂ Ω T du)
  have hz (v : D) : inner ℝ z.val v.val = heatTimeDualPairingInternal n₂ Ω T du v.val :=
    (D.inner_orthogonalProjectionOnto_eq_of_mem_right v _).trans (heatTimeRieszInverse_pair_internal ..)
  obtain ⟨u,hu⟩ := exists_ordinary_interpolant Q p k P
  let R i t := PolynomialModule.eval t
    (Q.time.radauInterpolantPolynomialInternal i (k.val-2) (P.val i)).val
  let F i t := (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))).value.val
  have deriv (v : D) (g : Fin Q.time.slabCount → ℝ → V₂)
      (hg : ∀ i, ⇑v.val =ᵐ[volume.restrict (Q.time.slab i)] g i) :
      (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ, inner ℝ (F i t) (g i t).value.val) =
        inner ℝ z.val v.val := by
    rw [hz]
    exact Q.time.sum_slab_dual_of_ae_internal n₂ Ω du v.val _ g
      (Q.trialStage_ambient_existsUnique_internal p k P).choose_spec.1.2.2 hg
  have form (v : D) : planeNVBOrdinaryRadauResidualInternal Q p k P
      (Q.radauOrdinaryFamilyEquivInternal p k v) = inner ℝ z.val v.val + inner ℝ u.val v.val := by
    let ψ := Q.radauOrdinaryFamilyEquivInternal p k v
    let g i t := PolynomialModule.eval t (ψ i).val
    have hg (i) : ⇑v.val =ᵐ[volume.restrict (Q.time.slab i)] g i :=
      (Q.radauOrdinary_polynomial_existsUnique_internal p k v i).choose_spec.1
    exact (Finset.sum_add_distrib).trans (congrArg₂ (·+·)
      (deriv v g hg) (Q.time.sum_slab_inner_of_ae_internal u.val v.val R g hu hg))
  have cross : -‖u₀‖^2/2 ≤ inner ℝ z.val u.val :=
    (pivot_energy Q p k P).trans_eq (deriv u R hu)
  refine ⟨z,u,hz,hu,form,?_,?_⟩
  · rw [form]
    change _ ≤ inner ℝ u₀ ((2:ℝ) • u₀) + (inner ℝ z.val (z.val+u.val) + inner ℝ u.val (z.val+u.val))
    rw [inner_add_right,inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
      real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,real_inner_comm z.val u.val]
    linarith only [cross]
  · change _ + ‖z.val+u.val‖^2 ≤ _
    rw [norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ)≤2)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le z.val u.val) 2
    nlinarith only [h,sq_nonneg (‖z.val‖-‖u.val‖),sq_nonneg ‖z.val‖,sq_nonneg ‖u.val‖]

end SpaceTimeOptimality.Optimality
