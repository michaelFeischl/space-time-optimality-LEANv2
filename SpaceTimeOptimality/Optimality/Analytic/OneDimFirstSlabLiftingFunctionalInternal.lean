module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimFirstSlabLiftingInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauTrialAmbientXInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatLoadOscillationRefinementInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10InnerCharacterization

/-! The actual dual load contributed by the first-slab lift and its cancellation
between two projected loads on nested time slabs. -/

@[expose] public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- The variational Dirichlet Laplacian A=-Δ maps V to V*. -/
noncomputable def heatVariationalLaplacianInternal (n : {j : ℕ // 0<j})
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] :
    SpatialH10 n Ω →L[ℝ] SpatialH10Dual n Ω := innerSL ℝ

/-- Testing the variational operator is exactly the physical spatial gradient pairing. -/
theorem heatVariationalLaplacianInternal_apply (n : {j : ℕ // 0<j})
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (v z : SpatialH10 n Ω) :
    (show SpatialH10 n Ω →L[ℝ] ℝ from heatVariationalLaplacianInternal n Ω v) z = inner ℝ (v.gradient n Ω) (z.gradient n Ω) :=
  SpatialH10.inner_eq_gradientInner n Ω v z

variable {domain : SpatialInterval} {roots : {n : ℕ // 0<n}} {T : {t : ℝ // 0<t}}
  (P : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
  (u₀ : SpatialH10 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  (h₀ : u₀ ∈ oneDimConformingFESpace domain roots p (P.spatial ⟨0,P.time.slabCount_pos⟩))
  (Q : OneDimSpaceTimeMesh domain roots T) (hQ : P.Reachable k Q)

/-- The very same selected initial lift retagged as a trial on this mesh. -/
noncomputable def oneDimFirstSlabLiftingOnRefinementInternal :
    OneDimRadauTrialGlobalLpIntersection domain roots T Q p k :=
  (oneDimFirstSlabLifting_on_refinement_internal P p k u₀ h₀ Q hQ).choose

/-- The unique local polynomial of the lift is the same affine polynomial
on every descendant of the first original slab and zero on all other slabs. -/
theorem oneDimFirstSlabLifting_localPolynomial_internal (j : Fin Q.time.slabCount) (i : Fin P.time.slabCount)
    (hsub : Q.time.slab j ⊆ P.time.slab i) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let v := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ Q hQ
    let L := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k v j).choose
    let b := P.time.firstSlabRightCutInternal
    L = if i.val = 0 then PolynomialModule.single ℝ 0 u₀ - PolynomialModule.single ℝ 1 (b⁻¹ • u₀) else 0 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro v L b
  have hrep := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k v j).choose_spec.1.2.2
  have hlift := (oneDimFirstSlabLifting_on_refinement_internal P p k u₀ h₀ Q hQ).choose_spec.1.2.1
  apply heatPolynomialModule_eq_of_eqOn_Ioo_internal _ _ (Q.time.cut j.castSucc) (Q.time.cut j.succ) (Q.time.cut_strictMono j.castSucc_lt_succ)
  intro s hs
  have hq : s ∈ Q.time.slab j := ⟨hs.1,hs.2.le⟩
  have hi := hsub hq
  have h := (hrep s ⟨hs.1.le,hs.2.le⟩ (oneDimSlab_mem_global_internal Q j ⟨s,hq⟩)).symm.trans (hlift _)
  apply h.trans
  change max (1-s/b) 0 • u₀ = _
  split
  next hf =>
    have hij : i = ⟨0,P.time.slabCount_pos⟩ := Fin.ext hf
    subst i
    rw [max_eq_left (sub_nonneg.mpr ((div_le_one P.time.firstSlabRightCutInternal_pos).mpr hi.2))]
    simp only [map_sub,PolynomialModule.eval_single,pow_zero,pow_one,one_smul,smul_smul,sub_smul,div_eq_mul_inv]
    rfl
  next hf =>
    have hij : (⟨0,P.time.slabCount_pos⟩ : Fin P.time.slabCount).succ ≤ i.castSucc := Nat.pos_of_ne_zero hf
    have hbs : b ≤ s := (P.time.cut_strictMono.monotone hij).trans hi.1.le
    rw [max_eq_right (sub_nonpos.mpr ((one_le_div P.time.firstSlabRightCutInternal_pos).mpr hbs)),zero_smul]
    exact (map_zero (PolynomialModule.eval s)).symm

/-- Physical polynomial giving the correction ∂ₜw+Aw in V*, with the temporal
derivative first embedded by the Gelfand pivot. -/
noncomputable def oneDimFirstSlabLiftingFunctionalPolynomialInternal (j : Fin Q.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    PolynomialModule ℝ (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let n : {m : ℕ // 0<m} := ⟨1,Nat.zero_lt_one⟩
  let v := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ Q hQ
  let L := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k v j).choose
  let J := (spatialGelfandPivotCLMInternal n domain.openDomain).comp (spatialH10ValueContinuousInternal n domain.openDomain)
  let A := heatVariationalLaplacianInternal n domain.openDomain
  exact PolynomialModule.map ℝ J.toLinearMap (heatPolynomialModuleDerivativeInternal L) + PolynomialModule.map ℝ A.toLinearMap L

/-- Evaluation agrees with the sum of the actual weak dual derivative of the common
lift and the variational Laplacian of its continuous value, almost everywhere on the slab. -/
theorem oneDimFirstSlabLiftingFunctional_ae_internal (j : Fin Q.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {m : ℕ // 0<m} := ⟨1,Nat.zero_lt_one⟩
    let v := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ Q hQ
    let f := oneDimRadauTrialContinuousRepresentative domain roots T Q p k v
    let x := oneDimRadauTrialAmbientX_internal domain roots T Q p k v
    let D := (show Lp (SpatialH10Dual n domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)) from x.val.2.val.2)
    let A := heatVariationalLaplacianInternal n domain.openDomain
    let F := oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ Q hQ j
    ∀ᵐ t ∂volume.restrict (Q.time.slab j), ∀ ht : t ∈ Q.time.slab j,
      PolynomialModule.eval t F = D t + A (f ⟨t,oneDimSlab_mem_global_internal Q j ⟨t,ht⟩⟩) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro n v f x D A F
  let L := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k v j).choose
  let J := (spatialGelfandPivotCLMInternal n domain.openDomain).comp (spatialH10ValueContinuousInternal n domain.openDomain)
  have he (t : ℝ) : PolynomialModule.eval t F =
      J (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal L)) + A (PolynomialModule.eval t L) :=
    (map_add (PolynomialModule.eval t) _ _).trans (congrArg₂ (·+·)
      (PolynomialModule.eval_map ℝ J.toLinearMap _ t) (PolynomialModule.eval_map ℝ A.toLinearMap L t))
  have hrep := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k v j).choose_spec.1.2.2
  filter_upwards [oneDimRadauTrialAmbientX_derivative_ae_internal domain roots T Q p k v j] with t hdt
  intro ht
  exact (he t).trans (congrArg₂ (·+·) hdt.symm (congrArg A (hrep t ⟨ht.1.le,ht.2⟩ _).symm))

/-- The shift-correction polynomial on every physical slab has degree at most one. -/
theorem oneDimFirstSlabLiftingFunctional_degree_internal (j : Fin Q.time.slabCount) (n : ℕ) (hn : 1<n) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    (oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ Q hQ j).coeff n = 0 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let v := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ Q hQ
  let L := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k v j).choose
  obtain ⟨i,hs,_⟩ := (OneDimSpaceTimeMesh.reachable_initial_slab_refinement k P Q hQ).2 j
  have hl : ∀ m, 1<m → L.coeff m=0 := by
    intro m hm
    rw [show L=_ from oneDimFirstSlabLifting_localPolynomial_internal P p k u₀ h₀ Q hQ j i hs]
    split
    · change (Finsupp.single 0 u₀) m - (Finsupp.single 1 (P.time.firstSlabRightCutInternal⁻¹ • u₀)) m = 0
      rw [Finsupp.single_eq_of_ne (show m ≠ 0 by omega),Finsupp.single_eq_of_ne (show m ≠ 1 by omega),sub_zero]
    · simp
  let J := (spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain).comp
    (spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  let A := heatVariationalLaplacianInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  change J ((heatPolynomialModuleDerivativeInternal L).coeff n) + A (L.coeff n) = 0
  rw [heatPolynomialModuleDerivative_coeff_eq_zero L 1 (fun m hm => hl m (by omega)) n hn,hl n hn,map_zero,map_zero,add_zero]

private theorem derivative_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] :
    heatPolynomialModuleDerivativeInternal (0 : PolynomialModule ℝ E) = 0 := by
  apply heatPolynomialModule_eq_of_eqOn_Ioo_internal _ _ 0 1 zero_lt_one
  intro t _
  have h := heatPolynomialModule_hasDerivAt_eval_internal (0 : PolynomialModule ℝ E) t
  simp only [map_zero] at h ⊢
  exact h.unique (hasDerivAt_const t 0)

/-- On a descendant of a later original slab the entire correction vanishes. -/
theorem oneDimFirstSlabLiftingFunctional_eq_zero_internal (j : Fin Q.time.slabCount) (i : Fin P.time.slabCount)
    (hsub : Q.time.slab j ⊆ P.time.slab i) (hi : i.val ≠ 0) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ Q hQ j = 0 := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let v := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ Q hQ
  let L := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k v j).choose
  have hL : L=0 := by simpa only [ite_eq_right hi] using oneDimFirstSlabLifting_localPolynomial_internal P p k u₀ h₀ Q hQ j i hsub
  let J := (spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain).comp
    (spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  let A := heatVariationalLaplacianInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  change PolynomialModule.map ℝ J.toLinearMap (heatPolynomialModuleDerivativeInternal L) + PolynomialModule.map ℝ A.toLinearMap L = 0
  rw [hL]
  simp only [derivative_zero,map_zero,add_zero]

/-- On the first original slab the actual functional is the constant pivot
of −u₀/t₁ plus the affine variational term (1−t/t₁)Au₀. -/
theorem oneDimFirstSlabLiftingFunctional_first_eval_internal (j : Fin Q.time.slabCount)
    (hsub : Q.time.slab j ⊆ P.time.slab ⟨0,P.time.slabCount_pos⟩) (s : ℝ) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {m : ℕ // 0<m} := ⟨1,Nat.zero_lt_one⟩
    let J := (spatialGelfandPivotCLMInternal n domain.openDomain).comp (spatialH10ValueContinuousInternal n domain.openDomain)
    let A := heatVariationalLaplacianInternal n domain.openDomain
    let b := P.time.firstSlabRightCutInternal
    PolynomialModule.eval s (oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ Q hQ j) =
      J ((-b⁻¹) • u₀) + (1-s/b) • A u₀ := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro n J A b
  let v := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ Q hQ
  let L := (oneDimRadauCollocationEquation_localPolynomial_existsUnique_internal domain roots T Q p k v j).choose
  have hL : L = PolynomialModule.single ℝ 0 u₀ - PolynomialModule.single ℝ 1 (b⁻¹ • u₀) := by
    exact (oneDimFirstSlabLifting_localPolynomial_internal P p k u₀ h₀ Q hQ j ⟨0,P.time.slabCount_pos⟩ hsub).trans (ite_eq_left rfl)
  have he (t : ℝ) : PolynomialModule.eval t L = (1-t/b) • u₀ := by
    rw [hL]
    simp only [map_sub,PolynomialModule.eval_single,pow_zero,pow_one,one_smul,smul_smul,sub_smul,div_eq_mul_inv]
  have hd : HasDerivAt (fun t : ℝ => (1-t/b) • u₀) ((-b⁻¹) • u₀) s := by
    simpa only [Pi.sub_apply,id_eq,zero_sub,one_div] using (((hasDerivAt_const s (1:ℝ)).sub ((hasDerivAt_id s).div_const b)).smul_const u₀)
  have hdt := (heatPolynomialModule_hasDerivAt_eval_internal L s).unique (show HasDerivAt
    (fun t => PolynomialModule.eval t L) ((-b⁻¹) • u₀) s by simpa only [he] using hd)
  apply (map_add (PolynomialModule.eval s) (PolynomialModule.map ℝ J.toLinearMap (heatPolynomialModuleDerivativeInternal L))
    (PolynomialModule.map ℝ A.toLinearMap L)).trans
  apply (congrArg₂ (·+·) (PolynomialModule.eval_map ℝ J.toLinearMap _ s) (PolynomialModule.eval_map ℝ A.toLinearMap L s)).trans
  exact congrArg₂ (·+·) (congrArg J hdt) ((congrArg A (he s)).trans (map_smul A _ _))

/-- The Bochner class of the true correction in the dual Hilbert fiber on this open
slab; endpoints have zero measure. -/
noncomputable def oneDimFirstSlabLiftingFunctionalLpInternal (j : Fin Q.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    Lp (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2
      (volume.restrict (Ioo (Q.time.cut j.castSucc) (Q.time.cut j.succ))) := by
  letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  letI := spatialH10DualRieszInnerInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  let F := oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ Q hQ j
  exact heatHilbertSlabPolynomialEvalLp_internal k.val (Q.time.cut j.castSucc) (Q.time.cut j.succ) (fun m => F.coeff m.val)

theorem oneDimFirstSlabLiftingFunctionalLpInternal_ae (j : Fin Q.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let F := oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ Q hQ j
    ⇑(oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ j) =ᵐ[volume.restrict (Ioo (Q.time.cut j.castSucc) (Q.time.cut j.succ))]
      fun t => PolynomialModule.eval t F := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let := spatialH10DualRieszInnerInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  intro F
  let c := fun m : Fin (k.val+1) => F.coeff m.val
  have he : heatTemporalPolynomial_ofCoeffs k.val c = F := by
    apply PolynomialModule.ext
    ext n
    rw [heatTemporalPolynomial_ofCoeffs_coeff]
    by_cases hn : n < k.val+1
    · simp [hn,c]
    · simp [hn,show F.coeff n = 0 from oneDimFirstSlabLiftingFunctional_degree_internal P p k u₀ h₀ Q hQ j n (by have := k.property; omega)]
  have h := (heatTemporalPolynomial_eval_memLp_internal (heatTemporalPolynomial_ofCoeffs k.val c) (Q.time.cut j.castSucc) (Q.time.cut j.succ)).coeFn_toLp
  exact h.trans (Filter.Eventually.of_forall (fun t => congrArg (PolynomialModule.eval t) he))

/-- The installed Hilbert-valued L² time projection of degree k reproduces the
exact lift correction, also for slabs strictly inside the initial mesh. -/
theorem oneDimFirstSlabLiftingFunctional_projected_internal (j : Fin Q.time.slabCount) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    letI := spatialH10DualRieszInnerInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
    letI : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let z := oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ j
    heatHilbertSlabPolynomialProjection_internal k.val (Q.time.cut j.castSucc) (Q.time.cut j.succ) (Q.time.cut_strictMono j.castSucc_lt_succ) z = z := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let := spatialH10DualRieszInnerInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro z
  let S := heatHilbertSlabPolynomialClosedSubmodule_internal (E := SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    k.val _ _ (Q.time.cut_strictMono j.castSucc_lt_succ)
  change S.starProjection z = z
  apply S.toSubmodule.starProjection_eq_self_iff.mpr
  exact ⟨fun m => (oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ Q hQ j).coeff m.val,rfl⟩

/-- The correction class on an actual fine slab is the restriction of the same
correction on its parent coarse slab. Each retagging uses the same global lift. -/
theorem oneDimFirstSlabLiftingFunctional_restrict_internal
    (U : OneDimSpaceTimeMesh domain roots T) (hU : Q.Reachable k U)
    (j : Fin Q.time.slabCount) (l : Fin U.time.slabCount) (hs : U.time.slab l ⊆ Q.time.slab j) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let ends := (Ioc_subset_Ioc_iff (U.time.cut_strictMono l.castSucc_lt_succ)).mp hs
    heatSubintervalL2RestrictInternal ends.2 ends.1 (oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ j) =
      oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ U (hQ.trans hU) l := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro ends
  let v := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ Q hQ
  let w := oneDimFirstSlabLiftingOnRefinementInternal P p k u₀ h₀ U (hQ.trans hU)
  have hv := (oneDimFirstSlabLifting_on_refinement_internal P p k u₀ h₀ Q hQ).choose_spec.1.1
  have hw := (oneDimFirstSlabLifting_on_refinement_internal P p k u₀ h₀ U (hQ.trans hU)).choose_spec.1.1
  have hpoly := oneDimRadauTrial_localPolynomial_eq_on_refinement_internal p k hU v w (hw.trans hv.symm) j l hs
  let J := (spatialGelfandPivotCLMInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain).comp
    (spatialH10ValueContinuousInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
  let A := heatVariationalLaplacianInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  have hf : oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ U (hQ.trans hU) l =
      oneDimFirstSlabLiftingFunctionalPolynomialInternal P p k u₀ h₀ Q hQ j :=
    congrArg (fun L => PolynomialModule.map ℝ J.toLinearMap (heatPolynomialModuleDerivativeInternal L) + PolynomialModule.map ℝ A.toLinearMap L) hpoly
  apply Lp.ext
  have hμ := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo ends.2 ends.1))
  let z := oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ j
  filter_upwards [heatSubintervalL2RestrictInternal_ae ends.2 ends.1 z,
    (oneDimFirstSlabLiftingFunctionalLpInternal_ae P p k u₀ h₀ Q hQ j).filter_mono hμ,
    oneDimFirstSlabLiftingFunctionalLpInternal_ae P p k u₀ h₀ U (hQ.trans hU) l] with t hr hc hfine
  exact hr.trans (hc.trans ((congrArg (PolynomialModule.eval t) hf.symm).trans hfine.symm))

private theorem restriction_sub {E : Type*} [NormedAddCommGroup E] {a b c d : ℝ}
    (ha : a ≤ c) (hb : d ≤ b) (f g : Lp E 2 (volume.restrict (Ioo a b))) :
    heatSubintervalL2RestrictInternal ha hb (f-g) =
      heatSubintervalL2RestrictInternal ha hb f - heatSubintervalL2RestrictInternal ha hb g := by
  apply Lp.ext
  have hμ := ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo ha hb))
  filter_upwards [heatSubintervalL2RestrictInternal_ae ha hb (f-g),(Lp.coeFn_sub f g).filter_mono hμ,
    heatSubintervalL2RestrictInternal_ae ha hb f,heatSubintervalL2RestrictInternal_ae ha hb g,
    Lp.coeFn_sub (heatSubintervalL2RestrictInternal ha hb f) (heatSubintervalL2RestrictInternal ha hb g)] with t hr hsub hf hg hR
  exact hr.trans (hsub.trans ((congrArg₂ (·-·) hf.symm hg.symm).trans hR.symm))

/-- Subtracting the common lift functional commutes with the difference between
the two actual degree-k projected slab loads. The load fiber is the true dual,
so this also applies to the pivot image of any original global H-valued load. -/
theorem oneDimFirstSlabLiftingFunctional_projected_increment_internal
    (U : OneDimSpaceTimeMesh domain roots T) (hU : Q.Reachable k U)
    (j : Fin Q.time.slabCount) (l : Fin U.time.slabCount) (hs : U.time.slab l ⊆ Q.time.slab j) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let n : {m : ℕ // 0<m} := ⟨1,Nat.zero_lt_one⟩
    letI := spatialH10DualRieszInnerInternal n domain.openDomain
    letI : CompleteSpace (SpatialH10Dual n domain.openDomain) := by unfold SpatialH10Dual; infer_instance
    let ends := (Ioc_subset_Ioc_iff (U.time.cut_strictMono l.castSucc_lt_succ)).mp hs
    let R := heatSubintervalL2RestrictInternal (E := SpatialH10Dual n domain.openDomain) ends.2 ends.1
    let Pc := heatHilbertSlabPolynomialProjection_internal (E := SpatialH10Dual n domain.openDomain) k.val _ _ (Q.time.cut_strictMono j.castSucc_lt_succ)
    let Pf := heatHilbertSlabPolynomialProjection_internal (E := SpatialH10Dual n domain.openDomain) k.val _ _ (U.time.cut_strictMono l.castSucc_lt_succ)
    let Wc := oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ Q hQ j
    let Wf := oneDimFirstSlabLiftingFunctionalLpInternal P p k u₀ h₀ U (hQ.trans hU) l
    ∀ g, Pf (R g - Wf) - R (Pc (g-Wc)) = Pf (R g) - R (Pc g) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let := spatialH10DualRieszInnerInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain
  let : CompleteSpace (SpatialH10Dual ⟨1,Nat.zero_lt_one⟩ domain.openDomain) := by unfold SpatialH10Dual; infer_instance
  intro n ends R Pc Pf Wc Wf g
  have hc : Pc Wc = Wc := oneDimFirstSlabLiftingFunctional_projected_internal P p k u₀ h₀ Q hQ j
  have hf : Pf Wf = Wf := oneDimFirstSlabLiftingFunctional_projected_internal P p k u₀ h₀ U (hQ.trans hU) l
  have hR : R Wc = Wf := oneDimFirstSlabLiftingFunctional_restrict_internal P p k u₀ h₀ Q hQ U hU j l hs
  have hrsub : R (Pc g - Wc) = R (Pc g) - R Wc := restriction_sub ends.2 ends.1 _ _
  rw [map_sub,map_sub,hc,hf,hrsub,hR]
  abel

end SpaceTimeOptimality.Optimality
