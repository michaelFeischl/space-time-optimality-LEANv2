module
public import SpaceTimeOptimality.Optimality.Analysis.PlaneNVBCitedUniformErrorEstimatesInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatRadauSlabPairingAssemblyInternal
public import Mathlib.Analysis.InnerProductSpace.ProdL2
/-! Physical full augmented cited statement: equivalence only, no proof of the cited estimate. -/
/-! The augmented Radau inf-sup estimate with the full physical trial and test spaces. -/

public section
open Set MeasureTheory TopologicalSpace
namespace SpaceTimeOptimality.Optimality

private theorem physical_test_supremum_eq
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (P : Q.trialStageInternal p k) :
    let V := SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω
    let first : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    let initial := PolynomialModule.eval 0 (P.val first)
    let R := fun i : Fin Q.time.slabCount =>
      (Q.time.rightRadauInterpolation i (k.val-2) V
        ⟨fun t => PolynomialModule.eval t.val (P.val i),
          (heatTemporalPolynomial_eval_continuous_internal (P.val i)).comp continuous_subtype_val⟩).property.choose.val
    planeNVBAugmentedRadauTestSupInternal Q p k P = sSup (insert 0 {q : ℝ |
        ∃ (s : planeNVBConformingFESubmoduleInternal p (Q.spatial first))
          (ψ : Fin Q.time.slabCount → PolynomialModule ℝ V),
          (∀ i,
            (∀ n, (k.val-2)+1<n → (ψ i).coeff n=0) ∧
            (∀ t∈Q.time.slab i, PolynomialModule.eval t (ψ i)∈
              planeNVBConformingFESubmoduleInternal p (Q.spatial i)) ∧
            PolynomialModule.eval (Q.time.cut i.succ) (ψ i)∈
              planeNVBConformingFESubmoduleInternal p
                (planeNVBReducedSpatialInternal Q.time Q.spatial i)) ∧
          ‖s.val.value.val‖^2+
            (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
              ‖PolynomialModule.eval t (ψ i)‖^2)≤1 ∧
          q=|inner ℝ initial.value.val s.val.value.val +
            ∑ i, ((∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
              inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))).value.val
                (PolynomialModule.eval t (ψ i)).value.val) +
              (∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
                inner ℝ (PolynomialModule.eval t (R i)) (PolynomialModule.eval t (ψ i))))|}) := by
  intro V first initial R
  have ht := Q.trialStageAmbient_initialTrace_internal p k P
  dsimp only at ht
  rw [show Q.time.cut (⟨0,Q.time.slabCount_pos⟩ : Fin Q.time.slabCount).castSucc=0 from Q.time.cut_zero] at ht
  unfold planeNVBAugmentedRadauTestSupInternal
  dsimp only
  rw [ht]
  apply congrArg sSup
  apply congrArg (insert 0)
  ext q
  constructor
  · rintro ⟨state,v,hv,rfl⟩
    let ψ := Q.radauOrdinaryFamilyEquivInternal p k v
    have hae (i) := (Q.radauOrdinary_polynomial_existsUnique_internal p k v i).choose_spec.1
    have hn : (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
        ‖PolynomialModule.eval t (ψ i).val‖^2)=‖v.val‖^2 := by
      simpa only [real_inner_self_eq_norm_sq] using
        (Q.time.sum_slab_inner_of_ae_internal v.val v.val
          (fun i t => PolynomialModule.eval t (ψ i).val)
          (fun i t => PolynomialModule.eval t (ψ i).val) hae hae)
    refine ⟨state,fun i => (ψ i).val,fun i => (ψ i).property,?_,?_⟩
    · rw [hn]
      exact hv
    · rfl
  · rintro ⟨state,ψ,hψ,hv,rfl⟩
    let family (i) : Q.time.radauAdjointTestPolynomialSpaceInternal
        (E:=V) (k.val-2)
        (fun i => planeNVBConformingFESubmoduleInternal p (Q.spatial i))
        (fun i => planeNVBConformingFESubmoduleInternal p
          (planeNVBReducedSpatialInternal Q.time Q.spatial i)) i := ⟨ψ i,hψ i⟩
    let v := (Q.radauOrdinaryFamilyEquivInternal p k).symm family
    have he : Q.radauOrdinaryFamilyEquivInternal p k v=family :=
      (Q.radauOrdinaryFamilyEquivInternal p k).apply_symm_apply family
    have hae (i) := (Q.radauOrdinary_family_existsUnique_internal p k family).choose_spec.1 i
    have hn : (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
        ‖PolynomialModule.eval t (ψ i)‖^2)=‖v.val‖^2 := by
      simpa only [real_inner_self_eq_norm_sq] using
        (Q.time.sum_slab_inner_of_ae_internal v.val v.val
          (fun i t => PolynomialModule.eval t (ψ i))
          (fun i t => PolynomialModule.eval t (ψ i)) hae hae)
    refine ⟨state,v,?_,?_⟩
    · rw [←hn]
      exact hv
    · rw [he]
      rfl

private theorem physical_graph_norm_eq
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (P : Q.trialStageInternal p k) :
    let X := (Q.trialStageAmbientInternal p k P).2
    let first : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    let initial := PolynomialModule.eval 0 (P.val first)
    ‖heatAmbientGraphPointInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω T X‖ =
      Real.sqrt ((@Norm.norm (Lp (SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Set.Ioo 0 T.val))) MeasureTheory.Lp.instNorm X.val.2.val.2)^2+‖X.val.1‖^2+‖initial.value.val‖^2) := by
  intro X first initial
  have ht := Q.trialStageAmbient_initialTrace_internal p k P
  dsimp only at ht
  rw [show Q.time.cut (⟨0,Q.time.slabCount_pos⟩ : Fin Q.time.slabCount).castSucc=0 from Q.time.cut_zero] at ht
  have hs : ‖heatAmbientGraphPointInternal ⟨2,Nat.zero_lt_succ 1⟩ Ω T X‖^2 =
      (@Norm.norm (Lp (SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Set.Ioo 0 T.val))) MeasureTheory.Lp.instNorm X.val.2.val.2)^2+‖X.val.1‖^2+‖initial.value.val‖^2 := by
    unfold heatAmbientGraphPointInternal
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    rw [ht]
    rfl
  rw [←hs,Real.sqrt_sq (norm_nonneg _)]

/-- Exactly the full physical cited inequality, equivalent at unchanged gamma. -/
theorem planeNVB_physical_augmented_iff_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] {T : {t : ℝ // 0<t}}
    (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T)
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q}) (γ : ℝ) :
    (∀ P : Q.trialStageInternal p k,
    let V := SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω
    let X := (Q.trialStageAmbientInternal p k P).2
    let first : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    let initial := PolynomialModule.eval 0 (P.val first)
    let R := fun i : Fin Q.time.slabCount =>
      (Q.time.rightRadauInterpolation i (k.val-2) V
        ⟨fun t => PolynomialModule.eval t.val (P.val i),
          (heatTemporalPolynomial_eval_continuous_internal (P.val i)).comp continuous_subtype_val⟩).property.choose.val
    γ * Real.sqrt ((@Norm.norm (Lp (SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Set.Ioo 0 T.val))) MeasureTheory.Lp.instNorm X.val.2.val.2)^2+‖X.val.1‖^2+‖initial.value.val‖^2) ≤
      sSup (insert 0 {q : ℝ |
        ∃ (s : planeNVBConformingFESubmoduleInternal p (Q.spatial first))
          (ψ : Fin Q.time.slabCount → PolynomialModule ℝ V),
          (∀ i,
            (∀ n, (k.val-2)+1<n → (ψ i).coeff n=0) ∧
            (∀ t∈Q.time.slab i, PolynomialModule.eval t (ψ i)∈
              planeNVBConformingFESubmoduleInternal p (Q.spatial i)) ∧
            PolynomialModule.eval (Q.time.cut i.succ) (ψ i)∈
              planeNVBConformingFESubmoduleInternal p
                (planeNVBReducedSpatialInternal Q.time Q.spatial i)) ∧
          ‖s.val.value.val‖^2+
            (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
              ‖PolynomialModule.eval t (ψ i)‖^2)≤1 ∧
          q=|inner ℝ initial.value.val s.val.value.val +
            ∑ i, ((∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
              inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))).value.val
                (PolynomialModule.eval t (ψ i)).value.val) +
              (∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
                inner ℝ (PolynomialModule.eval t (R i)) (PolynomialModule.eval t (ψ i))))|}) +
      Real.sqrt (Q.time.slabLength first)*‖initial‖) ↔ PlaneNVBAugmentedRadauInfSupInternal Q p k γ := by
  unfold PlaneNVBAugmentedRadauInfSupInternal
  apply forall_congr'
  intro P
  dsimp only
  have hs := physical_test_supremum_eq Q p k P
  have hn := physical_graph_norm_eq Q p k P
  dsimp only at hs hn
  rw [hs,hn]
  rw [show Q.time.cut (⟨0,Q.time.slabCount_pos⟩ : Fin Q.time.slabCount).castSucc=0 from Q.time.cut_zero]


/-- The physical form preserves the original positive gamma before every horizon and mesh.
Only the already existing projector site interface remains in this lower adapter. -/
theorem planeNVB_physical_uniform_augmented_iff_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (Cstb : {c : ℝ // 0<c}) (Cg : {c : ℝ // 1≤c}) (Cr : {c : ℝ // 0<c}) :
    (∃ γ : {c : ℝ // 0<c}, ∀ {T : {t : ℝ // 0<t}}
      (Q : PlaneNVBSpaceTimeMeshV2 (Ω : Set NVBPlane) r a T),
      Q.IsAdmissibleInternal Cg Cr → Q.UsesMassProjectorStabilityInternal p Cstb →
      (∀ P : Q.trialStageInternal p k,
    let V := SpatialH10 ⟨2,Nat.zero_lt_succ 1⟩ Ω
    let X := (Q.trialStageAmbientInternal p k P).2
    let first : Fin Q.time.slabCount := ⟨0,Q.time.slabCount_pos⟩
    let initial := PolynomialModule.eval 0 (P.val first)
    let R := fun i : Fin Q.time.slabCount =>
      (Q.time.rightRadauInterpolation i (k.val-2) V
        ⟨fun t => PolynomialModule.eval t.val (P.val i),
          (heatTemporalPolynomial_eval_continuous_internal (P.val i)).comp continuous_subtype_val⟩).property.choose.val
    γ.val * Real.sqrt ((@Norm.norm (Lp (SpatialH10Dual ⟨2, Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Set.Ioo 0 T.val))) MeasureTheory.Lp.instNorm X.val.2.val.2)^2+‖X.val.1‖^2+‖initial.value.val‖^2) ≤
      sSup (insert 0 {q : ℝ |
        ∃ (s : planeNVBConformingFESubmoduleInternal p (Q.spatial first))
          (ψ : Fin Q.time.slabCount → PolynomialModule ℝ V),
          (∀ i,
            (∀ n, (k.val-2)+1<n → (ψ i).coeff n=0) ∧
            (∀ t∈Q.time.slab i, PolynomialModule.eval t (ψ i)∈
              planeNVBConformingFESubmoduleInternal p (Q.spatial i)) ∧
            PolynomialModule.eval (Q.time.cut i.succ) (ψ i)∈
              planeNVBConformingFESubmoduleInternal p
                (planeNVBReducedSpatialInternal Q.time Q.spatial i)) ∧
          ‖s.val.value.val‖^2+
            (∑ i, ∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
              ‖PolynomialModule.eval t (ψ i)‖^2)≤1 ∧
          q=|inner ℝ initial.value.val s.val.value.val +
            ∑ i, ((∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
              inner ℝ (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (P.val i))).value.val
                (PolynomialModule.eval t (ψ i)).value.val) +
              (∫ t in Q.time.cut i.castSucc..Q.time.cut i.succ,
                inner ℝ (PolynomialModule.eval t (R i)) (PolynomialModule.eval t (ψ i))))|}) +
      Real.sqrt (Q.time.slabLength first)*‖initial‖)) ↔
      PlaneNVBCitedUniformAugmentedInternal (a:=a) p k Cstb Cg Cr := by
  constructor
  · rintro ⟨γ,h⟩
    refine ⟨γ,?_⟩
    intro T Q hadm hproj
    exact (planeNVB_physical_augmented_iff_internal Q p k γ.val).mp (h Q hadm hproj)
  · rintro ⟨γ,h⟩
    refine ⟨γ,?_⟩
    intro T Q hadm hproj
    exact (planeNVB_physical_augmented_iff_internal Q p k γ.val).mpr (h Q hadm hproj)

end SpaceTimeOptimality.Optimality
