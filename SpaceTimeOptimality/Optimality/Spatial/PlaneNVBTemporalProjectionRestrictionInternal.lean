module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentInterfaceComparisonInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeSlabMeasureInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2InnerProductSpaceInstance
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellL2RestrictionInternal
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Orthogonal temporal polynomial projection commutes with a continuous linear
map of real Hilbert coefficient spaces, including actual physical cell restriction. -/

public section

open MeasureTheory Set TopologicalSpace
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]

omit [CompleteSpace E] [CompleteSpace F] in
/-- Coefficientwise continuous-linear mapping commutes with physical L² evaluation. -/
theorem heatPolynomialModule_evalLp_map_continuousLinear_internal
    (a b : ℝ) (hab : a < b) (A : E →L[ℝ] F) (P : PolynomialModule ℝ E) :
    heatPolynomialModule_evalLp_Ioc_internal a b hab (PolynomialModule.map ℝ A.toLinearMap P) =
      A.compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab P) := by
  apply Lp.ext
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal
      (PolynomialModule.map ℝ A.toLinearMap P) a b hab).coeFn_toLp,
    (heatPolynomialModule_eval_memLp_Ioc_internal P a b hab).coeFn_toLp,
    A.coeFn_compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab P)] with t hm hp hA
  exact hm.trans ((PolynomialModule.eval_map ℝ A.toLinearMap P t).trans
    ((congrArg A hp.symm).trans hA.symm))

/-- The pointwise L² lift has the pointwise lift of the Hilbert adjoint as adjoint. -/
theorem heatLp_comp_continuousLinear_inner_internal
    {α : Type*} [MeasurableSpace α] (μ : Measure α) (A : E →L[ℝ] F)
    (u : Lp E 2 μ) (v : Lp F 2 μ) :
    ⟪A.compLp u,v⟫_ℝ = ⟪u,A.adjoint.compLp v⟫_ℝ := by
  rw [MeasureTheory.L2.inner_def,MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [A.coeFn_compLp u,A.adjoint.coeFn_compLp v] with t hu hv
  rw [hu,hv]
  exact (A.adjoint_inner_right (u t) (v t)).symm

/-- Every all-test temporal projection is transported to the full local projection. -/
theorem heatTimeMomentOn_map_continuousLinear_internal
    (a b : ℝ) (hab : a < b) (k : ℕ) (A : E →L[ℝ] F)
    (g : Lp E 2 (volume.restrict (Ioc a b))) (P : PolynomialModule ℝ E)
    (hP : IsHeatTimeMomentOnInternal a b hab k g P) :
    IsHeatTimeMomentOnInternal a b hab k (A.compLp g)
      (PolynomialModule.map ℝ A.toLinearMap P) := by
  constructor
  · intro n hn
    change A (P.coeff n)=0
    rw [hP.1 n hn,map_zero]
  · intro Q hQ
    let Q' := PolynomialModule.map ℝ A.adjoint.toLinearMap Q
    have hQ' (n : ℕ) (hn : k<n) : Q'.coeff n=0 := by
      change A.adjoint (Q.coeff n)=0
      rw [hQ n hn,map_zero]
    rw [heatPolynomialModule_evalLp_map_continuousLinear_internal]
    rw [← show A.compLp (g-heatPolynomialModule_evalLp_Ioc_internal a b hab P) =
        A.compLp g-A.compLp (heatPolynomialModule_evalLp_Ioc_internal a b hab P) from
      map_sub (A.compLpₗ 2 (volume.restrict (Ioc a b))) _ _]
    rw [heatLp_comp_continuousLinear_inner_internal,
      ← heatPolynomialModule_evalLp_map_continuousLinear_internal]
    exact hP.2 Q' hQ'

/-- For arbitrary L² data both unique projected polynomials are completely
characterized, and the projected polynomial and remainder commute with A. -/
theorem heatTemporalProjection_continuousLinear_exists_internal
    (a b : ℝ) (hab : a < b) (k : ℕ) (A : E →L[ℝ] F)
    (g : Lp E 2 (volume.restrict (Ioc a b))) :
    let LE := heatPolynomialModule_evalLp_Ioc_internal (E := E) a b hab
    let LF := heatPolynomialModule_evalLp_Ioc_internal (E := F) a b hab
    ∃ P : PolynomialModule ℝ E, ∃ Q : PolynomialModule ℝ F,
      (∀ S : PolynomialModule ℝ E,
        ((∀ n,k<n → S.coeff n=0) ∧
          (∀ U : PolynomialModule ℝ E, (∀ n,k<n → U.coeff n=0) →
            ⟪g-LE S,LE U⟫_ℝ=0)) ↔ S=P) ∧
      (∀ S : PolynomialModule ℝ F,
        ((∀ n,k<n → S.coeff n=0) ∧
          (∀ U : PolynomialModule ℝ F, (∀ n,k<n → U.coeff n=0) →
            ⟪A.compLp g-LF S,LF U⟫_ℝ=0)) ↔ S=Q) ∧
      Q=PolynomialModule.map ℝ A.toLinearMap P ∧
      LF Q=A.compLp (LE P) ∧
      A.compLp (g-LE P)=A.compLp g-LF Q := by
  intro LE LF
  obtain ⟨P,hP,hunique⟩ := heatTimeMomentOn_existsUnique_internal a b hab k g
  let Q := PolynomialModule.map ℝ A.toLinearMap P
  have hQ : IsHeatTimeMomentOnInternal a b hab k (A.compLp g) Q :=
    heatTimeMomentOn_map_continuousLinear_internal a b hab k A g P hP
  have hQU := heatTimeMomentOn_existsUnique_internal a b hab k (A.compLp g)
  have hmap : LF Q=A.compLp (LE P) :=
    heatPolynomialModule_evalLp_map_continuousLinear_internal a b hab A P
  refine ⟨P,Q,?_,?_,rfl,hmap,?_⟩
  · intro S
    change IsHeatTimeMomentOnInternal a b hab k g S ↔ S=P
    exact ⟨fun hS => hunique S hS,fun he => he.symm ▸ hP⟩
  · intro S
    change IsHeatTimeMomentOnInternal a b hab k (A.compLp g) S ↔ S=Q
    exact ⟨fun hS => hQU.unique hS hQ,fun he => he.symm ▸ hQ⟩
  · rw [hmap]
    exact map_sub (A.compLpₗ 2 (volume.restrict (Ioc a b))) _ _

/-- Actual cell restriction commutes with the temporal projection of the same
original global physical L² load. All projection properties are stated explicitly;
slab measure domination and both Hilbert-space projections are supplied internally. -/
theorem planeNVBTemporalProjection_cellRestriction_exists_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    {T : {t : ℝ // 0<t}} (I : TimePartition T)
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (i : Fin I.slabCount) (n : Fin M.val.leafNodes.length)
    (f : Lp (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) 2 (volume.restrict (Ioo 0 T.val)))
    (k : ℕ) :
    let μ := volume.restrict (Ioc (I.cut i.castSucc) (I.cut i.succ))
    let hμ : μ ≤ volume.restrict (Ioo 0 T.val) := by
      change volume.restrict (I.slab i) ≤ volume.restrict (Ioo 0 T.val)
      rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T I i]
      exact heatTimeSlabMeasure_le_global_internal T I i
    let fI := ((Lp.memLp f).mono_measure hμ).toLp f
    let R := M.cellL2RestrictionInternal (M.val.leafNodes.get n) (List.get_mem _ n)
    let LG := heatPolynomialModule_evalLp_Ioc_internal
      (E := SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω)
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
    let LC := heatPolynomialModule_evalLp_Ioc_internal
      (E := Lp ℝ 2 (volume.restrict (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior))
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ)
    ∃ P : PolynomialModule ℝ (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
    ∃ Q : PolynomialModule ℝ
      (Lp ℝ 2 (volume.restrict (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior)),
      (∀ S : PolynomialModule ℝ (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
        ((∀ m,k<m → S.coeff m=0) ∧
          (∀ U : PolynomialModule ℝ (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω),
            (∀ m,k<m → U.coeff m=0) → ⟪fI-LG S,LG U⟫_ℝ=0)) ↔ S=P) ∧
      (∀ S : PolynomialModule ℝ
          (Lp ℝ 2 (volume.restrict (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior)),
        ((∀ m,k<m → S.coeff m=0) ∧
          (∀ U : PolynomialModule ℝ
              (Lp ℝ 2 (volume.restrict (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior)),
            (∀ m,k<m → U.coeff m=0) → ⟪R.compLp fI-LC S,LC U⟫_ℝ=0)) ↔ S=Q) ∧
      Q=PolynomialModule.map ℝ R.toLinearMap P ∧
      LC Q=R.compLp (LG P) ∧
      R.compLp (fI-LG P)=R.compLp fI-LC Q ∧
      (∀ᵐ t ∂μ, fI t=f t) ∧
      (∀ᵐ t ∂μ, (R.compLp fI t : NVBPlane → ℝ) =ᵐ[
        volume.restrict (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior]
        (show Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) from f t)) := by
  intro μ hμ fI R LG LC
  let : CompleteSpace (SpatialL2 ⟨2,Nat.zero_lt_succ 1⟩ Ω) := by
    unfold SpatialL2
    infer_instance
  obtain ⟨P,Q,hP,hQ,hmap,heval,hrem⟩ :=
    heatTemporalProjection_continuousLinear_exists_internal
      (I.cut i.castSucc) (I.cut i.succ) (I.cut_strictMono i.castSucc_lt_succ) k R fI
  have hfI : ∀ᵐ t ∂μ, fI t=f t := ((Lp.memLp f).mono_measure hμ).coeFn_toLp
  refine ⟨P,Q,hP,hQ,hmap,heval,hrem,hfI,?_⟩
  filter_upwards [R.coeFn_compLp fI,hfI] with t hr ht
  rw [hr,ht]
  exact M.cellL2Restriction_ae_internal (M.val.leafNodes.get n) (List.get_mem _ n) (f t)


end SpaceTimeOptimality.Optimality
