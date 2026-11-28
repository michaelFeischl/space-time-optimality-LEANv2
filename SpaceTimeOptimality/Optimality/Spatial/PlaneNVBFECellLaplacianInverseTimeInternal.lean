module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFECellLaplacianInverseInternal
public import SpaceTimeOptimality.Optimality.Analytic.HeatPolynomialModuleEvalLpIocMap

/-! True Bochner L² inverse estimate for the cell Laplacians of an
arbitrary FE-valued temporal polynomial on a physical time slab. -/

public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

private theorem polynomialEnergy {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (b c : ℝ) (h : b<c) (P : PolynomialModule ℝ E) :
    ‖heatPolynomialModule_evalLp_Ioc_internal b c h P‖^2 =
      ∫ t in Ioc b c, ‖PolynomialModule.eval t P‖^2 := by
  rw [←real_inner_self_eq_norm_sq,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(heatPolynomialModule_eval_memLp_Ioc_internal P b c h).coeFn_toLp] with t he
  rw [real_inner_self_eq_norm_sq]
  exact congrArg (fun x : E => ‖x‖^2) he

/-- One constant bounds the whole area-weighted Laplacian energy on every
physical slab by the actual trial's L²(I;V) norm. The time polynomial can
have arbitrary degree, including all source slab trial polynomials. The constant is uniform over forests
with a common diameter-to-area bound. -/
theorem exists_shape_uniform_feCellLaplacianInverse_time
    (p : {q : ℕ // 1≤q}) (σ : ℝ) (hσ : 1≤σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
      [Fact (Bornology.IsBounded (Ω : Set NVBPlane))], a.HasShapeBound σ →
      ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount)
      (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M)),
      let S := planeNVBConformingFESubmoduleInternal p M
      let b := I.cut i.castSucc
      let c := I.cut i.succ
      let h := I.cut_strictMono i.castSucc_lt_succ
      (∑ l : Fin M.val.leafNodes.length,
        let n := M.val.leafNodes.get l
        volume.real (a.nodeTriangle n).triangle.closedInterior *
          ‖heatPolynomialModule_evalLp_Ioc_internal b c h
            (PolynomialModule.map ℝ (M.cellCoordinateLaplacianLp_internal p n (List.get_mem _ l)) B)‖^2) ≤
        C*‖heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ S.subtype B)‖^2 := by
  obtain ⟨C,hC,inv⟩ := exists_shape_uniform_feCellLaplacianInverse p σ hσ
  refine ⟨C,hC,?_⟩
  intro Ω r a bounded shape T I i M B S b c h
  let A (l : Fin M.val.leafNodes.length) := volume.real (a.nodeTriangle (M.val.leafNodes.get l)).triangle.closedInterior
  let L (l : Fin M.val.leafNodes.length) :=
    M.cellCoordinateLaplacianLp_internal p (M.val.leafNodes.get l) (List.get_mem _ l)
  let Q (l : Fin M.val.leafNodes.length) := PolynomialModule.map ℝ (L l) B
  let U := PolynomialModule.map ℝ S.subtype B
  let d (l : Fin M.val.leafNodes.length) (t : ℝ) := A l*‖PolynomialModule.eval t (Q l)‖^2
  have he (l : Fin M.val.leafNodes.length) : A l * ‖heatPolynomialModule_evalLp_Ioc_internal b c h (Q l)‖^2 =
      ∫ t in Ioc b c,d l t := by
    rw [polynomialEnergy,integral_const_mul]
  have hi (l : Fin M.val.leafNodes.length) : IntegrableOn (d l) (Ioc b c) volume :=
    ((heatPolynomialModule_eval_memLp_Ioc_internal (Q l) b c h).integrable_norm_pow (p:=2) (by decide)).const_mul (A l)
  have point (t : ℝ) : (∑ l,d l t) ≤ C * ‖PolynomialModule.eval t U‖^2 := by
    have bound := (inv a shape M (PolynomialModule.eval t B)).2
    have hu : PolynomialModule.eval t U=S.subtype (PolynomialModule.eval t B) :=
      PolynomialModule.eval_map ℝ S.subtype B t
    rw [hu]
    refine (Finset.sum_congr rfl (fun l _ => ?_)).trans_le bound
    change A l*‖PolynomialModule.eval t (Q l)‖^2=A l*‖L l (PolynomialModule.eval t B)‖^2
    rw [show PolynomialModule.eval t (Q l)=L l (PolynomialModule.eval t B) from PolynomialModule.eval_map ℝ (L l) B t]
  change (∑ l,A l*‖heatPolynomialModule_evalLp_Ioc_internal b c h (Q l)‖^2) ≤ C*‖heatPolynomialModule_evalLp_Ioc_internal b c h U‖^2
  simp_rw [he]
  rw [←integral_finsetSum _ (fun l _ => hi l),polynomialEnergy,←integral_const_mul]
  exact integral_mono (integrable_finsetSum _ (fun l _ => hi l))
    (((heatPolynomialModule_eval_memLp_Ioc_internal U b c h).integrable_norm_pow (p:=2) (by decide)).const_mul C)
    (fun t => by simpa only [Finset.sum_apply] using point t)

/-- One constant bounds the whole area-weighted Laplacian energy on every
physical slab by the actual trial's L²(I;V) norm. The time polynomial can
have arbitrary degree, including all source slab trial polynomials. -/
theorem PlaneNVBInitialV2.feCellLaplacianInverse_time_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {q : ℕ // 1≤q}) :
    ∃ C : ℝ, 0<C ∧ ∀ {T : {t : ℝ // 0<t}} (I : TimePartition T) (i : Fin I.slabCount)
      (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
      (B : PolynomialModule ℝ (planeNVBConformingFESubmoduleInternal p M)),
      let S := planeNVBConformingFESubmoduleInternal p M
      let b := I.cut i.castSucc
      let c := I.cut i.succ
      let h := I.cut_strictMono i.castSucc_lt_succ
      (∑ l : Fin M.val.leafNodes.length,
        let n := M.val.leafNodes.get l
        volume.real (a.nodeTriangle n).triangle.closedInterior *
          ‖heatPolynomialModule_evalLp_Ioc_internal b c h
            (PolynomialModule.map ℝ (M.cellCoordinateLaplacianLp_internal p n (List.get_mem _ l)) B)‖^2) ≤
        C*‖heatPolynomialModule_evalLp_Ioc_internal b c h (PolynomialModule.map ℝ S.subtype B)‖^2 := by
  let geometry := a.exists_shapeBound
  let bound := exists_shape_uniform_feCellLaplacianInverse_time p geometry.choose geometry.choose_spec.1
  exact ⟨bound.choose,bound.choose_spec.1,bound.choose_spec.2 a geometry.choose_spec.2⟩

end SpaceTimeOptimality.Optimality
