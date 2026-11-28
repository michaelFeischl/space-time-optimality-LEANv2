module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleZeroExtensionInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleGradientEnergyInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleResidualTestInternal

/-! The local or zero-extended Dirichlet test for every projected
polynomial cell residual, with its uniformly scaled weak-gradient norm. -/

public section

open Set Filter MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

theorem exists_shape_uniform_cellBubble_projectedH10Energy (p : ℕ) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ C : ℝ, 0<C ∧ ∀ {Ω : Set NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 Ω r), a.HasShapeBound σ → ∀ (z : PlaneNVBNode r),
      let t := a.nodeTriangle z
      let K := t.triangle.closedInterior
      ∀ (ρ : Lp ℝ 2 (volume.restrict K)), ρ∈(t.searchPolynomialMapInternal p).range →
      ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree≤p ∧
      ⇑ρ =ᵐ[volume.restrict K] (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) P) ∧
      ∀ (D : Opens NVBPlane), interior K ⊆ D → Bornology.IsBounded (D : Set NVBPlane) →
      ∃ (w : SpatialH10 ⟨2, by decide⟩ D)
        (v : Lp ℝ 2 (volume.restrict (D : Set NVBPlane)))
        (G : Lp NVBPlane 2 (volume.restrict (D : Set NVBPlane))),
        w.value.val=v ∧ w.gradient ⟨2, by decide⟩ D=G ∧
        ⇑v =ᵐ[volume.restrict (D : Set NVBPlane)] (interior K).indicator (fun x => t.cellBubbleInternal x*ρ x) ∧
        ⇑G =ᵐ[volume.restrict (D : Set NVBPlane)] (interior K).indicator
          (gradient (fun y => t.cellBubbleInternal y * MvPolynomial.eval (fun j => y j) P)) ∧
        volume.real K * ‖G‖^2 ≤ C * ‖ρ‖^2 := by
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_cellBubble_scaledGradient p σ hσ
  refine ⟨C,hC,?_⟩
  intro Ω r a hshape
  specialize h a hshape
  rintro z t K _ ⟨q,rfl⟩
  let ρ := t.searchPolynomialMapInternal p q
  let f := fun x : NVBPlane => MvPolynomial.eval (fun j => x j) q.val
  let b := fun x => t.cellBubbleInternal x*f x
  have eρ : ⇑ρ =ᵐ[volume.restrict K] f := t.searchPolynomialMap_ae_internal p q
  refine ⟨q.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property,eρ,?_⟩
  intro D hD hb
  have hK : MeasurableSet K := t.triangle.isClosed_closedInterior.measurableSet
  have eqv := ((ae_restrict_iff' hK).mp eρ).filter_mono
    (ae_mono (Measure.restrict_le_self (μ:=volume) (s:=(D : Set NVBPlane))))
  obtain ⟨w,v,G,h₁,h₂,ev,eG⟩ := t.cellBubble_h10_zeroExtension_internal f (TwoDimNVBTriangle.cellBubble_eval_smooth_internal q.val) D hD hb
  refine ⟨w,v,G,h₁,h₂,?_,eG,?_⟩
  · filter_upwards [ev,eqv] with x hx he
    by_cases hin : x∈interior K
    · rw [hx,indicator_of_mem hin,indicator_of_mem hin,he (interior_subset hin)]
    · rw [hx,indicator_of_notMem hin,indicator_of_notMem hin]
  · have he : ‖G‖^2 = ∫ x in interior K, ‖gradient b x‖^2 := by
      rw [← real_inner_self_eq_norm_sq G,L2.inner_def]
      have hmap : (∫ x,inner ℝ (G x) (G x) ∂volume.restrict (D : Set NVBPlane)) =
          ∫ x, (interior K).indicator (fun y => ‖gradient b y‖^2) x ∂volume.restrict (D : Set NVBPlane) := by
        apply integral_congr_ae
        filter_upwards [eG] with x hx
        change G x=(interior K).indicator (gradient b) x at hx
        rw [real_inner_self_eq_norm_sq,hx]
        by_cases hin : x∈interior K <;> simp [hin]
      rw [hmap,integral_indicator isOpen_interior.measurableSet,Measure.restrict_restrict_of_subset hD]
    have hconv : Convex ℝ K := by dsimp [K]; rw [← t.triangle.convexHull_eq_closedInterior]; exact convex_convexHull .. 
    have hmeasure : volume.restrict (interior K)=volume.restrict K :=
      Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hconv.addHaar_frontier volume))
    rw [he,hmeasure]
    have hn : ‖ρ‖^2=∫ x in K,f x^2 := by
      rw [← real_inner_self_eq_norm_sq ρ,L2.inner_def]
      apply integral_congr_ae
      filter_upwards [eρ] with x hx
      rw [real_inner_self_eq_norm_sq,hx,Real.norm_eq_abs,sq_abs]
    change _≤C*‖ρ‖^2
    rw [hn]
    exact h z q.val ((MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property)

theorem planeNVBCellBubble_projectedH10Energy_internal {Ω : Set NVBPlane} {r : ℕ}
    (a : PlaneNVBInitialV2 Ω r) (p : ℕ) :
    ∃ C : ℝ, 0<C ∧ ∀ (z : PlaneNVBNode r),
      let t := a.nodeTriangle z
      let K := t.triangle.closedInterior
      ∀ (ρ : Lp ℝ 2 (volume.restrict K)), ρ∈(t.searchPolynomialMapInternal p).range →
      ∃ P : MvPolynomial (Fin 2) ℝ, P.totalDegree≤p ∧
      ⇑ρ =ᵐ[volume.restrict K] (fun x : NVBPlane => MvPolynomial.eval (fun j => x j) P) ∧
      ∀ (D : Opens NVBPlane), interior K ⊆ D → Bornology.IsBounded (D : Set NVBPlane) →
      ∃ (w : SpatialH10 ⟨2, by decide⟩ D)
        (v : Lp ℝ 2 (volume.restrict (D : Set NVBPlane)))
        (G : Lp NVBPlane 2 (volume.restrict (D : Set NVBPlane))),
        w.value.val=v ∧ w.gradient ⟨2, by decide⟩ D=G ∧
        ⇑v =ᵐ[volume.restrict (D : Set NVBPlane)] (interior K).indicator (fun x => t.cellBubbleInternal x*ρ x) ∧
        ⇑G =ᵐ[volume.restrict (D : Set NVBPlane)] (interior K).indicator
          (gradient (fun y => t.cellBubbleInternal y * MvPolynomial.eval (fun j => y j) P)) ∧
        volume.real K * ‖G‖^2 ≤ C * ‖ρ‖^2 := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_cellBubble_projectedH10Energy p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
