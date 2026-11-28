module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleContinuousInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBRawForestMeshV2CoverageInternal
public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Calculus.FDeriv.Measurable
public import Mathlib.Analysis.Convex.Measure

/-! Physical weak gradient of the single, globally Lipschitz facet patch
test, including its two polynomial pieces and the actual zero exterior. -/

public section

open Set Filter MeasureTheory TopologicalSpace Classical

open scoped Topology NNReal Polynomial

namespace SpaceTimeOptimality.Optimality

/-- Compact support gives finite physical energy for the whole-space
gradient of a globally Lipschitz scalar function. -/
theorem planeNVBFacetBubble_gradient_memLp_internal {ψ : NVBPlane → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (hc : HasCompactSupport ψ) :
    MemLp (gradient ψ) 2 volume := by
  let L := (InnerProductSpace.toDual ℝ NVBPlane).symm
  have hs : HasCompactSupport (gradient ψ) :=
    (hc.fderiv ℝ).comp_left (g:=L) (by simp [L])
  exact hs.memLp_of_bound (L.continuous.measurable.comp (measurable_fderiv ℝ ψ)).aestronglyMeasurable K
    (.of_forall fun x => by rw [gradient,LinearIsometryEquiv.norm_map]; exact norm_fderiv_le_of_lipschitz ℝ hψ)

/-- The derivative of the globally Lipschitz test is its distributional
gradient on every open set, against every compact smooth scalar test
and in every physical direction. -/
theorem planeNVBFacetBubble_gradient_weak_internal {ψ : NVBPlane → ℝ} {K : ℝ≥0}
    (hψ : LipschitzWith K ψ) (D : Opens NVBPlane) (φ : TestFunction D ℝ ⊤) (e : NVBPlane) :
    (∫ x in (D : Set NVBPlane),inner ℝ (gradient ψ x) e * φ x) =
      -(∫ x in (D : Set NVBPlane),ψ x * fderiv ℝ (φ : NVBPlane → ℝ) x e) := by
  obtain ⟨B,hB⟩ := φ.contDiff.lipschitzWith_of_hasCompactSupport φ.hasCompactSupport (by simp)
  have hi := hψ.integral_lineDeriv_mul_eq (μ:=volume) hB φ.hasCompactSupport e
  have he : (∫ x,lineDeriv ℝ ψ x e * φ x) = ∫ x,inner ℝ (gradient ψ x) e * φ x := by
    apply integral_congr_ae
    filter_upwards [hψ.ae_differentiableAt (μ:=volume)] with x hx
    rw [hx.lineDeriv_eq_fderiv,inner_gradient_left]
  have hd (x : NVBPlane) := (φ.contDiff.differentiable (by simp) x).lineDeriv_eq_fderiv (v:=-e)
  simp_rw [hd,map_neg,neg_mul,integral_neg] at hi
  have hleft : (∫ x in (D : Set NVBPlane),inner ℝ (gradient ψ x) e * φ x)=∫ x,inner ℝ (gradient ψ x) e * φ x := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    rw [image_eq_zero_of_notMem_tsupport (fun h => hx (φ.tsupport_subset h)),mul_zero]
  have hright : (∫ x in (D : Set NVBPlane),ψ x * fderiv ℝ (φ : NVBPlane → ℝ) x e)=∫ x,ψ x * fderiv ℝ (φ : NVBPlane → ℝ) x e := by
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro x hx
    simp [fderiv_of_notMem_tsupport ℝ (fun h => hx (φ.tsupport_subset h))]
  rw [hleft,hright,←he,hi]
  simp only [mul_comm]

private theorem triangle_ae_interior (t : TwoDimNVBTriangle) :
    interior t.triangle.closedInterior =ᵐ[volume] t.triangle.closedInterior := by
  have h : Convex ℝ t.triangle.closedInterior := by
    rw [←t.triangle.convexHull_eq_closedInterior]
    exact convex_convexHull _ _
  exact interior_ae_eq_of_null_frontier (h.addHaar_frontier volume)

/-- Exact classical polynomial gradients on the two open triangles and
zero off the closed patch give the whole-plane gradient almost everywhere. -/
theorem planeNVBFacetBubble_gradient_pieces_internal (t v : TwoDimNVBTriangle) (ψ f g : NVBPlane→ℝ)
    (ht : EqOn ψ f t.triangle.closedInterior) (hv : EqOn ψ g v.triangle.closedInterior)
    (hz : EqOn ψ 0 (t.triangle.closedInterior ∪ v.triangle.closedInterior)ᶜ) :
    gradient ψ =ᵐ[volume] fun x => if x∈interior t.triangle.closedInterior then gradient f x
      else if x∈interior v.triangle.closedInterior then gradient g x else 0 := by
  classical
  filter_upwards [triangle_ae_interior t,triangle_ae_interior v] with x h₁ h₂
  by_cases h : x∈interior t.triangle.closedInterior
  · rw [ite_eq_left h]
    have he : ψ=ᶠ[𝓝 x] f := Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp h) (fun _ hy => ht hy)
    exact he.gradient_eq
  by_cases h' : x∈interior v.triangle.closedInterior
  · rw [ite_eq_right h,ite_eq_left h']
    have he : ψ=ᶠ[𝓝 x] g := Filter.mem_of_superset (mem_interior_iff_mem_nhds.mp h') (fun _ hy => hv hy)
    exact he.gradient_eq
  have ho : x∈(t.triangle.closedInterior∪v.triangle.closedInterior)ᶜ := by
    rintro (hm|hm)
    · exact h (h₁.mpr hm)
    · exact h' (h₂.mpr hm)
  have he : ψ=ᶠ[𝓝 x] (fun _ => (0:ℝ)) :=
    Filter.mem_of_superset ((t.triangle.isClosed_closedInterior.union v.triangle.isClosed_closedInterior).isOpen_compl.mem_nhds ho) (fun _ hy => hz hy)
  rw [ite_eq_right h,ite_eq_right h']
  simpa [gradient] using he.gradient_eq

/-- The actual jump bubble and its physical dual-test identity.
The normal jump sees the same continuous representative on the edge,
while volume sees the two polynomial gradients almost everywhere. -/
theorem PlaneNVBMeshV2.facetFluxJump_weakGradient_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {m : ℕ // 1≤m}) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : M.facetNeighborsInternal n i) (u : planeNVBConformingFESubmoduleInternal p M) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
    let edge := t.triangle.faceOpposite i
    let patch := t.triangle.closedInterior ∪ v.triangle.closedInterior
    let ν := (μH[1]).restrict edge.closedInterior
    let jump := M.facetFluxJumpInternal p n i k u
    ∃ (P : ℝ[X]) (left : PlaneNVBFacetBubbleExtensionInternal t i (edge.points 0) (edge.points 1) P)
      (right : PlaneNVBFacetBubbleExtensionInternal v k.val.2 (edge.points 0) (edge.points 1) P)
      (ψ : NVBPlane → ℝ) (K : ℝ≥0) (G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane))),
      P.natDegree≤p.val-1 ∧ LipschitzWith K ψ ∧ HasCompactSupport ψ ∧ tsupport ψ⊆patch ∧
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) left.weighted) t.triangle.closedInterior ∧
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) right.weighted) v.triangle.closedInterior ∧
      EqOn ψ 0 (Ω : Set NVBPlane)ᶜ ∧ (⇑G =ᵐ[volume.restrict (Ω : Set NVBPlane)] gradient ψ) ∧
      (⇑G =ᵐ[volume.restrict (Ω : Set NVBPlane)] fun x =>
        if x∈interior t.triangle.closedInterior then gradient (fun y : NVBPlane => MvPolynomial.eval (fun j => y j) left.weighted) x
        else if x∈interior v.triangle.closedInterior then gradient (fun y : NVBPlane => MvPolynomial.eval (fun j => y j) right.weighted) x
        else 0) ∧
      (∀ (φ : TestFunction Ω ℝ ⊤) (e : NVBPlane),
        (∫ x in (Ω : Set NVBPlane),inner ℝ (G x) e * φ x) = -(∫ x in (Ω : Set NVBPlane),ψ x * fderiv ℝ (φ : NVBPlane → ℝ) x e)) ∧
      oneDimBubbleMassConstantInternal (p.val-1)*‖jump‖^2 ≤ ∫ y,jump y*ψ y ∂ν := by
  intro t v edge patch ν jump
  obtain ⟨P,left,right,ψ,K,hp,hL,_,hc,hs,hl,hr,ho,hf,_,hm⟩ := M.facetFluxJump_continuousBubble_internal p n i k u
  have hG := (planeNVBFacetBubble_gradient_memLp_internal hL hc).mono_measure
    (Measure.restrict_le_self (μ:=volume) (s:=(Ω : Set NVBPlane)))
  let G := hG.toLp (gradient ψ)
  have he : ⇑G =ᵐ[volume.restrict (Ω : Set NVBPlane)] gradient ψ := hG.coeFn_toLp
  have hsub (j : Fin M.val.leafNodes.length) : (a.nodeTriangle (M.val.leafNodes.get j)).triangle.closedInterior ⊆ closure (Ω : Set NVBPlane) := by
    rw [←M.val.leafNodes_closed_cells_cover]
    exact subset_iUnion₂_of_subset (M.val.leafNodes.get j) (List.get_mem ..) Subset.rfl
  have hΩ : interior patch⊆(Ω : Set NVBPlane) := by
    have hreg : interior (closure (Ω : Set NVBPlane))=(Ω : Set NVBPlane) := by
      rw [←a.closed_root_cells_eq_closure_domain]
      exact a.property.2.1.symm
    exact (interior_mono (union_subset (hsub n) (hsub k.val.1))).trans hreg.subset
  refine ⟨P,left,right,ψ,K,G,hp,hL,hc,hs,hl,hr,?_,he,he.trans (ae_restrict_of_ae (μ:=volume)
    (planeNVBFacetBubble_gradient_pieces_internal t v _ _ _ hl hr ho)),?_,hm⟩
  · intro x hx
    by_cases h : x∈patch
    · exact hf ⟨subset_closure h,fun h' => hx (hΩ h')⟩
    · exact ho h
  · intro φ e
    exact (integral_congr_ae (he.mono fun x h => congrArg (fun z => inner ℝ z e * φ x) h)).trans
      (planeNVBFacetBubble_gradient_weak_internal hL Ω φ e)

end SpaceTimeOptimality.Optimality
