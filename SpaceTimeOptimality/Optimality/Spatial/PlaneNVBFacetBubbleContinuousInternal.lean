module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleCoordinateInternal
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! The actual weighted physical jump polynomials glue to a globally
Lipschitz, compactly supported test on the two-triangle patch. -/

public section

open Set MeasureTheory TopologicalSpace Polynomial

open scoped NNReal

namespace SpaceTimeOptimality.Optimality

private theorem endpoint_ne {t : TwoDimNVBTriangle} {i a : Fin 3}
    (h : t.triangle.points a∈range (t.triangle.faceOpposite i).points) : i≠a := by
  rw [Affine.Simplex.range_faceOpposite_points] at h
  obtain ⟨j,hj,eqv⟩ := h
  have ej := t.triangle.independent.injective eqv
  exact (ej ▸ (show j≠i from hj)).symm

private theorem coordinate_match (t v : TwoDimNVBTriangle) (a c b d : Fin 3)
    (h : t.triangle.points b=v.triangle.points d) (he : (b=a) ↔ (d=c)) :
    t.facetBasisInternal.coord a (t.triangle.points b)=v.facetBasisInternal.coord c (t.triangle.points b) := by
  conv_rhs => rw [h]
  change t.facetBasisInternal.coord a (t.facetBasisInternal b)=v.facetBasisInternal.coord c (v.facetBasisInternal d)
  rw [t.facetBasisInternal.coord_apply,v.facetBasisInternal.coord_apply]
  exact if_congr (eq_comm.trans (he.trans eq_comm)) rfl rfl

private theorem cutoff_lipschitz (P : ℝ[X]) (U V : NVBPlane→ℝ) {Ku Kv : ℝ≥0}
    (hU : LipschitzWith Ku U) (hV : LipschitzWith Kv V) :
    ∃ K, LipschitzWith K (fun x => let u := min 1 (max 0 (U x))
      let v := min 1 (max 0 (V x))
      u*v*P.eval v) := by
  let Y := fun z : ℝ×ℝ => z.1*z.2*P.eval z.2
  have hpol : ContDiff ℝ 1 P.eval := P.contDiff_aeval (𝕜:=ℝ) 1
  have hY : ContDiff ℝ 1 Y := (contDiff_fst.mul contDiff_snd).mul (hpol.comp contDiff_snd)
  let S := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  obtain ⟨C,hC⟩ := hY.contDiffOn.exists_lipschitzOnWith (by norm_num) ((convex_Icc _ _).prod (convex_Icc _ _))
    (isCompact_Icc.prod isCompact_Icc : IsCompact S)
  let H := fun x => (min 1 (max 0 (U x)),min 1 (max 0 (V x)))
  have hH : LipschitzWith (max Ku Kv) H := ((hU.const_max 0).const_min 1).prodMk ((hV.const_max 0).const_min 1)
  have hmem (x) : H x∈S :=
    ⟨⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩,⟨le_min zero_le_one (le_max_left ..),min_le_left ..⟩⟩
  exact ⟨_,lipschitzOnWith_univ.mp (hC.comp hH.lipschitzOnWith (fun x _ => hmem x))⟩

/-- The same physical polynomial test on both triangle interiors and
the common edge, zero on the exterior. The Lipschitz coefficient is a
property of this particular test, before any later norm scaling. -/
theorem PlaneNVBMeshV2.facetBubble_continuousPatch_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : M.facetNeighborsInternal n i) (P : ℝ[X]) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
    let edge := t.triangle.faceOpposite i
    let patch := t.triangle.closedInterior∪v.triangle.closedInterior
    ∀ (left : PlaneNVBFacetBubbleExtensionInternal t i (edge.points 0) (edge.points 1) P)
      (right : PlaneNVBFacetBubbleExtensionInternal v k.val.2 (edge.points 0) (edge.points 1) P),
    ∃ (ψ : NVBPlane→ℝ) (K : ℝ≥0), LipschitzWith K ψ ∧ Continuous ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ⊆patch ∧
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) left.weighted) t.triangle.closedInterior ∧
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) right.weighted) v.triangle.closedInterior ∧
      EqOn ψ 0 patchᶜ ∧ EqOn ψ 0 (frontier patch) := by
  intro t v edge patch left right
  obtain ⟨a₁,b₁,ea,eb,leftE,leftW⟩ := left.barycentric
  obtain ⟨a₂,b₂,ec,ed,rightE,rightW⟩ := right.barycentric
  have hmatch := ((M.facetNeighbors_mem_internal n i k.val).mp k.property).2
  have hinter := (M.facetNeighbors_intersection_internal n i k.val k.property).1
  let l := k.val.2
  have ea' : t.triangle.points a₁=v.triangle.points a₂ := ea.trans ec.symm
  have eb' : t.triangle.points b₁=v.triangle.points b₂ := eb.trans ed.symm
  have hne : edge.points 0≠edge.points 1 := edge.independent.injective.ne (by decide)
  have h₁ : a₁≠b₁ := fun h => hne (ea.symm.trans ((congrArg t.triangle.points h).trans eb))
  have h₂ : a₂≠b₂ := fun h => hne (ec.symm.trans ((congrArg v.triangle.points h).trans ed))
  have ha₁ : i≠a₁ := endpoint_ne (t:=t) (by rw [ea]; exact mem_range_self 0)
  have hb₁ : i≠b₁ := endpoint_ne (t:=t) (by rw [eb]; exact mem_range_self 1)
  have hm : range edge.points = range (v.triangle.faceOpposite l).points := hmatch
  have ha₂ : l≠a₂ := endpoint_ne (t:=v) (by rw [ec,←hm]; exact mem_range_self 0)
  have hb₂ : l≠b₂ := endpoint_ne (t:=v) (by rw [ed,←hm]; exact mem_range_self 1)
  obtain ⟨U,Ku,hU,u₁,u₂⟩ := t.facetBubble_coordinate_blend_internal i a₁ b₁ ha₁ hb₁ h₁
    (t.facetBasisInternal.coord a₁) (v.facetBasisInternal.coord a₂)
    (coordinate_match t v _ _ _ _ ea' (by simp)) (coordinate_match t v _ _ _ _ eb' (by simp [Ne.symm h₁,Ne.symm h₂]))
  obtain ⟨V,Kv,hV,v₁,v₂⟩ := t.facetBubble_coordinate_blend_internal i a₁ b₁ ha₁ hb₁ h₁
    (t.facetBasisInternal.coord b₁) (v.facetBasisInternal.coord b₂)
    (coordinate_match t v _ _ _ _ ea' (by simp [h₁,h₂])) (coordinate_match t v _ _ _ _ eb' (by simp))
  let ψ := fun x => let aa := min 1 (max 0 (U x))
                    let bb := min 1 (max 0 (V x))
                    aa*bb*P.eval bb
  obtain ⟨K,hK⟩ := cutoff_lipschitz P U V hU hV
  have hneg := t.facet_opposite_vertex_negative_internal v i l hmatch hinter
  have hside (x) := t.facet_coord_proportional_internal v i l hmatch x
  have clip {w : TwoDimNVBTriangle} {x : NVBPlane} (hx : x∈w.triangle.closedInterior) (a : Fin 3) :
      min 1 (max 0 (w.facetBasisInternal.coord a x))=w.facetBasisInternal.coord a x := by
    obtain ⟨h₀,h₁⟩ := w.facetBubble_coord_bounds_internal hx a
    rw [max_eq_right h₀,min_eq_right h₁]
  have hleft : EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) left.weighted) t.triangle.closedInterior := by
    intro x hx
    have h := (t.facetBubble_coord_bounds_internal hx i).1
    simp only [ψ,u₁ x h,v₁ x h,clip hx,leftW,leftE]
  have hright : EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) right.weighted) v.triangle.closedInterior := by
    intro x hx
    have h := (v.facetBubble_coord_bounds_internal hx l).1
    rw [hside] at h
    have hc : t.facetBasisInternal.coord i x≤0 := nonpos_of_mul_nonneg_right h hneg
    simp only [ψ,u₂ x hc,v₂ x hc,clip hx,rightW,rightE]
  have hz : EqOn ψ 0 patchᶜ := by
    intro x hx
    change x∉t.triangle.closedInterior∪v.triangle.closedInterior at hx
    obtain ⟨ht,hv⟩ := not_or.mp hx
    by_cases hi : 0≤t.facetBasisInternal.coord i x
    · simp only [ψ,u₁ x hi,v₁ x hi,t.facetBubble_clipped_outside_internal i a₁ b₁ ha₁ hb₁ h₁ x hi ht,zero_mul,Pi.zero_apply]
    · have hn := le_of_not_ge hi
      have hh : 0≤v.facetBasisInternal.coord l x := (hside x).symm ▸ mul_nonneg_of_nonpos_of_nonpos hneg.le hn
      simp only [ψ,u₂ x hn,v₂ x hn,v.facetBubble_clipped_outside_internal l a₂ b₂ ha₂ hb₂ h₂ x hh hv,zero_mul,Pi.zero_apply]
  have hc : IsCompact patch := t.triangle.isCompact_closedInterior.union v.triangle.isCompact_closedInterior
  have hsub : tsupport ψ⊆patch :=
    closure_minimal (fun x hx => by by_contra h; exact hx (hz h)) hc.isClosed
  have hfront : EqOn ψ 0 (frontier patch) := by
    intro x hx
    rw [frontier_eq_closure_inter_closure] at hx
    exact closure_minimal hz (isClosed_eq hK.continuous continuous_const) hx.2
  exact ⟨ψ,K,hK,hK.continuous,hc.of_isClosed_subset (isClosed_tsupport ψ) hsub,hsub,hleft,hright,hz,hfront⟩

/-- A single continuous compact patch function for the actual FE jump.
The reference degree and the arclength mass coefficient are unchanged. -/
theorem PlaneNVBMeshV2.facetFluxJump_continuousBubble_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (p : {m : ℕ // 1≤m}) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : M.facetNeighborsInternal n i) (u : planeNVBConformingFESubmoduleInternal p M) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
    let edge := t.triangle.faceOpposite i
    let patch := t.triangle.closedInterior∪v.triangle.closedInterior
    let μ := (μH[1]).restrict edge.closedInterior
    let jump := M.facetFluxJumpInternal p n i k u
    ∃ (P : ℝ[X]) (left : PlaneNVBFacetBubbleExtensionInternal t i (edge.points 0) (edge.points 1) P)
      (right : PlaneNVBFacetBubbleExtensionInternal v k.val.2 (edge.points 0) (edge.points 1) P)
      (ψ : NVBPlane→ℝ) (K : ℝ≥0), P.natDegree≤p.val-1 ∧ LipschitzWith K ψ ∧ Continuous ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ⊆patch ∧
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) left.weighted) t.triangle.closedInterior ∧
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) right.weighted) v.triangle.closedInterior ∧
      EqOn ψ 0 patchᶜ ∧ EqOn ψ 0 (frontier patch) ∧
      (⇑jump =ᵐ[μ] fun y => MvPolynomial.eval (fun j => y j) left.extension) ∧
      oneDimBubbleMassConstantInternal (p.val-1)*‖jump‖^2 ≤ ∫ y,jump y*ψ y ∂μ := by
  intro t v edge patch μ jump
  obtain ⟨P,hp,left,right,el,_,hm⟩ := M.facetFluxJump_bubbleExtensions_internal p n i k u
  obtain ⟨ψ,K,hL,hc,hK,hS,e₁,e₂,eo,ef⟩ := M.facetBubble_continuousPatch_internal n i k P left right
  refine ⟨P,left,right,ψ,K,hp,hL,hc,hK,hS,e₁,e₂,eo,ef,el,hm.trans_eq ?_⟩
  have he := (M.facetNeighbors_intersection_internal n i k.val k.property).1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem (μ:=μH[1]) edge.isClosed_closedInterior.measurableSet] with y hy
  have hy' : y∈t.triangle.closedInterior∩v.triangle.closedInterior := he.symm ▸ hy
  exact congrArg (jump y * ·) (e₁ hy'.1).symm

end SpaceTimeOptimality.Optimality
