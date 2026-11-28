module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleSmoothSpliceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleWeakGradientInternal
public import Mathlib.Analysis.Calculus.ContDiff.Polynomial

/-! Smooth interior-supported tests on a two-cell facet patch, agreeing
locally with its prescribed weighted extension away from the two frontiers. -/

public section

open Set Filter TopologicalSpace MeasureTheory Polynomial
open scoped Topology NNReal

namespace SpaceTimeOptimality.Optimality

private structure SmoothEndpoint (L f g : NVBPlane→ℝ) where
  U : NVBPlane→ℝ
  cont : Continuous U
  left : ∀ x,0≤L x → U x=f x
  right : ∀ x,L x≤0 → U x=g x
  q : ℕ→NVBPlane→ℝ
  K : ℝ≥0
  smooth : ∀ n,ContDiff ℝ (⊤ : ℕ∞) (q n)
  lip : ∀ n,LipschitzWith K (q n)
  range_bound : ∀ n x,0≤q n x ∧ q n x≤3
  trim : ∀ (n : ℕ) x,((n:ℝ)+1)*U x≤1 → q n x=0
  locally_eq : ∀ x,L x≠0 → 0<U x → U x<2 → ∀ᶠ n : ℕ in atTop,q n=ᶠ[𝓝 x] U

private theorem smooth_endpoint (t v : TwoDimNVBTriangle) (i a b j l : Fin 3)
    (hia : i≠a) (hib : i≠b) (hab : a≠b)
    (ha : t.facetBasisInternal.coord j (t.triangle.points a)=v.facetBasisInternal.coord l (t.triangle.points a))
    (hb : t.facetBasisInternal.coord j (t.triangle.points b)=v.facetBasisInternal.coord l (t.triangle.points b)) :
    Nonempty (SmoothEndpoint (t.facetBasisInternal.coord i) (t.facetBasisInternal.coord j) (v.facetBasisInternal.coord l)) := by
  let L := t.facetBasisInternal.coord i
  let f := t.facetBasisInternal.coord j
  let g := v.facetBasisInternal.coord l
  let c := f (t.triangle.points i)-g (t.triangle.points i)
  have hfg : f-g = c • L := by
    apply AffineMap.ext_on (t.triangle.affineSpan_eq_top (by simp [NVBPlane]))
    rintro _ ⟨m,rfl⟩
    change f (t.triangle.points m)-g (t.triangle.points m)=c*t.facetBasisInternal.coord i (t.facetBasisInternal m)
    rw [t.facetBasisInternal.coord_apply]
    rcases TwoDimNVBTriangle.facetBubble_three_indices_internal hia hib hab m with e|e|e
    · subst m; simp [c]
    · subst m; simp [f,g,hia,ha]
    · subst m; simp [f,g,hib,hb]
  have eqv x : f x-g x=c*L x := congrArg (fun F : NVBPlane→ᵃ[ℝ]ℝ => F x) hfg
  obtain ⟨Kg,hg⟩ := g.lipschitzWith_of_finiteDimensional
  obtain ⟨KL,hL⟩ := L.lipschitzWith_of_finiteDimensional
  obtain ⟨q,K,hs,hl,hr,ht,he⟩ := planeNVBFacetBubble_smoothSplice_internal g L c
    ((contDiff_barycentric_coord v.facetBasisInternal l).of_le (by simp)) ((contDiff_barycentric_coord t.facetBasisInternal i).of_le (by simp)) hg hL
  refine ⟨⟨_,hg.continuous.add (continuous_const.mul (continuous_const.max hL.continuous)),?_,?_,q,K,hs,hl,hr,ht,he⟩⟩
  · intro x hx
    change g x+c*max 0 (L x)=f x
    rw [max_eq_right hx]; linarith [eqv x]
  · intro x hx
    change g x+c*max 0 (L x)=g x
    rw [max_eq_left hx,mul_zero,add_zero]

private theorem match_coord (t v : TwoDimNVBTriangle) (a c b d : Fin 3)
    (h : t.triangle.points b=v.triangle.points d) (he : (b=a) ↔ (d=c)) :
    t.facetBasisInternal.coord a (t.triangle.points b)=v.facetBasisInternal.coord c (t.triangle.points b) := by
  conv_rhs => rw [h]
  change t.facetBasisInternal.coord a (t.facetBasisInternal b)=v.facetBasisInternal.coord c (v.facetBasisInternal d)
  rw [t.facetBasisInternal.coord_apply,v.facetBasisInternal.coord_apply]
  exact if_congr (eq_comm.trans (he.trans eq_comm)) rfl rfl

private theorem ne_of_on_edge {t : TwoDimNVBTriangle} {i a : Fin 3}
    (h : t.triangle.points a∈range (t.triangle.faceOpposite i).points) : i≠a := by
  rw [Affine.Simplex.range_faceOpposite_points] at h
  obtain ⟨j,hj,eqv⟩ := h
  exact (t.triangle.independent.injective eqv ▸ (show j≠i from hj)).symm

private theorem open_coord_pos (t : TwoDimNVBTriangle) {x : NVBPlane} (h : x∈interior t.triangle.closedInterior) (i : Fin 3) :
    0<t.facetBasisInternal.coord i x := by
  have he : interior t.triangle.closedInterior={y | ∀ j,0<t.facetBasisInternal.coord j y} :=
    (congrArg interior t.triangle.convexHull_eq_closedInterior.symm).trans t.facetBasisInternal.interior_convexHull
  exact (he ▸ h : x∈{y | ∀ j,0<t.facetBasisInternal.coord j y}) i

private theorem in_triangle (t : TwoDimNVBTriangle) (i a b : Fin 3) (hi : i≠a) (hj : i≠b) (hk : a≠b)
    (x : NVBPlane) (hx : 0≤t.facetBasisInternal.coord i x) (ha : 0≤t.facetBasisInternal.coord a x)
    (hb : 0≤t.facetBasisInternal.coord b x) : x∈t.triangle.closedInterior := by
  rw [←t.triangle.convexHull_eq_closedInterior]
  change x∈convexHull ℝ (range t.facetBasisInternal)
  rw [t.facetBasisInternal.convexHull_eq_nonneg_coord]
  intro m
  rcases TwoDimNVBTriangle.facetBubble_three_indices_internal hi hj hk m with e|e|e
  · exact e ▸ hx
  · exact e ▸ ha
  · exact e ▸ hb

private theorem ae_open_or_out (t : TwoDimNVBTriangle) :
    ∀ᵐ x ∂volume,x∈interior t.triangle.closedInterior ∨ x∉t.triangle.closedInterior := by
  have hc : Convex ℝ t.triangle.closedInterior := t.triangle.convexHull_eq_closedInterior ▸ convex_convexHull _ _
  filter_upwards [interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume)] with x hx
  exact or_not_of_imp hx.mpr

/-- Construct an actual simultaneous value/gradient approximation.
Every smooth test is supported compactly inside the open patch, with
value and Lipschitz bounds uniform in the approximation index. -/
theorem PlaneNVBMeshV2.facetBubble_smoothPatch_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length) (i : Fin 3)
    (k : M.facetNeighborsInternal n i) (P : ℝ[X]) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
    let edge := t.triangle.faceOpposite i
    let patch := t.triangle.closedInterior ∪ v.triangle.closedInterior
    ∀ (left : PlaneNVBFacetBubbleExtensionInternal t i (edge.points 0) (edge.points 1) P)
      (right : PlaneNVBFacetBubbleExtensionInternal v k.val.2 (edge.points 0) (edge.points 1) P)
      (ψ : NVBPlane→ℝ),
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) left.weighted) t.triangle.closedInterior →
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) right.weighted) v.triangle.closedInterior →
      EqOn ψ 0 patchᶜ →
      ∃ (φ : ℕ→TestFunction Ω ℝ ⊤) (A : ℝ) (K : ℝ≥0),
        (∀ n,tsupport (φ n)⊆interior patch) ∧ (∀ n x,‖φ n x‖≤A) ∧ (∀ n,LipschitzWith K (φ n)) ∧
        ∀ᵐ x ∂volume,∀ᶠ n : ℕ in atTop,⇑(φ n)=ᶠ[𝓝 x] ψ := by
  intro t v edge patch left right ψ hψt hψv hψo
  obtain ⟨a₁,b₁,ea,eb,leftE,leftW⟩ := left.barycentric
  obtain ⟨a₂,b₂,ec,ed,rightE,rightW⟩ := right.barycentric
  let l := k.val.2
  have hm : range edge.points = range (v.triangle.faceOpposite l).points :=
    ((M.facetNeighbors_mem_internal n i k.val).mp k.property).2
  have hinter := (M.facetNeighbors_intersection_internal n i k.val k.property).1
  have hneg := t.facet_opposite_vertex_negative_internal v i l hm hinter
  have hside x := t.facet_coord_proportional_internal v i l hm x
  have ea' := ea.trans ec.symm
  have eb' := eb.trans ed.symm
  have hne : edge.points 0≠edge.points 1 := edge.independent.injective.ne (by decide)
  have h₁ : a₁≠b₁ := fun h => hne (ea.symm.trans ((congrArg t.triangle.points h).trans eb))
  have h₂ : a₂≠b₂ := fun h => hne (ec.symm.trans ((congrArg v.triangle.points h).trans ed))
  have ha₁ : i≠a₁ := ne_of_on_edge (t:=t) (by rw [ea]; exact mem_range_self 0)
  have hb₁ : i≠b₁ := ne_of_on_edge (t:=t) (by rw [eb]; exact mem_range_self 1)
  have ha₂ : l≠a₂ := ne_of_on_edge (t:=v) (by rw [ec,←hm]; exact mem_range_self 0)
  have hb₂ : l≠b₂ := ne_of_on_edge (t:=v) (by rw [ed,←hm]; exact mem_range_self 1)
  obtain ⟨U⟩ := smooth_endpoint t v i a₁ b₁ a₁ a₂ ha₁ hb₁ h₁
    (match_coord t v _ _ _ _ ea' (by simp)) (match_coord t v _ _ _ _ eb' (by simp [h₁.symm,h₂.symm]))
  obtain ⟨V⟩ := smooth_endpoint t v i a₁ b₁ b₁ b₂ ha₁ hb₁ h₁
    (match_coord t v _ _ _ _ ea' (by simp [h₁,h₂])) (match_coord t v _ _ _ _ eb' (by simp))
  have hpos : {x | 0<U.U x} ∩ {x | 0<V.U x} ⊆ patch := by
    intro x hx
    by_cases h : 0≤t.facetBasisInternal.coord i x
    · exact Or.inl (in_triangle t i a₁ b₁ ha₁ hb₁ h₁ x h ((U.left x h) ▸ hx.1.le) ((V.left x h) ▸ hx.2.le))
    · have hn := le_of_not_ge h
      have hr : 0≤v.facetBasisInternal.coord l x := (hside x).symm ▸ mul_nonneg_of_nonpos_of_nonpos hneg.le hn
      exact Or.inr (in_triangle v l a₂ b₂ ha₂ hb₂ h₂ x hr ((U.right x hn) ▸ hx.1.le) ((V.right x hn) ▸ hx.2.le))
  have hopen : IsOpen ({x | 0<U.U x} ∩ {x | 0<V.U x}) := (isOpen_lt continuous_const U.cont).inter (isOpen_lt continuous_const V.cont)
  have hpc : IsCompact patch := t.triangle.isCompact_closedInterior.union v.triangle.isCompact_closedInterior
  have hΩ : interior patch ⊆ (Ω : Set NVBPlane) := by
    have hs (j : Fin M.val.leafNodes.length) : (a.nodeTriangle (M.val.leafNodes.get j)).triangle.closedInterior ⊆ closure (Ω : Set NVBPlane) := by
      rw [←M.val.leafNodes_closed_cells_cover]
      exact subset_iUnion₂_of_subset (M.val.leafNodes.get j) (List.get_mem ..) Subset.rfl
    have hr : interior (closure (Ω : Set NVBPlane))=(Ω : Set NVBPlane) :=
      (congrArg interior a.closed_root_cells_eq_closure_domain.symm).trans a.property.2.1.symm
    exact (interior_mono (union_subset (hs n) (hs k.val.1))).trans hr.subset
  let Y := fun z : ℝ×ℝ => z.1*z.2*P.eval z.2
  have hpoly : ContDiff ℝ (⊤ : ℕ∞) P.eval := P.contDiff_aeval (𝕜:=ℝ) _
  have hY : ContDiff ℝ (⊤ : ℕ∞) Y := (contDiff_fst.mul contDiff_snd).mul (hpoly.comp contDiff_snd)
  let S := Icc (0:ℝ) 3 ×ˢ Icc (0:ℝ) 3
  have hS : IsCompact S := isCompact_Icc.prod isCompact_Icc
  obtain ⟨C,hC⟩ := hY.contDiffOn.exists_lipschitzOnWith (by simp) ((convex_Icc _ _).prod (convex_Icc _ _)) hS
  let H (j : ℕ) x := (U.q j x,V.q j x)
  let F j x := Y (H j x)
  have hcomp j : ContDiff ℝ (⊤ : ℕ∞) (F j) := hY.comp ((U.smooth j).prodMk (V.smooth j))
  have hlip j : LipschitzWith (C*(max U.K V.K)) (F j) :=
    lipschitzOnWith_univ.mp (hC.comp ((U.lip j).prodMk (V.lip j)).lipschitzOnWith
      (fun x _ => ⟨U.range_bound j x,V.range_bound j x⟩))
  obtain ⟨A,hA⟩ := hS.exists_bound_of_continuousOn hY.continuous.continuousOn
  have hsup (j : ℕ) : tsupport (F j)⊆interior patch := by
    let N : ℝ := (j:ℝ)+1
    have hN : 0<N := by dsimp [N]; positivity
    have h : tsupport (F j)⊆{x | 1≤N*U.U x}∩{x | 1≤N*V.U x} := by
      apply closure_minimal _ ((isClosed_le continuous_const (continuous_const.mul U.cont)).inter
        (isClosed_le continuous_const (continuous_const.mul V.cont)))
      intro x hx
      constructor
      · change 1≤N*U.U x
        by_contra! hh
        exact hx (by simp [F,Y,H,U.trim j x hh.le])
      · change 1≤N*V.U x
        by_contra! hh
        exact hx (by simp [F,Y,H,V.trim j x hh.le])
    intro x hx
    apply (interior_maximal hpos hopen)
    exact ⟨pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (h hx).1) hN.le,
      pos_of_mul_pos_right (lt_of_lt_of_le zero_lt_one (h hx).2) hN.le⟩
  let φ (j : ℕ) : TestFunction Ω ℝ ⊤ := ⟨F j,hcomp j,hpc.of_isClosed_subset (isClosed_tsupport _) ((hsup j).trans interior_subset),(hsup j).trans hΩ⟩
  refine ⟨φ,A,_,hsup,(fun j x => hA (H j x) ⟨U.range_bound j x,V.range_bound j x⟩),hlip,?_⟩
  have hu (w : TwoDimNVBTriangle) {x} (hx : x∈interior w.triangle.closedInterior) (d : Fin 3) :
      w.facetBasisInternal.coord d x<2 := lt_of_le_of_lt (w.facetBubble_coord_bounds_internal (interior_subset hx) d).2 (by norm_num)
  filter_upwards [ae_open_or_out t,ae_open_or_out v] with x ht hv
  rcases ht with ht|ht
  · have hi := open_coord_pos t ht i
    have u := U.locally_eq x hi.ne' ((U.left x hi.le).symm ▸ open_coord_pos t ht a₁) ((U.left x hi.le).symm ▸ hu t ht a₁)
    have v' := V.locally_eq x hi.ne' ((V.left x hi.le).symm ▸ open_coord_pos t ht b₁) ((V.left x hi.le).symm ▸ hu t ht b₁)
    filter_upwards [u,v'] with j hj hk
    filter_upwards [hj,hk,isOpen_interior.mem_nhds ht] with y hy hz hin
    have hyi := (open_coord_pos t hin i).le
    change U.q j y*V.q j y*P.eval (V.q j y)=ψ y
    simp only [hy,hz,U.left y hyi,V.left y hyi,hψt (interior_subset hin),leftW,leftE]
  rcases hv with hv|hv
  · have hi := open_coord_pos v hv l
    have htneg (y) (hy : y∈interior v.triangle.closedInterior) : t.facetBasisInternal.coord i y<0 := by
      have h := open_coord_pos v hy l
      rw [hside] at h
      exact neg_of_mul_pos_right h hneg.le
    have hn := htneg x hv
    have u := U.locally_eq x hn.ne ((U.right x hn.le).symm ▸ open_coord_pos v hv a₂) ((U.right x hn.le).symm ▸ hu v hv a₂)
    have v' := V.locally_eq x hn.ne ((V.right x hn.le).symm ▸ open_coord_pos v hv b₂) ((V.right x hn.le).symm ▸ hu v hv b₂)
    filter_upwards [u,v'] with j hj hk
    filter_upwards [hj,hk,isOpen_interior.mem_nhds hv] with y hy hz hin
    change U.q j y*V.q j y*P.eval (V.q j y)=ψ y
    simp only [hy,hz,U.right y (htneg y hin).le,V.right y (htneg y hin).le,hψv (interior_subset hin),rightW,rightE]
  · apply Eventually.of_forall
    intro j
    have hx : x∈patchᶜ := fun h => h.elim ht hv
    have hz : F j =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun h => hx (interior_subset (hsup j h)))
    exact hz.trans (Filter.mem_of_superset (hpc.isClosed.isOpen_compl.mem_nhds hx) (fun _ hy => (hψo hy).symm))

end SpaceTimeOptimality.Optimality
