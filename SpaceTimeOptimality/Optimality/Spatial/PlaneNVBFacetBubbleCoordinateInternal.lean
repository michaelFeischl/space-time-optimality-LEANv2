module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleExtensionInternal
public import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-! A common endpoint coordinate on two half-planes is the maximum or
minimum of its two affine barycentric realizations. -/

public section

open Set

open scoped NNReal

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem facetBubble_three_indices_internal {i a b : Fin 3} (hia : i≠a) (hib : i≠b) (hab : a≠b)
    (j : Fin 3) : j=i ∨ j=a ∨ j=b := by
  by_contra! h
  have hcard := Finset.card_le_univ ({i,a,b,j} : Finset (Fin 3))
  simp [hia,hib,hab,h.1.symm,h.2.1.symm,h.2.2.symm] at hcard

private theorem affine_lipschitz (f : NVBPlane →ᵃ[ℝ] ℝ) :
    ∃ K, LipschitzWith K f := by
  let L : NVBPlane →L[ℝ] ℝ := LinearMap.toContinuousLinearMap f.linear
  refine ⟨‖L‖₊,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  change dist (f x) (f y)≤‖L‖*dist x y
  rw [dist_eq_norm,dist_eq_norm]
  change ‖f x -ᵥ f y‖≤_
  rw [← f.linear_apply_vsub]
  exact L.le_opNorm (x-y)

/-- Two affine functions agreeing at the endpoints of the facet have
a globally Lipschitz common coordinate which selects the correct
function on either closed half-plane, including the whole shared line. -/
theorem facetBubble_coordinate_blend_internal (t : TwoDimNVBTriangle) (i a b : Fin 3)
    (hia : i≠a) (hib : i≠b) (hab : a≠b)
    (f g : NVBPlane →ᵃ[ℝ] ℝ) (ha : f (t.triangle.points a)=g (t.triangle.points a))
    (hb : f (t.triangle.points b)=g (t.triangle.points b)) :
    ∃ (U : NVBPlane→ℝ) (K : ℝ≥0), LipschitzWith K U ∧
      (∀ x,0≤t.facetBasisInternal.coord i x → U x=f x) ∧
      (∀ x,t.facetBasisInternal.coord i x≤0 → U x=g x) := by
  let c := f (t.triangle.points i)-g (t.triangle.points i)
  have he : f-g=c • t.facetBasisInternal.coord i := by
    apply AffineMap.ext_on (t.triangle.affineSpan_eq_top (by simp [NVBPlane]))
    rintro _ ⟨j,rfl⟩
    change f (t.triangle.points j)-g (t.triangle.points j)=c*t.facetBasisInternal.coord i (t.facetBasisInternal j)
    rw [t.facetBasisInternal.coord_apply]
    rcases facetBubble_three_indices_internal hia hib hab j with e|e|e
    · subst j; simp [c]
    · subst j; simp [hia,ha]
    · subst j; simp [hib,hb]
  have eqv (x : NVBPlane) : f x-g x=c*t.facetBasisInternal.coord i x :=
    congrArg (fun L : NVBPlane→ᵃ[ℝ] ℝ => L x) he
  obtain ⟨Kf,hf⟩ := affine_lipschitz f
  obtain ⟨Kg,hg⟩ := affine_lipschitz g
  by_cases hc : 0≤c
  · refine ⟨(fun x => max (f x) (g x)),_,hf.max hg,?_,?_⟩
    · intro x hx; exact max_eq_left (sub_nonneg.mp ((eqv x).symm ▸ mul_nonneg hc hx))
    · intro x hx; exact max_eq_right (sub_nonpos.mp ((eqv x).symm ▸ mul_nonpos_of_nonneg_of_nonpos hc hx))
  · have hn := le_of_not_ge hc
    refine ⟨(fun x => min (f x) (g x)),_,hf.min hg,?_,?_⟩
    · intro x hx; exact min_eq_left (sub_nonpos.mp ((eqv x).symm ▸ mul_nonpos_of_nonpos_of_nonneg hn hx))
    · intro x hx; exact min_eq_right (sub_nonneg.mp ((eqv x).symm ▸ mul_nonneg_of_nonpos_of_nonpos hn hx))

theorem facetBubble_coord_bounds_internal (t : TwoDimNVBTriangle) {x : NVBPlane}
    (hx : x∈t.triangle.closedInterior) (i : Fin 3) : 0≤t.facetBasisInternal.coord i x ∧ t.facetBasisInternal.coord i x≤1 := by
  have h : t.triangle.closedInterior={x | ∀ j,0≤t.facetBasisInternal.coord j x} :=
    t.triangle.convexHull_eq_closedInterior.symm.trans t.facetBasisInternal.convexHull_eq_nonneg_coord
  rw [h] at hx
  exact ⟨hx i,(Finset.single_le_sum (f:=fun j => t.facetBasisInternal.coord j x) (fun j _ => hx j) (Finset.mem_univ i)).trans_eq
    (t.facetBasisInternal.sum_coord_apply_eq_one x)⟩

/-- In a triangle's own closed half-plane, vanishing of its clipped
endpoint-coordinate product covers every point outside the triangle. -/
theorem facetBubble_clipped_outside_internal (t : TwoDimNVBTriangle) (i a b : Fin 3)
    (hia : i≠a) (hib : i≠b) (hab : a≠b) (x : NVBPlane) (h : 0≤t.facetBasisInternal.coord i x)
    (hx : x∉t.triangle.closedInterior) :
    min 1 (max 0 (t.facetBasisInternal.coord a x)) * min 1 (max 0 (t.facetBasisInternal.coord b x))=0 := by
  have hc : t.triangle.closedInterior={x | ∀ j, 0≤t.facetBasisInternal.coord j x} :=
    t.triangle.convexHull_eq_closedInterior.symm.trans t.facetBasisInternal.convexHull_eq_nonneg_coord
  rw [hc] at hx
  change ¬∀ j, 0≤t.facetBasisInternal.coord j x at hx
  obtain ⟨j,hj⟩ := not_forall.mp hx
  rcases facetBubble_three_indices_internal hia hib hab j with rfl|rfl|rfl
  · exact (hj h).elim
  · simp [max_eq_left (le_of_not_ge hj)]
  · simp [max_eq_left (le_of_not_ge hj)]

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
