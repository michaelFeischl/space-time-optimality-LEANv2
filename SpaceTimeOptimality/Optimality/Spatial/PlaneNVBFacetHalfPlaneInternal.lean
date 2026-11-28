module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetIncidenceInternal
public import Mathlib.Analysis.Normed.Affine.AddTorsorBases
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Centroid

/-! A physical triangle is locally a single closed half-plane at its
facet centroid. Two cells meeting precisely in that edge lie on opposite
sides, without an assumed mesh adjacency bound. -/

@[expose] public section

open Set Affine Filter
open scoped Topology

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

noncomputable def facetBasisInternal (t : TwoDimNVBTriangle) : AffineBasis (Fin 3) ℝ NVBPlane :=
  ⟨t.triangle.points,t.triangle.independent,t.triangle.affineSpan_eq_top (by simp [NVBPlane])⟩

theorem facetBasis_coord_centroid_internal (t : TwoDimNVBTriangle) (i j : Fin 3) :
    t.facetBasisInternal.coord j (t.triangle.faceOpposite i).centroid = if j=i then 0 else 1/2 := by
  let b := t.facetBasisInternal
  let S : Finset (Fin 3) := {i}ᶜ
  have hcard : S.card=2 := by simp [S,Finset.card_compl]
  have hne : S.Nonempty := Finset.card_pos.mp (by omega)
  have hcenter : (t.triangle.faceOpposite i).centroid=S.centroid ℝ b :=
    t.triangle.face_centroid_eq_centroid _
  rw [hcenter]
  by_cases hj : j=i
  · subst j
    rw [ite_eq_left rfl]
    exact b.coord_apply_combination_of_notMem (s:=S) (by simp [S]) (S.sum_centroidWeights_eq_one_of_nonempty ℝ hne)
  · rw [ite_eq_right hj]
    rw [show t.facetBasisInternal.coord j (S.centroid ℝ b)=(S.card : ℝ)⁻¹ from b.coord_apply_centroid (by simpa [S] using hj),hcard]
    norm_num

theorem facetBasis_coord_face_internal (t : TwoDimNVBTriangle) (i : Fin 3)
    (x : NVBPlane) (hx : x∈(t.triangle.faceOpposite i).closedInterior) :
    t.facetBasisInternal.coord i x=0 := by
  let F := t.triangle.faceOpposite i
  have hp : range F.points⊆(t.facetBasisInternal.coord i) ⁻¹' ({0}:Set ℝ) := by
    rw [Simplex.range_faceOpposite_points]
    rintro z ⟨j,hj,rfl⟩
    exact (t.facetBasisInternal.coord_apply i j).trans (ite_eq_right (Ne.symm hj))
  have ht := convexHull_min hp ((convex_singleton (0:ℝ)).affine_preimage (t.facetBasisInternal.coord i))
  rw [Simplex.convexHull_eq_closedInterior] at ht
  exact ht hx

theorem facetHalfPlane_eventually_internal (t : TwoDimNVBTriangle) (i : Fin 3) :
    ∀ᶠ x in 𝓝 (t.triangle.faceOpposite i).centroid,
      x∈t.triangle.closedInterior ↔ 0≤t.facetBasisInternal.coord i x := by
  let b := t.facetBasisInternal
  have hc (j : Fin 3) : ∀ᶠ x in 𝓝 (t.triangle.faceOpposite i).centroid, j≠i → 0<b.coord j x := by
    by_cases hj : j=i
    · exact Eventually.of_forall fun _ h => (h hj).elim
    have hpos : 0<b.coord j (t.triangle.faceOpposite i).centroid := by
      rw [t.facetBasis_coord_centroid_internal,ite_eq_right hj]
      norm_num
    exact ((continuous_barycentric_coord b j).continuousAt.eventually_mem (isOpen_Ioi.mem_nhds hpos)).mono fun _ h _ => h
  filter_upwards [eventually_all.mpr hc] with x hx
  have hset : t.triangle.closedInterior={x | ∀ j,0≤b.coord j x} :=
    t.triangle.convexHull_eq_closedInterior.symm.trans b.convexHull_eq_nonneg_coord
  rw [hset]
  refine ⟨fun h => h i,fun hi j => ?_⟩
  by_cases hj : j=i
  · exact hj ▸ hi
  · exact (hx j hj).le

/-- If two nonoverlapping full triangles own the same physical edge,
the opposite vertex of the first lies strictly outside the second's
closed half-plane at that edge. -/
theorem facet_opposite_vertex_negative_internal (t u : TwoDimNVBTriangle) (i j : Fin 3)
    (hF : range (t.triangle.faceOpposite i).points=range (u.triangle.faceOpposite j).points)
    (hinter : t.triangle.closedInterior∩u.triangle.closedInterior=(t.triangle.faceOpposite i).closedInterior) :
    u.facetBasisInternal.coord j (t.triangle.points i)<0 := by
  let z := (t.triangle.faceOpposite i).centroid
  let A := t.triangle.points i
  let L := AffineMap.lineMap (k:=ℝ) z A
  have hcenter : z=(u.triangle.faceOpposite j).centroid := Simplex.centroid_eq_of_range_eq hF
  have h0 (l : TwoDimNVBTriangle) (k : Fin 3) : l.facetBasisInternal.coord k (l.triangle.faceOpposite k).centroid=0 := by
    rw [l.facetBasis_coord_centroid_internal,ite_eq_left rfl]
  have hlt : Tendsto L (𝓝[>] 0) (𝓝 z) := by
    have h := (AffineMap.lineMap_continuous (p:=z) (q:=A) (R:=ℝ)).continuousAt (x:=0)
    simpa [L] using h.tendsto.mono_left (nhdsWithin_le_nhds (s:=Ioi 0))
  have hp (c : ℝ) : t.facetBasisInternal.coord i (L c)=c := by
    rw [show t.facetBasisInternal.coord i (L c)=_ from (t.facetBasisInternal.coord i).apply_lineMap _ _ _,
      show t.facetBasisInternal.coord i z=0 from h0 t i,show t.facetBasisInternal.coord i A=1 from (t.facetBasisInternal.coord_apply i i).trans (ite_eq_left rfl)]
    simp [AffineMap.lineMap_apply_module]
  have hq (c : ℝ) : u.facetBasisInternal.coord j (L c)=c*(u.facetBasisInternal.coord j A) := by
    rw [show u.facetBasisInternal.coord j (L c)=_ from (u.facetBasisInternal.coord j).apply_lineMap _ _ _,
      hcenter,h0]
    simp [AffineMap.lineMap_apply_module]
  by_contra! hn
  have hr := hlt.eventually (t.facetHalfPlane_eventually_internal i)
  have hs := hlt.eventually (show ∀ᶠ x in 𝓝 z, x∈u.triangle.closedInterior ↔ 0≤u.facetBasisInternal.coord j x by rw [hcenter]; exact u.facetHalfPlane_eventually_internal j)
  have hpos : ∀ᶠ c : ℝ in 𝓝[>] 0,0<c := self_mem_nhdsWithin
  obtain ⟨c,hc,ht,hu⟩ := (hpos.and (hr.and hs)).exists
  have hm : L c∈t.triangle.closedInterior∩u.triangle.closedInterior :=
    ⟨ht.mpr ((hp c).ge.trans' hc.le),hu.mpr ((hq c).ge.trans' (mul_nonneg hc.le hn))⟩
  rw [hinter] at hm
  exact hc.ne' ((hp c).symm.trans (t.facetBasis_coord_face_internal i _ hm))

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
