module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetFluxIBPInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellResidualGlobalPairingInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBLocalDualRieszBoundInternal

/-! Physical cell residuals and splitting of the global weak pairing across a
two-triangle patch. All volume measures are restricted planar Lebesgue measure. -/

@[expose] public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology RealInnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem cell_interior_ae (t : TwoDimNVBTriangle) :
    interior t.triangle.closedInterior =ᵐ[volume] t.triangle.closedInterior := by
  apply interior_ae_eq_of_null_frontier
  exact (t.triangle.convexHull_eq_closedInterior ▸ convex_convexHull ℝ (range t.triangle.points)).addHaar_frontier volume

theorem PlaneNVBMeshV2.facetResidual_split_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (n : Fin M.val.leafNodes.length) (i : Fin 3) (k : M.facetNeighborsInternal n i)
    (F : NVBPlane→ℝ) (hf : Integrable F (volume.restrict (Ω : Set NVBPlane))) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
    let T := t.triangle.closedInterior
    let V := v.triangle.closedInterior
    (∀ᵐ x ∂volume.restrict (Ω : Set NVBPlane),x∉T∪V → F x=0) →
    (∫ x in (Ω : Set NVBPlane),F x)=(∫ x in T,F x)+(∫ x in V,F x) := by
  intro t v T V hs
  let η := volume.restrict (Ω : Set NVBPlane)
  have hμ (m : Fin M.val.leafNodes.length) :
      η.restrict (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior =
        volume.restrict (a.nodeTriangle (M.val.leafNodes.get m)).triangle.closedInterior := by
    let s := a.nodeTriangle (M.val.leafNodes.get m)
    have ha := cell_interior_ae s
    calc
      _ = η.restrict (interior s.triangle.closedInterior) :=
        Measure.restrict_congr_set (ha.symm.filter_mono (ae_mono Measure.restrict_le_self))
      _ = volume.restrict (interior s.triangle.closedInterior) := Measure.restrict_restrict_of_subset
        (M.cell_interior_nonempty_subset_domain_internal _ (List.get_mem ..)).2
      _ = _ := Measure.restrict_congr_set ha
  have dis : AEDisjoint η T V := by
    have hfront : T∩V⊆frontier T := by
      intro x hx
      rw [frontier, t.triangle.isClosed_closedInterior.closure_eq]
      refine ⟨hx.1,?_⟩
      intro hi
      have he := (M.facetNeighbors_intersection_internal n i k.val k.property).1 ▸ hx
      have h0 := t.facetBasis_coord_face_internal i x he
      have hpos : interior T={y | ∀ k,0<t.facetBasisInternal.coord k y} :=
        (congrArg interior t.triangle.convexHull_eq_closedInterior.symm).trans t.facetBasisInternal.interior_convexHull
      exact (ne_of_gt ((hpos ▸ hi : x∈{y | ∀ k,0<t.facetBasisInternal.coord k y}) i)) h0
    have hz : volume (frontier T)=0 :=
      (t.triangle.convexHull_eq_closedInterior ▸ convex_convexHull ℝ (range t.triangle.points)).addHaar_frontier volume
    exact measure_mono_null hfront (Measure.restrict_le_self.absolutelyContinuous hz)
  calc
    _ = ∫ x in T∪V,F x ∂η := (setIntegral_eq_integral_of_ae_compl_eq_zero hs).symm
    _ = (∫ x in T,F x ∂η)+(∫ x in V,F x ∂η) :=
      setIntegral_union₀ dis v.triangle.isClosed_closedInterior.measurableSet.nullMeasurableSet hf.integrableOn hf.integrableOn
    _ = _ := by rw [hμ n,hμ k.val.1]

/-- The actual cell residual for an FE state and two global pivot values. -/
noncomputable def PlaneNVBMeshV2.facetCellResidualInternal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {m : ℕ // 1≤m})
    (n : Fin M.val.leafNodes.length) (b : planeNVBConformingFESubmoduleInternal p M)
    (f d : SpatialL2 ⟨2,by decide⟩ Ω) :
    Lp ℝ 2 (volume.restrict (a.nodeTriangle (M.val.leafNodes.get n)).triangle.closedInterior) :=
  M.cellL2RestrictionInternal _ (List.get_mem M.val.leafNodes n) f -
    M.cellL2RestrictionInternal _ (List.get_mem M.val.leafNodes n) d +
    M.cellCoordinateLaplacianLp_internal p _ (List.get_mem M.val.leafNodes n) b

/-- The genuine dual residual before using the continuous heat equation. -/
noncomputable def planeNVBFacetDualResidualInternal (Ω : Opens NVBPlane)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (f d : SpatialL2 ⟨2,by decide⟩ Ω)
    (b : SpatialH10 ⟨2,by decide⟩ Ω) : SpatialH10Dual ⟨2,by decide⟩ Ω :=
  spatialGelfandPivotCLMInternal ⟨2,by decide⟩ Ω f - spatialGelfandPivotCLMInternal ⟨2,by decide⟩ Ω d -
    heatVariationalLaplacianInternal ⟨2,by decide⟩ Ω b

theorem PlaneNVBMeshV2.facetResidual_cellBalance_internal
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {m : ℕ // 1≤m})
    (n : Fin M.val.leafNodes.length) (b : planeNVBConformingFESubmoduleInternal p M)
    (f d : SpatialL2 ⟨2,by decide⟩ Ω) (w : SpatialH10 ⟨2,by decide⟩ Ω) (ψ : NVBPlane→ℝ) :
    let t := a.nodeTriangle (M.val.leafNodes.get n)
    let μ := volume.restrict t.triangle.closedInterior
    let q := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n) b).val
    let R := M.facetCellResidualInternal p n b f d
    let F : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := f
    let D : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := d
    let W : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := w.value.val
    let B : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,by decide⟩ Ω b.val
    let G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,by decide⟩ Ω w
    (⇑W =ᵐ[μ] ψ) → (⇑G =ᵐ[μ] gradient ψ) →
    (∫ x,R x*ψ x ∂μ) = planeNVBFacetFluxCellIntegralInternal t q ψ +
      ∫ x,(F x-D x)*W x-inner ℝ (B x) (G x) ∂μ := by
  intro t μ q R F D W B G hw hg
  let z := M.val.leafNodes.get n
  have hz : z∈M.val.leafNodes := List.get_mem ..
  have hμ : μ ≤ volume.restrict (Ω : Set NVBPlane) := a.searchCellMeasure_le_domain_internal z
  let ft := M.cellL2RestrictionInternal z hz f
  let dt := M.cellL2RestrictionInternal z hz d
  let Δ := M.cellCoordinateLaplacianLp_internal p z hz b
  have hr : ⇑R =ᵐ[μ] fun x => F x-D x+MvPolynomial.eval (fun j => x j) (heatCellCoordinateLaplacianInternal 2 q) := by
    filter_upwards [Lp.coeFn_add (ft-dt) Δ,Lp.coeFn_sub ft dt,M.cellL2Restriction_ae_internal z hz f,
      M.cellL2Restriction_ae_internal z hz d,M.cellCoordinateLaplacianLp_ae_internal p z hz b] with x h₁ h₂ hf hd hΔ
    change (ft-dt+Δ) x=_
    change ft x=F x at hf
    change dt x=D x at hd
    change Δ x=_ at hΔ
    change (ft-dt+Δ) x=(ft-dt) x+Δ x at h₁
    change (ft-dt) x=ft x-dt x at h₂
    rw [h₁,h₂,hf,hd,hΔ]
  have hb := planeNVBCell_FE_gradient_ae_internal M p z hz b
  change ⇑B =ᵐ[volume.restrict (interior t.triangle.closedInterior)] TwoDimNVBTriangle.searchCellGradientValueInternal q at hb
  rw [Measure.restrict_congr_set (cell_interior_ae t)] at hb
  have hψ : MemLp ψ 2 μ := (memLp_congr_ae hw).mp ((Lp.memLp W).mono_measure hμ)
  have hG : MemLp (gradient ψ) 2 μ := (memLp_congr_ae hg).mp ((Lp.memLp G).mono_measure hμ)
  let dp (j : Fin 2) (x : NVBPlane) := MvPolynomial.eval (fun k => x k) (MvPolynomial.pderiv j q)
  let dd (j : Fin 2) (x : NVBPlane) := MvPolynomial.eval (fun k => x k) (MvPolynomial.pderiv j (MvPolynomial.pderiv j q))
  let E (j : Fin 2) (x : NVBPlane) := ψ x*dd j x+dp j x*(gradient ψ x) j
  have hE j : Integrable (E j) μ := by
    have hp := heatSimplexPolynomial_memLp_internal 2 t.triangle (MvPolynomial.pderiv j q)
    have hpp := heatSimplexPolynomial_memLp_internal 2 t.triangle (MvPolynomial.pderiv j (MvPolynomial.pderiv j q))
    exact (hψ.integrable_mul hpp).add (hp.integrable_mul ((PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 2 => ℝ) j).comp_memLp' hG))
  have hI : Integrable (fun x => (F x-D x)*W x-inner ℝ (B x) (G x)) μ :=
    ((((Lp.memLp F).sub (Lp.memLp D)).integrable_mul (Lp.memLp W)).sub (L2.integrable_inner (𝕜:=ℝ) B G)).mono_measure hμ
  have hc : planeNVBFacetFluxCellIntegralInternal t q ψ=∫ x,∑ j : Fin 2,E j x ∂μ :=
    (integral_finsetSum _ (fun j _ => hE j)).symm
  rw [hc, ←integral_add (integrable_finsetSum _ (fun j _ => hE j)) hI]
  apply integral_congr_ae
  filter_upwards [hr,hw,hg,hb] with x hx hy hG hB
  have hLap : MvPolynomial.eval (fun j => x j) (heatCellCoordinateLaplacianInternal 2 q)=∑ j : Fin 2,dd j x := by
    change MvPolynomial.eval (fun k => x k) (∑ j : Fin 2,MvPolynomial.pderiv j (MvPolynomial.pderiv j q))=_
    rw [map_sum]
  rw [hx,hy,hG,hB,hLap]
  rw [PiLp.inner_apply]
  simp [Fin.sum_univ_two,E,dp,dd,TwoDimNVBTriangle.searchCellGradientValueInternal]
  ring

end SpaceTimeOptimality.Optimality
