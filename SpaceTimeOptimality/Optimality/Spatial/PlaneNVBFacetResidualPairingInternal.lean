module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetResidualCellsInternal

/-! The actual global variational residual on the physical two-cell
Dirichlet face test, using the original pivot values. -/

public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology RealInnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem global_pair
    {Ω : Opens NVBPlane} {r : ℕ} {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r}
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))]
    (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (p : {m : ℕ // 1≤m})
    (n : Fin M.val.leafNodes.length) (i : Fin 3) (k : M.facetNeighborsInternal n i)
    (b : planeNVBConformingFESubmoduleInternal p M) (w : SpatialH10 ⟨2,by decide⟩ Ω) (ψ : NVBPlane→ℝ)
    (f d : SpatialL2 ⟨2,by decide⟩ Ω) :
    let S (m : Fin M.val.leafNodes.length) := a.nodeTriangle (M.val.leafNodes.get m)
    let T := (S n).triangle.closedInterior
    let V := (S k.val.1).triangle.closedInterior
    let μ := (μH[1]).restrict ((S n).triangle.faceOpposite i).closedInterior
    let q (m) := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes m) b).val
    let W : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := w.value.val
    let G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,by decide⟩ Ω w
    let jump := M.facetFluxJumpInternal p n i k b
    let R (m) := M.facetCellResidualInternal p m b f d
    let L : StrongDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
    tsupport ψ⊆T∪V → (⇑W =ᵐ[volume.restrict (Ω : Set NVBPlane)] ψ) →
    (⇑G =ᵐ[volume.restrict (Ω : Set NVBPlane)] gradient ψ) →
    (∫ x,jump x*ψ x ∂μ)=planeNVBFacetFluxCellIntegralInternal (S n) (q n) ψ +
      planeNVBFacetFluxCellIntegralInternal (S k.val.1) (q k.val.1) ψ →
    (∫ x,jump x*ψ x ∂μ)=(∫ x in T,R n x*ψ x)+(∫ x in V,R k.val.1 x*ψ x)-L w := by
  intro S T V μ q W G jump R L hs hw hg hflux
  let η := volume.restrict (Ω : Set NVBPlane)
  let F : Lp ℝ 2 η := f
  let D : Lp ℝ 2 η := d
  let B : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,by decide⟩ Ω b.val
  let E (x : NVBPlane) := (F x-D x)*W x-inner ℝ (B x) (G x)
  have hI : Integrable E η := (((Lp.memLp F).sub (Lp.memLp D)).integrable_mul (Lp.memLp W)).sub (L2.integrable_inner (𝕜:=ℝ) B G)
  have hzero : ∀ᵐ x ∂η,x∉T∪V → E x=0 := by
    filter_upwards [hw,hg] with x hx hy
    intro hn
    have ht : x∉tsupport ψ := fun h => hn (hs h)
    have hz : gradient ψ x=0 := by simp [gradient,fderiv_of_notMem_tsupport ℝ ht]
    simp [E,hx,hy,hz,image_eq_zero_of_notMem_tsupport ht]
  have hsplit := M.facetResidual_split_internal n i k E hI hzero
  have hl : L w=∫ x,E x ∂η := by
    have h := planeNVBGlobalResidual_action_eq_integrals_internal Ω f d b.val w
    change L w=(∫ x,F x*W x ∂η)-(∫ x,D x*W x ∂η)-∫ x,inner ℝ (B x) (G x) ∂η at h
    rw [h]
    symm
    change (∫ x,(F x-D x)*W x-inner ℝ (B x) (G x) ∂η)=_
    simp_rw [sub_mul]
    have hf : Integrable (fun x => F x*W x) η := (Lp.memLp F).integrable_mul (Lp.memLp W)
    have hd : Integrable (fun x => D x*W x) η := (Lp.memLp D).integrable_mul (Lp.memLp W)
    have hfd : Integrable (fun x => F x*W x-D x*W x) η := hf.sub hd
    exact (integral_sub hfd (L2.integrable_inner (𝕜:=ℝ) B G)).trans
      (congrArg (fun z => z-∫ x,inner ℝ (B x) (G x) ∂η) (integral_sub hf hd))
  have hcell (m : Fin M.val.leafNodes.length) :
      (∫ x in (S m).triangle.closedInterior,R m x*ψ x)=planeNVBFacetFluxCellIntegralInternal (S m) (q m) ψ+
        ∫ x in (S m).triangle.closedInterior,E x := by
    have hle := a.searchCellMeasure_le_domain_internal (M.val.leafNodes.get m)
    exact M.facetResidual_cellBalance_internal p m b f d w ψ (hw.filter_mono (ae_mono hle)) (hg.filter_mono (ae_mono hle))
  exact hflux.trans (by rw [hcell n,hcell k.val.1,hl,hsplit]; ring)

/-- The original load and FE state satisfy a signed identity on the
same actual test that realizes positive edge mass and both uniform
scaling bounds. The test is chosen before both load values. -/
theorem exists_shape_uniform_facetFluxJump_globalResidualPair (p : {m : ℕ // 1≤m}) (σ : ℝ) (hσ : 1 ≤ σ) :
    ∃ C : ℝ,0<C ∧ ∀ {Ω : Opens NVBPlane} {r : ℕ}
      (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r) [Fact (Bornology.IsBounded (Ω : Set NVBPlane))],
      a.HasShapeBound σ → ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length)
      (i : Fin 3) (k : M.facetNeighborsInternal n i) (b : planeNVBConformingFESubmoduleInternal p M),
      let t := a.nodeTriangle (M.val.leafNodes.get n)
      let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
      let T := t.triangle.closedInterior
      let V := v.triangle.closedInterior
      let patch := T∪V
      let h := Real.sqrt (volume.real T)
      let μ := (μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
      let qt := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n) b).val
      let qv := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes k.val.1) b).val
      let jump := M.facetFluxJumpInternal p n i k b
      ∃ (ψ : NVBPlane→ℝ) (w : SpatialH10 ⟨2,by decide⟩ Ω),
        let W : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := w.value.val
        let G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,by decide⟩ Ω w
        Continuous ψ ∧ tsupport ψ⊆patch ∧ EqOn ψ 0 patchᶜ ∧
        (⇑W =ᵐ[volume.restrict (Ω : Set NVBPlane)] ψ) ∧
        (⇑G =ᵐ[volume.restrict (Ω : Set NVBPlane)] gradient ψ) ∧
        ‖W‖^2 ≤ C*h*‖jump‖^2 ∧ h*‖G‖^2≤C*‖jump‖^2 ∧
        (∫ x,jump x*ψ x ∂μ)=planeNVBFacetFluxCellIntegralInternal t qt ψ+planeNVBFacetFluxCellIntegralInternal v qv ψ ∧
        oneDimBubbleMassConstantInternal (p.val-1)*‖jump‖^2≤(∫ x,jump x*ψ x ∂μ) ∧
        (∀ (f d : SpatialL2 ⟨2,by decide⟩ Ω),
          let R (m) := M.facetCellResidualInternal p m b f d
          let L : StrongDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
          (∫ x,jump x*ψ x ∂μ)=(∫ x in T,R n x*ψ x)+(∫ x in V,R k.val.1 x*ψ x)-L w) ∧
        ∃ wl : SpatialH10 ⟨2,by decide⟩ ⟨interior patch,isOpen_interior⟩,
          let Wl : Lp ℝ 2 (volume.restrict (interior patch)) := wl.value.val
          let Gl : Lp NVBPlane 2 (volume.restrict (interior patch)) := SpatialH10.gradient ⟨2,by decide⟩ ⟨interior patch,isOpen_interior⟩ wl
          (⇑Wl =ᵐ[volume.restrict (interior patch)] ψ) ∧
          (⇑Gl =ᵐ[volume.restrict (interior patch)] gradient ψ) ∧
          ‖Wl‖^2 ≤ C*h*‖jump‖^2 ∧ h*‖Gl‖^2≤C*‖jump‖^2 := by
  obtain ⟨C,hC,hmain⟩ := exists_shape_uniform_facetFluxJump_signedScaling p σ hσ
  refine ⟨C,hC,?_⟩
  intro Ω r a hb hshape
  specialize hmain a hshape
  intro M n i k b t v T V patch h μ qt qv jump
  obtain ⟨ψ,hc,hs,ho,hflux,hm,hdir⟩ := hmain M n i k b
  obtain ⟨w,W,G,eW,eG,hW,hG,hw,hg⟩ := hdir Ω (Or.inl rfl)
  obtain ⟨wl,Wl,Gl,eWl,eGl,hWl,hGl,hwl,hgl⟩ := hdir ⟨interior patch,isOpen_interior⟩ (Or.inr rfl)
  refine ⟨ψ,w,hc,hs,ho,eW ▸ hW,eG ▸ hG,eW ▸ hw,eG ▸ hg,hflux,hm,?_,wl,eWl ▸ hWl,eGl ▸ hGl,eWl ▸ hwl,eGl ▸ hgl⟩
  intro f d
  exact global_pair M p n i k b w ψ f d hs (eW ▸ hW) (eG ▸ hG) hflux

theorem PlaneNVBInitialV2.facetFluxJump_globalResidualPair_internal
    {Ω : Opens NVBPlane} {r : ℕ} (a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r)
    [Fact (Bornology.IsBounded (Ω : Set NVBPlane))] (p : {m : ℕ // 1≤m}) :
    ∃ C : ℝ,0<C ∧ ∀ (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a) (n : Fin M.val.leafNodes.length)
      (i : Fin 3) (k : M.facetNeighborsInternal n i) (b : planeNVBConformingFESubmoduleInternal p M),
      let t := a.nodeTriangle (M.val.leafNodes.get n)
      let v := a.nodeTriangle (M.val.leafNodes.get k.val.1)
      let T := t.triangle.closedInterior
      let V := v.triangle.closedInterior
      let patch := T∪V
      let h := Real.sqrt (volume.real T)
      let μ := (μH[1]).restrict (t.triangle.faceOpposite i).closedInterior
      let qt := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes n) b).val
      let qv := (M.cellPolynomialLinear_internal p _ (List.get_mem M.val.leafNodes k.val.1) b).val
      let jump := M.facetFluxJumpInternal p n i k b
      ∃ (ψ : NVBPlane→ℝ) (w : SpatialH10 ⟨2,by decide⟩ Ω),
        let W : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := w.value.val
        let G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,by decide⟩ Ω w
        Continuous ψ ∧ tsupport ψ⊆patch ∧ EqOn ψ 0 patchᶜ ∧
        (⇑W =ᵐ[volume.restrict (Ω : Set NVBPlane)] ψ) ∧
        (⇑G =ᵐ[volume.restrict (Ω : Set NVBPlane)] gradient ψ) ∧
        ‖W‖^2 ≤ C*h*‖jump‖^2 ∧ h*‖G‖^2≤C*‖jump‖^2 ∧
        (∫ x,jump x*ψ x ∂μ)=planeNVBFacetFluxCellIntegralInternal t qt ψ+planeNVBFacetFluxCellIntegralInternal v qv ψ ∧
        oneDimBubbleMassConstantInternal (p.val-1)*‖jump‖^2≤(∫ x,jump x*ψ x ∂μ) ∧
        (∀ (f d : SpatialL2 ⟨2,by decide⟩ Ω),
          let R (m) := M.facetCellResidualInternal p m b f d
          let L : StrongDual ℝ (SpatialH10 ⟨2,by decide⟩ Ω) := planeNVBFacetDualResidualInternal Ω f d b.val
          (∫ x,jump x*ψ x ∂μ)=(∫ x in T,R n x*ψ x)+(∫ x in V,R k.val.1 x*ψ x)-L w) ∧
        ∃ wl : SpatialH10 ⟨2,by decide⟩ ⟨interior patch,isOpen_interior⟩,
          let Wl : Lp ℝ 2 (volume.restrict (interior patch)) := wl.value.val
          let Gl : Lp NVBPlane 2 (volume.restrict (interior patch)) := SpatialH10.gradient ⟨2,by decide⟩ ⟨interior patch,isOpen_interior⟩ wl
          (⇑Wl =ᵐ[volume.restrict (interior patch)] ψ) ∧
          (⇑Gl =ᵐ[volume.restrict (interior patch)] gradient ψ) ∧
          ‖Wl‖^2 ≤ C*h*‖jump‖^2 ∧ h*‖Gl‖^2≤C*‖jump‖^2 := by
  obtain ⟨σ,hσ,shape⟩ := a.exists_shapeBound
  obtain ⟨C,hC,h⟩ := exists_shape_uniform_facetFluxJump_globalResidualPair p σ hσ
  exact ⟨C,hC,h a shape⟩

end SpaceTimeOptimality.Optimality
