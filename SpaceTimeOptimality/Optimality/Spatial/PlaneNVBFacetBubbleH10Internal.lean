module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBFacetBubbleSmoothPatchInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientCharacterization
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The actual face-bubble representative belongs to the strong
Dirichlet value/gradient graph on the open patch and the physical domain. -/

public section

open Set Filter MeasureTheory TopologicalSpace Polynomial Classical
open scoped Topology NNReal RealInnerProductSpace

namespace SpaceTimeOptimality.Optimality

private theorem tendsto_l2 {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {μ : Measure X} [IsFiniteMeasure μ]
    (g : ℕ→X→E) (f : X→E) (hg : ∀ n,MemLp (g n) 2 μ) (hf : MemLp f 2 μ)
    (C : ℝ) (hb : ∀ n x,‖g n x‖≤C) (he : ∀ᵐ x ∂μ, ∀ᶠ n : ℕ in atTop,g n x=f x) :
    Tendsto (fun n => (hg n).toLp (g n)) atTop (𝓝 (hf.toLp f)) := by
  let u n := (hg n).toLp (g n)-hf.toLp f
  have hfb : ∀ᵐ x ∂μ,‖f x‖≤C := he.mono fun x h => by
    obtain ⟨n,hn⟩ := h.exists
    exact hn ▸ hb n x
  have hnorm (n) : ‖u n‖^2=∫ x,‖g n x-f x‖^2 ∂μ := by
    rw [← real_inner_self_eq_norm_sq (u n),L2.inner_def]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub ((hg n).toLp (g n)) (hf.toLp f),(hg n).coeFn_toLp,hf.coeFn_toLp] with x hx h₁ h₂
    rw [show u n x=g n x-f x from hx.trans (congrArg₂ (·-·) h₁ h₂),real_inner_self_eq_norm_sq]
  have lim : Tendsto (fun n => ∫ x,‖g n x-f x‖^2 ∂μ) atTop (𝓝 0) := by
    have h := tendsto_integral_of_dominated_convergence (μ:=μ)
      (F:=fun n x => ‖g n x-f x‖^2) (f:=fun _ => (0:ℝ)) (fun _ => (2*C)^2)
      (fun n => ((hg n).aestronglyMeasurable.sub hf.aestronglyMeasurable).norm.pow 2)
      (integrable_const _) (fun n => hfb.mono fun x hfx => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        have h := (norm_sub_le (g n x) (f x)).trans (add_le_add (hb n x) hfx)
        exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
      (he.mono fun x h => tendsto_const_nhds.congr' (h.mono fun n hn => by simp [hn]))
    simpa using h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h := Real.continuous_sqrt.continuousAt.tendsto.comp lim
  simpa only [Function.comp_def,←hnorm,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h

private theorem dirichlet_of_local_approx (D : Opens NVBPlane) (hb : Bornology.IsBounded (D : Set NVBPlane))
    (ψ : NVBPlane→ℝ) {K : ℝ≥0} (hl : LipschitzWith K ψ) (hc : HasCompactSupport ψ)
    (φ : ℕ→TestFunction D ℝ ⊤) (A : ℝ) (B : ℝ≥0) (hA : ∀ n x,‖φ n x‖≤A)
    (hB : ∀ n,LipschitzWith B (φ n)) (he : ∀ᵐ x ∂volume,∀ᶠ n : ℕ in atTop,⇑(φ n)=ᶠ[𝓝 x] ψ) :
    ∃ (w : SpatialH10 ⟨2,by decide⟩ D) (value : Lp ℝ 2 (volume.restrict (D : Set NVBPlane)))
        (G : Lp NVBPlane 2 (volume.restrict (D : Set NVBPlane))), w.value.val=value ∧ w.gradient ⟨2,by decide⟩ D=G ∧
      (⇑value =ᵐ[volume.restrict (D : Set NVBPlane)] ψ) ∧
      (⇑G =ᵐ[volume.restrict (D : Set NVBPlane)] gradient ψ) := by
  let μ := volume.restrict (D : Set NVBPlane)
  let : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hb.measure_lt_top.ne
  have hlim := ae_restrict_of_ae (s:=(D : Set NVBPlane)) he
  have hv : MemLp ψ 2 μ := hl.continuous.memLp_of_hasCompactSupport hc
  have hG : MemLp (gradient ψ) 2 μ := (planeNVBFacetBubble_gradient_memLp_internal hl hc).mono_measure Measure.restrict_le_self
  have hφ n : MemLp (φ n : NVBPlane→ℝ) 2 μ := (φ n).continuous.memLp_of_hasCompactSupport (φ n).hasCompactSupport
  have hφG n : MemLp (gradient (φ n : NVBPlane→ℝ)) 2 μ :=
    (planeNVBFacetBubble_gradient_memLp_internal (hB n) (φ n).hasCompactSupport).mono_measure Measure.restrict_le_self
  have hgb n x : ‖gradient (φ n : NVBPlane→ℝ) x‖≤B := by
    rw [gradient,LinearIsometryEquiv.norm_map]
    exact norm_fderiv_le_of_lipschitz ℝ (hB n)
  have hvlim := tendsto_l2 _ _ hφ hv A hA (hlim.mono fun _ h => h.mono fun _ hn => hn.eq_of_nhds)
  have hglim := tendsto_l2 _ _ hφG hG B hgb (hlim.mono fun _ h => h.mono fun _ hn => hn.gradient_eq)
  have hgraph : (hv.toLp ψ,hG.toLp _)∈spatialSmoothGraphClosure ⟨2,by decide⟩ D := by
    change (hv.toLp ψ,hG.toLp _)∈closure (range (spatialSmoothGraph ⟨2,by decide⟩ D))
    apply mem_closure_of_tendsto (hvlim.prodMk_nhds hglim)
    exact Eventually.of_forall fun n => ⟨φ n,rfl⟩
  let w : SpatialH10 ⟨2,by decide⟩ D := ⟨⟨hv.toLp _,hG.toLp _,hgraph⟩⟩
  have hw := (SpatialH10.mem_graph_iff_eq_gradient ⟨2,by decide⟩ D w _).mp hgraph
  exact ⟨w,hv.toLp _,hG.toLp _,rfl,hw.symm,hv.coeFn_toLp,hG.coeFn_toLp⟩

/-- One physical two-cell test realizes both Dirichlet witnesses and
preserves the signed arclength pairing of the actual FE facet flux jump. -/
theorem PlaneNVBMeshV2.facetFluxJump_h10_internal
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
      (ψ : NVBPlane→ℝ) (K : ℝ≥0), P.natDegree≤p.val-1 ∧ LipschitzWith K ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ⊆patch ∧ EqOn ψ 0 patchᶜ ∧
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) left.weighted) t.triangle.closedInterior ∧
      EqOn ψ (fun y => MvPolynomial.eval (fun j => y j) right.weighted) v.triangle.closedInterior ∧
      (gradient ψ =ᵐ[volume] fun x =>
        if x∈interior t.triangle.closedInterior then gradient (fun y : NVBPlane => MvPolynomial.eval (fun j => y j) left.weighted) x
        else if x∈interior v.triangle.closedInterior then gradient (fun y : NVBPlane => MvPolynomial.eval (fun j => y j) right.weighted) x
        else 0) ∧
      (∀ D : Opens NVBPlane,(D=Ω ∨ D=⟨interior patch,isOpen_interior⟩) →
        ∃ (w : SpatialH10 ⟨2,by decide⟩ D) (value : Lp ℝ 2 (volume.restrict (D : Set NVBPlane)))
        (G : Lp NVBPlane 2 (volume.restrict (D : Set NVBPlane))), w.value.val=value ∧ w.gradient ⟨2,by decide⟩ D=G ∧
        (⇑value =ᵐ[volume.restrict (D : Set NVBPlane)] ψ) ∧
        (⇑G =ᵐ[volume.restrict (D : Set NVBPlane)] gradient ψ)) ∧
      (⇑jump =ᵐ[ν] fun y => MvPolynomial.eval (fun j => y j) left.extension) ∧
      oneDimBubbleMassConstantInternal (p.val-1)*‖jump‖^2 ≤ ∫ y,jump y*ψ y ∂ν := by
  intro t v edge patch ν jump
  obtain ⟨P,left,right,ψ,K,hp,hl,_,hc,hs,h₁,h₂,ho,_,hj,hm⟩ := M.facetFluxJump_continuousBubble_internal p n i k u
  obtain ⟨φ,A,B,hS,hA,hB,he⟩ := M.facetBubble_smoothPatch_internal n i k P left right ψ h₁ h₂ ho
  refine ⟨P,left,right,ψ,K,hp,hl,hc,hs,ho,h₁,h₂,planeNVBFacetBubble_gradient_pieces_internal t v _ _ _ h₁ h₂ ho,?_,hj,hm⟩
  intro D hD
  rcases hD with e|e
  · subst D
    exact dirichlet_of_local_approx Ω a.property.1.2.1 ψ hl hc φ A B hA hB he
  · subst D
    let D : Opens NVBPlane := ⟨interior patch,isOpen_interior⟩
    let θ (j : ℕ) : TestFunction D ℝ ⊤ := ⟨φ j,(φ j).contDiff,(φ j).hasCompactSupport,hS j⟩
    have hb : Bornology.IsBounded (D : Set NVBPlane) :=
      (t.triangle.isCompact_closedInterior.union v.triangle.isCompact_closedInterior).isBounded.subset interior_subset
    exact dirichlet_of_local_approx D hb ψ hl hc θ A B hA hB he

end SpaceTimeOptimality.Optimality
