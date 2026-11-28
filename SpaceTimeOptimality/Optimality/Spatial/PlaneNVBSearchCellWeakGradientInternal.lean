module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellLocalIBPInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellRestrictionInternal
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The genuine weak spatial gradient of a planar conforming finite-element
member restricts to the classical gradient of its unique cell polynomial. -/

public section

open Set MeasureTheory TopologicalSpace Filter

namespace SpaceTimeOptimality.Optimality.PlaneNVBMeshV2

theorem searchCellGradient_eq_polynomial_internal {Ω : Opens NVBPlane} {r : ℕ}
    {a : PlaneNVBInitialV2 (Ω : Set NVBPlane) r} (M : PlaneNVBMeshV2 (Ω : Set NVBPlane) r a)
    (p : {q : ℕ // 1≤q}) (n : PlaneNVBNode r) (hn : n∈M.val.leafNodes)
    (u : planeNVBConformingFESubmoduleInternal p M) :
    planeNVBSearchCellRestrictLpInternal (a.searchCellMeasure_le_domain_internal n) NVBPlane
      (SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val)=
      (a.nodeTriangle n).searchGradientMapInternal p.val (M.cellPolynomialLinear_internal p n hn u) := by
  let B := a.nodeTriangle n
  let C := B.triangle.closedInterior
  let U := interior C
  let μ := volume.restrict U
  let q := M.cellPolynomialLinear_internal p n hn u
  let G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane)) := SpatialH10.gradient ⟨2,Nat.zero_lt_succ 1⟩ Ω u.val
  let V : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)) := u.val.value.val
  have hdom : U⊆Ω := (M.cell_interior_nonempty_subset_domain_internal n hn).2
  have hu : IsOpen U := isOpen_interior
  have hc : Convex ℝ C := by
    unfold C
    rw [← B.triangle.convexHull_eq_closedInterior]
    exact convex_convexHull _ _
  have hμ : μ=volume.restrict C := Measure.restrict_congr_set (interior_ae_eq_of_null_frontier (hc.addHaar_frontier volume))
  have hle : μ≤(volume.restrict (Ω : Set NVBPlane)).restrict C := by
    change volume.restrict U≤_
    rw [← Measure.restrict_restrict_of_subset (μ:=volume) hdom]
    exact Measure.restrict_mono_set _ interior_subset
  let P := fun y : NVBPlane => MvPolynomial.eval (fun j => y j) q.val
  let D := fun i (y : NVBPlane) => MvPolynomial.eval (fun j => y j) (MvPolynomial.pderiv i q.val)
  have hval : ⇑V=ᵐ[μ] P := (Filter.Germ.coe_eq.mp (M.cellPolynomialLinear_germ_internal p n hn u).symm).filter_mono (ae_mono hle)
  have hcoord (i : Fin 2) : ∀ᵐ y ∂μ,(G y) i=D i y := by
    let Gi := fun y => (G y) i
    let A := PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 2 => ℝ) i
    have hg : MemLp Gi 2 μ := A.comp_memLp' ((Lp.memLp G).mono_measure (Measure.restrict_mono_set volume hdom))
    have hd : MemLp (D i) 2 μ := by
      rw [hμ]
      exact heatSimplexPolynomial_memLp_internal 2 B.triangle (MvPolynomial.pderiv i q.val)
    have hG := (hg.locallyIntegrable (by norm_num)).locallyIntegrableOn U
    have hD := (hd.locallyIntegrable (by norm_num)).locallyIntegrableOn U
    have hz : ∀ᵐ y ∂μ,y∈U → Gi y-D i y=0 := by
      apply hu.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG.sub hD)
      intro φ hφ hcomp hsup
      let ψ : TestFunction (⟨U,hu⟩ : Opens NVBPlane) ℝ ⊤ := ⟨φ,hφ,hcomp,hsup⟩
      have hi₁ : Integrable (fun y => φ y • Gi y) μ := ψ.integrable_smul hG
      have hi₂ : Integrable (fun y => φ y • D i y) μ := ψ.integrable_smul hD
      have hw := planeNVBSearchCellWeakIBP_internal Ω u.val U hdom φ hφ hcomp hsup i
      have hp := planeNVBSearchCellPolynomialIBP_internal q.val U φ hφ hcomp hsup i
      have he : (∫ y,V y*fderiv ℝ φ y (EuclideanSpace.single i 1) ∂μ)=
          ∫ y,P y*fderiv ℝ φ y (EuclideanSpace.single i 1) ∂μ :=
        integral_congr_ae (hval.mono fun _ h => congrArg (·*_) h)
      have ht : (∫ y, Gi y*φ y ∂μ)=∫ y,D i y*φ y ∂μ := neg_injective (hw.symm.trans (he.trans hp))
      change (∫ y,φ y • (Gi y-D i y) ∂μ)=0
      simp_rw [smul_sub]
      rw [integral_sub hi₁ hi₂,sub_eq_zero]
      simpa only [smul_eq_mul,mul_comm] using ht
    filter_upwards [hz,self_mem_ae_restrict hu.measurableSet] with y hy hm
    exact sub_eq_zero.mp (hy hm)
  apply Lp.ext
  have hall := ae_all_iff.mpr hcoord
  rw [hμ] at hall
  filter_upwards [planeNVBSearchCellRestrictLp_ae_internal (a.searchCellMeasure_le_domain_internal n) G,
    (B.searchCellGradientValue_memLp_internal q.val).coeFn_toLp,hall] with y h₁ h₂ hy
  change _= (B.searchCellGradientValue_memLp_internal q.val).toLp _ y
  rw [h₁,h₂]
  ext i
  exact hy i

end SpaceTimeOptimality.Optimality.PlaneNVBMeshV2
