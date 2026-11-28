module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimFECellLaplacianInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellL2RestrictionInternal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientCharacterization
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2
public import SpaceTimeOptimality.Optimality.Analytic.SpatialVectorL2
public import SpaceTimeOptimality.Optimality.Analytic.SpatialSmoothGraphClosureDirectionalInnerIBP
public import SpaceTimeOptimality.Optimality.Analytic.SpatialDirectionalTestL2
public import SpaceTimeOptimality.Optimality.Analytic.SpatialScaledTestVectorL2
public import SpaceTimeOptimality.Optimality.Analytic.OneDimRadauSlabGradientDefectInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimCellPolynomialIBPInternal
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

/-! The actual weak spatial gradient of a one-dimensional conforming FE value
on one physical cell, compared with the classical derivative of its unique
cell polynomial. -/

public section

open TopologicalSpace MeasureTheory Set Polynomial

namespace SpaceTimeOptimality.Optimality

variable (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M)
    (T : {c : SpatialInterval // c ∈ M.cells})

noncomputable def oneDimH10GradientCoordinatePointwise
    (domain : SpatialInterval)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  let g : Lp (EuclideanSpace ℝ (Fin 1)) 2
    (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain u
  (g x) 0

/-- Public unfolding equation for the coordinate of the actual selected
spatial graph gradient. -/
theorem oneDimH10GradientCoordinatePointwise_eq
    (domain : SpatialInterval)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (x : EuclideanSpace ℝ (Fin 1)) :
    let g : Lp (EuclideanSpace ℝ (Fin 1)) 2
      (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
        SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain u
    oneDimH10GradientCoordinatePointwise domain u x = (g x) 0 := by
  intro g
  rfl

noncomputable def oneDimH10ValuePointwise
    (domain : SpatialInterval)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  let f : Lp ℝ 2
    (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val
  f x

noncomputable def oneDimH10GradientVectorPointwise
    (domain : SpatialInterval)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (x : EuclideanSpace ℝ (Fin 1)) : EuclideanSpace ℝ (Fin 1) :=
  let g : Lp (EuclideanSpace ℝ (Fin 1)) 2
    (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
      SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain u
  g x

/-- The selected H₀¹ graph gradient satisfies the literal weak derivative
identity against every domain test, in physical spatial integrals. -/
theorem oneDimH10Gradient_weak_test_integral_internal
    (domain : SpatialInterval)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (ψ : TestFunction domain.openDomain ℝ ⊤)
    (v : EuclideanSpace ℝ (Fin 1)) :
    (∫ x in (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))),
      oneDimH10ValuePointwise domain u x *
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x v ∂volume) =
      -(∫ x in (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))),
        inner ℝ (oneDimH10GradientVectorPointwise domain u x) (ψ x • v) ∂volume) := by
  let n : {d : ℕ // 0 < d} := ⟨1, Nat.zero_lt_succ 0⟩
  let Ω := domain.openDomain
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 1)))
  have hgraph : (u.value.val,
      SpatialH10.gradient n Ω u) ∈ spatialSmoothGraphClosure n Ω :=
    (SpatialH10.mem_graph_iff_eq_gradient n Ω u _).2 rfl
  have hpair := spatialSmoothGraphClosure_directional_inner_ibp
    n Ω u.value.val (SpatialH10.gradient n Ω u) hgraph ψ v
  let fd : EuclideanSpace ℝ (Fin 1) → ℝ := fun x =>
    fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x v
  have hdc : Continuous fd :=
    (ψ.contDiff.continuous_fderiv_apply (by simp)).comp
      (continuous_id.prodMk continuous_const)
  have hds : HasCompactSupport fd :=
    (ψ.hasCompactSupport.fderiv ℝ).comp_left
      (g := fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ => L v) (by simp)
  have hd : MemLp fd 2 μ := hdc.memLp_of_hasCompactSupport hds
  let fs : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun x => ψ x • v
  have hsc : Continuous fs := ψ.continuous.smul continuous_const
  have hss : HasCompactSupport fs := ψ.hasCompactSupport.smul_right
  have hs : MemLp fs 2 μ := hsc.memLp_of_hasCompactSupport hss
  have hD : spatialDirectionalTestL2 n Ω ψ v = hd.toLp fd := by
    unfold spatialDirectionalTestL2
    rfl
  have hS : spatialScaledTestVectorL2 n Ω ψ v = hs.toLp fs := by
    unfold spatialScaledTestVectorL2
    rfl
  rw [hD, hS] at hpair
  change (∫ x, inner ℝ (oneDimH10ValuePointwise domain u x) ((hd.toLp fd) x) ∂μ) =
      -(∫ x, inner ℝ (oneDimH10GradientVectorPointwise domain u x) ((hs.toLp fs) x) ∂μ) at hpair
  change (∫ x, oneDimH10ValuePointwise domain u x * fd x ∂μ) =
    -(∫ x, inner ℝ (oneDimH10GradientVectorPointwise domain u x) (fs x) ∂μ)
  calc
    _ = (∫ x, inner ℝ (oneDimH10ValuePointwise domain u x) ((hd.toLp fd) x) ∂μ) := by
      apply integral_congr_ae
      filter_upwards [hd.coeFn_toLp] with x hx
      simp [hx, Real.inner_apply, mul_comm]
    _ = -(∫ x, inner ℝ (oneDimH10GradientVectorPointwise domain u x) ((hs.toLp fs) x) ∂μ) := hpair
    _ = _ := by
      apply congrArg Neg.neg
      apply integral_congr_ae
      filter_upwards [hs.coeFn_toLp] with x hx
      simp [hx]

/-- The same weak identity in the unique spatial coordinate. -/
theorem oneDimH10Gradient_coordinate_weak_test_integral_internal
    (domain : SpatialInterval)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (ψ : TestFunction domain.openDomain ℝ ⊤) :
    (∫ x in (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))),
      oneDimH10ValuePointwise domain u x *
        fderiv ℝ (ψ : EuclideanSpace ℝ (Fin 1) → ℝ) x
          (EuclideanSpace.single 0 1) ∂volume) =
      -(∫ x in (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))),
        oneDimH10GradientCoordinatePointwise domain u x * ψ x ∂volume) := by
  have h := oneDimH10Gradient_weak_test_integral_internal domain u ψ
    (EuclideanSpace.single 0 1)
  have hv (x : EuclideanSpace ℝ (Fin 1)) :
      inner ℝ (oneDimH10GradientVectorPointwise domain u x)
        (ψ x • EuclideanSpace.single 0 (1 : ℝ)) =
      oneDimH10GradientCoordinatePointwise domain u x * ψ x := by
    simp [oneDimH10GradientVectorPointwise, oneDimH10GradientCoordinatePointwise,
      PiLp.inner_apply, EuclideanSpace.single, Fin.sum_univ_one, mul_comm]
  simpa only [hv] using h

/-- Localize the actual H₀¹ weak derivative identity to one physical leaf
interior for every compact smooth test supported there. -/
theorem oneDimH10Gradient_coordinate_cell_test_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (T : {c : SpatialInterval // c ∈ M.cells})
    (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hgdiff : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hgcomp : HasCompactSupport g)
    (hgsupp : tsupport g ⊆
      {x : EuclideanSpace ℝ (Fin 1) | T.val.left < x 0 ∧ x 0 < T.val.right}) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) |
        T.val.left < x 0 ∧ x 0 < T.val.right},
      oneDimH10ValuePointwise domain u x *
        fderiv ℝ g x (EuclideanSpace.single 0 1) ∂volume) =
      -(∫ x in {x : EuclideanSpace ℝ (Fin 1) |
        T.val.left < x 0 ∧ x 0 < T.val.right},
        oneDimH10GradientCoordinatePointwise domain u x * g x ∂volume) := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | T.val.left < x 0 ∧ x 0 < T.val.right}
  have hUΩ : U ⊆ (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))) := by
    intro x hx
    have hb := M.cell_inside T.val T.property
    change T.val.left < x 0 ∧ x 0 < T.val.right at hx
    change domain.left < x 0 ∧ x 0 < domain.right
    exact ⟨lt_of_le_of_lt hb.1 hx.1, lt_of_lt_of_le hx.2 hb.2⟩
  let ψ : TestFunction domain.openDomain ℝ ⊤ :=
    ⟨g, hgdiff, hgcomp, hgsupp.trans hUΩ⟩
  have hweak := oneDimH10Gradient_coordinate_weak_test_integral_internal domain u ψ
  change (∫ x in (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))),
      oneDimH10ValuePointwise domain u x *
        fderiv ℝ g x (EuclideanSpace.single 0 1) ∂volume) =
    -(∫ x in (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))),
      oneDimH10GradientCoordinatePointwise domain u x * g x ∂volume) at hweak
  have hleft :
      (∫ x in (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))),
        oneDimH10ValuePointwise domain u x *
          fderiv ℝ g x (EuclideanSpace.single 0 1) ∂volume) =
      ∫ x in U, oneDimH10ValuePointwise domain u x *
        fderiv ℝ g x (EuclideanSpace.single 0 1) ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      domain.openDomain.isOpen.measurableSet hUΩ
    intro x hx
    have hnot : x ∉ tsupport g := fun hm => hx.2 (hgsupp hm)
    simp [fderiv_of_notMem_tsupport ℝ hnot]
  have hright :
      (∫ x in (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))),
        oneDimH10GradientCoordinatePointwise domain u x * g x ∂volume) =
      ∫ x in U, oneDimH10GradientCoordinatePointwise domain u x * g x ∂volume := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero
      domain.openDomain.isOpen.measurableSet hUΩ
    intro x hx
    have hnot : x ∉ tsupport g := fun hm => hx.2 (hgsupp hm)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hleft, hright] at hweak
  exact hweak

/-- The scalar coordinate of the actual selected H₀¹ gradient, restricted to
the actual physical cell measure. -/
noncomputable def oneDimFECellGradientCoordinateInternal :
    Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell) :=
  let C := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 1 => ℝ) 0
  oneDimCellL2RestrictionInternal M T
    (C.compLp (SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain u))

/-- The restricted class uses the actual graph gradient coordinate a.e. -/
theorem oneDimFECellGradientCoordinateInternal_ae :
    ⇑(oneDimFECellGradientCoordinateInternal domain rootCount M u T) =ᵐ[
      volume.restrict T.val.oneDimClosedCell]
      oneDimH10GradientCoordinatePointwise domain u := by
  let C := PiLp.proj (𝕜 := ℝ) (p := 2) (β := fun _ : Fin 1 => ℝ) 0
  let g := SpatialH10.gradient ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain u
  have hle := M.leaf_volume_restrict_le_domain T
  have hC := (C.coeFn_compLp g).filter_mono (ae_mono hle)
  have hR := oneDimCellL2RestrictionInternal_ae M T (C.compLp g)
  filter_upwards [hR, hC] with x hx hy
  exact hx.trans (by simpa [C, g, oneDimH10GradientCoordinatePointwise] using hy)

/-- The selected FE polynomial is the actual value representative a.e. on
the Euclidean cell measure, including the harmless endpoint-null set. -/
theorem oneDimFECellPolynomial_value_ae :
    (fun x => let f : Lp ℝ 2 (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
        f x) =ᵐ[
        volume.restrict T.val.oneDimClosedCell]
      fun x => (oneDimFECellPolynomial domain rootCount p M u hu T).val.eval (x 0) := by
  let μ := volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  let ν := volume.restrict T.val.oneDimClosedCell
  have hle : ν ≤ μ := M.leaf_volume_restrict_le_domain T
  have hμ : (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
        T.val.oneDimClosedCell = volume.restrict T.val.oneDimClosedCell := by
    apply le_antisymm
    · exact Measure.restrict_mono_measure Measure.restrict_le_self _
    · calc
        ν = ν.restrict T.val.oneDimClosedCell := by
          simp [ν, Measure.restrict_restrict_of_subset]
        _ ≤ μ.restrict T.val.oneDimClosedCell := Measure.restrict_mono_measure hle _
  have h := (oneDimFECellPolynomial_iff domain rootCount p M u hu T _).mp rfl
  rw [hμ] at h
  exact h

/-- The classical derivative of the selected cell polynomial as a class on
the same physical cell. -/
noncomputable def oneDimFECellPolynomialDerivativeLpInternal :
    Lp ℝ 2 (volume.restrict T.val.oneDimClosedCell) :=
  (T.val.polynomial_memLp_closedCell
    (oneDimFECellPolynomial domain rootCount p M u hu T).val.derivative).toLp _

theorem oneDimFECellPolynomialDerivativeLpInternal_ae :
    ⇑(oneDimFECellPolynomialDerivativeLpInternal domain rootCount p M u hu T) =ᵐ[
      volume.restrict T.val.oneDimClosedCell]
      fun x => (oneDimFECellPolynomial domain rootCount p M u hu T).val.derivative.eval (x 0) :=
  MemLp.coeFn_toLp _

/-- On a genuine FE leaf, the selected weak-gradient coordinate and the
classical derivative of the selected cell polynomial have equal compact-test
integrals on the physical open cell. -/
theorem oneDimFECellGradientCoordinate_test_eq_polynomialDerivative_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M)
    (T : {c : SpatialInterval // c ∈ M.cells})
    (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hgdiff : ContDiff ℝ (↑(⊤ : ℕ∞)) g)
    (hgcomp : HasCompactSupport g)
    (hgsupp : tsupport g ⊆
      {x : EuclideanSpace ℝ (Fin 1) | T.val.left < x 0 ∧ x 0 < T.val.right}) :
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) |
        T.val.left < x 0 ∧ x 0 < T.val.right},
      oneDimH10GradientCoordinatePointwise domain u x * g x ∂volume) =
    (∫ x in {x : EuclideanSpace ℝ (Fin 1) |
        T.val.left < x 0 ∧ x 0 < T.val.right},
      (oneDimFECellPolynomial domain rootCount p M u hu T).val.derivative.eval (x 0) *
        g x ∂volume) := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | T.val.left < x 0 ∧ x 0 < T.val.right}
  let q := (oneDimFECellPolynomial domain rootCount p M u hu T).val
  have hμ : volume.restrict U = volume.restrict T.val.oneDimClosedCell :=
    Measure.restrict_congr_set (oneDimFE_openCell_ae_eq_closedCell T.val)
  have hval : oneDimH10ValuePointwise domain u =ᵐ[volume.restrict U]
      fun x => q.eval (x 0) := by
    rw [hμ]
    change (fun x => let f : Lp ℝ 2 (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := u.value.val;
        f x) =ᵐ[volume.restrict T.val.oneDimClosedCell]
      fun x => (oneDimFECellPolynomial domain rootCount p M u hu T).val.eval (x 0)
    exact oneDimFECellPolynomial_value_ae domain rootCount p M u hu T
  have hvalueInt :
      (∫ x in U, oneDimH10ValuePointwise domain u x *
        fderiv ℝ g x (EuclideanSpace.single 0 1) ∂volume) =
      (∫ x in U, q.eval (x 0) *
        fderiv ℝ g x (EuclideanSpace.single 0 1) ∂volume) := by
    apply integral_congr_ae
    filter_upwards [hval] with x hx
    rw [hx]
  have hweak := oneDimH10Gradient_coordinate_cell_test_internal
    domain rootCount M u T g hgdiff hgcomp hgsupp
  have hibp := oneDimCellPolynomial_local_test_ibp_internal
    T.val q g hgdiff hgcomp hgsupp
  change (∫ x in U, oneDimH10ValuePointwise domain u x *
      fderiv ℝ g x (EuclideanSpace.single 0 1) ∂volume) =
    -(∫ x in U, oneDimH10GradientCoordinatePointwise domain u x * g x ∂volume)
    at hweak
  change (∫ x in U, q.eval (x 0) *
      fderiv ℝ g x (EuclideanSpace.single 0 1) ∂volume) =
    -(∫ x in U, q.derivative.eval (x 0) * g x ∂volume) at hibp
  rw [hvalueInt, hibp] at hweak
  exact neg_injective hweak.symm

/-- The actual selected H₀¹ graph gradient coordinate equals the classical
derivative of the unique FE polynomial on every physical leaf, as L² classes
on that same cell. -/
theorem oneDimFECellGradientCoordinate_eq_polynomialDerivativeLp_internal
    (domain : SpatialInterval) (rootCount : {n : ℕ // 0 < n})
    (p : {q : ℕ // 1 ≤ q}) (M : OneDimForestMesh domain rootCount)
    (u : SpatialH10 ⟨1, Nat.zero_lt_succ 0⟩ domain.openDomain)
    (hu : u ∈ oneDimConformingFESpace domain rootCount p M)
    (T : {c : SpatialInterval // c ∈ M.cells}) :
    oneDimFECellGradientCoordinateInternal domain rootCount M u T =
      oneDimFECellPolynomialDerivativeLpInternal domain rootCount p M u hu T := by
  let U : Set (EuclideanSpace ℝ (Fin 1)) :=
    {x | T.val.left < x 0 ∧ x 0 < T.val.right}
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) := volume.restrict U
  let q := (oneDimFECellPolynomial domain rootCount p M u hu T).val
  let G := oneDimH10GradientCoordinatePointwise domain u
  let D : EuclideanSpace ℝ (Fin 1) → ℝ := fun x => q.derivative.eval (x 0)
  have hμ : μ = volume.restrict T.val.oneDimClosedCell :=
    Measure.restrict_congr_set (oneDimFE_openCell_ae_eq_closedCell T.val)
  have hGcell : MemLp G 2 (volume.restrict T.val.oneDimClosedCell) :=
    (memLp_congr_ae
      (oneDimFECellGradientCoordinateInternal_ae domain rootCount M u T)).1
      (Lp.memLp (oneDimFECellGradientCoordinateInternal domain rootCount M u T))
  have hDcell : MemLp D 2 (volume.restrict T.val.oneDimClosedCell) :=
    (memLp_congr_ae
      (oneDimFECellPolynomialDerivativeLpInternal_ae domain rootCount p M u hu T)).1
      (Lp.memLp (oneDimFECellPolynomialDerivativeLpInternal domain rootCount p M u hu T))
  have hG : LocallyIntegrableOn G U μ := by
    have hmem : MemLp G 2 μ := by rw [hμ]; exact hGcell
    exact (hmem.locallyIntegrable (by norm_num)).locallyIntegrableOn U
  have hD : LocallyIntegrableOn D U μ := by
    have hmem : MemLp D 2 μ := by rw [hμ]; exact hDcell
    exact (hmem.locallyIntegrable (by norm_num)).locallyIntegrableOn U
  have hU : IsOpen U := by
    change IsOpen {x : EuclideanSpace ℝ (Fin 1) |
      T.val.left < x 0 ∧ x 0 < T.val.right}
    rw [oneDimFE_openCell_eq_interior]
    exact isOpen_interior
  have hzero : ∀ᵐ x ∂μ, x ∈ U → G x - D x = 0 := by
    apply hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (hG.sub hD)
    intro g hgdiff hgcomp hgsupp
    let φ : TestFunction (⟨U, hU⟩ : Opens (EuclideanSpace ℝ (Fin 1))) ℝ ⊤ :=
      ⟨g, hgdiff, hgcomp, hgsupp⟩
    have hGI : Integrable (fun x => g x • G x) μ := φ.integrable_smul hG
    have hDI : Integrable (fun x => g x • D x) μ := φ.integrable_smul hD
    have htest := oneDimFECellGradientCoordinate_test_eq_polynomialDerivative_internal
      domain rootCount p M u hu T g hgdiff hgcomp hgsupp
    change (∫ x, G x * g x ∂μ) = (∫ x, D x * g x ∂μ) at htest
    change (∫ x, g x • (G x - D x) ∂μ) = 0
    simp_rw [smul_sub]
    rw [integral_sub hGI hDI, sub_eq_zero]
    simpa only [smul_eq_mul, mul_comm] using htest
  have hmemU : ∀ᵐ x ∂μ, x ∈ U := self_mem_ae_restrict hU.measurableSet
  have hGD : G =ᵐ[volume.restrict T.val.oneDimClosedCell] D := by
    rw [← hμ]
    filter_upwards [hzero, hmemU] with x hx hxm
    exact sub_eq_zero.mp (hx hxm)
  apply Lp.ext
  filter_upwards
    [oneDimFECellGradientCoordinateInternal_ae domain rootCount M u T,
      oneDimFECellPolynomialDerivativeLpInternal_ae domain rootCount p M u hu T,
      hGD] with x hxG hxD hx
  exact hxG.trans (hx.trans hxD.symm)

end SpaceTimeOptimality.Optimality
