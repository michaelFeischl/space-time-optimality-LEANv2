module

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellPolynomialValueGerm
public import SpaceTimeOptimality.Optimality.Analytic.HeatCellSobolevValueGerm

public import SpaceTimeOptimality.Optimality.Analytic.HeatCellwiseDegreeLE
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10Algebra
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.Order.Filter.Germ.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-! Finite dimensionality of the physical conforming total-degree finite
elements on any finite measurable cell cover. Values on cells are taken
modulo equality almost everywhere for the actual restricted volume. -/

@[expose] public section

open Set MeasureTheory Filter TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    (p : {q : ℕ // 1 ≤ q})

local notation "X" => EuclideanSpace ℝ (Fin n.val)
local notation "μ" => volume.restrict (Ω : Set X)

/-- On an actual family of cells this submodule consists exactly of the
zero-boundary Sobolev elements with a degree-p polynomial on every cell. -/
noncomputable def heatCellwiseFESubmoduleInternal {ι : Type*} (T : ι → Set X) : Submodule ℝ (SpatialH10 n Ω) :=
  ⨅ i, (LinearMap.range (heatCellPolynomialValueGermInternal n Ω p (T i))).comap (heatCellSobolevValueGermInternal n Ω (T i))

theorem mem_heatCellwiseFESubmodule_internal {ι : Type*} (T : ι → Set X) (u : SpatialH10 n Ω) :
    u ∈ heatCellwiseFESubmoduleInternal n Ω p T ↔ ∀ i, heatCellwiseDegreeLE n Ω p (T i) u := by
  simp only [heatCellwiseFESubmoduleInternal,Submodule.mem_iInf,Submodule.mem_comap,LinearMap.mem_range]
  constructor
  · intro h i
    obtain ⟨q,hq⟩ := h i
    exact ⟨q.val,(MvPolynomial.mem_restrictTotalDegree _ _ _).mp q.property,(Germ.coe_eq.mp hq).symm⟩
  · intro h i
    obtain ⟨q,hdeg,hq⟩ := h i
    exact ⟨⟨q,(MvPolynomial.mem_restrictTotalDegree _ _ _).mpr hdeg⟩,Germ.coe_eq.mpr (hq.mono fun _ hx => hx.symm)⟩

/-- Cellwise restriction embeds the actual FE submodule into the finite
product of polynomial ranges. This allows overlaps and makes no choice
of a polynomial on the cell boundary. -/
theorem heatCellwiseFESubmodule_finiteDimensional_internal
    {ι : Type*} [Finite ι] (T : ι → Set X)
    (hT : ∀ i, MeasurableSet (T i)) (hcover : (Ω : Set X) ⊆ ⋃ i, T i) :
    FiniteDimensional ℝ (heatCellwiseFESubmoduleInternal n Ω p T) := by
  let S := heatCellwiseFESubmoduleInternal n Ω p T
  let W i := LinearMap.range (heatCellPolynomialValueGermInternal n Ω p (T i))
  let r i : S →ₗ[ℝ] W i := ((heatCellSobolevValueGermInternal n Ω (T i)).comp S.subtype).codRestrict (W i)
    (fun u => ((Submodule.mem_iInf _).mp u.property) i)
  let φ := LinearMap.pi r
  apply FiniteDimensional.of_injective φ
  intro u v huv
  apply Subtype.ext
  apply (spatialH10SubmoduleLinearEquiv n Ω).injective
  apply Subtype.ext
  change u.val.value.val = v.val.value.val
  apply Lp.ext
  let value (w : S) : Lp ℝ 2 μ := w.val.value.val
  have hcell (i : ι) : ∀ᵐ x ∂μ, x ∈ T i → value u x = value v x := by
    apply (ae_restrict_iff' (hT i)).mp
    exact Germ.coe_eq.mp (congrArg Subtype.val (congrFun huv i))
  filter_upwards [ae_all_iff.mpr hcell,ae_restrict_mem Ω.isOpen.measurableSet] with x hx hΩ
  obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover hΩ)
  exact hx i hi

end SpaceTimeOptimality.Optimality
