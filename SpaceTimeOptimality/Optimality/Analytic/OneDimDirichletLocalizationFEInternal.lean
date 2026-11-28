module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationMomentsInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimH10IntervalPrimitiveInternal

/-! Identification of zero-boundary Sobolev functions with a polynomial
gradient on every physical leaf as literal conforming finite elements. -/

public section

open MeasureTheory Set Polynomial Classical

namespace SpaceTimeOptimality.Optimality

local notation "X₁" => EuclideanSpace ℝ (Fin 1)
local notation "n₁" => (Subtype.mk 1 Nat.zero_lt_one : {n : ℕ // 0 < n})

/-- On each leaf integrate the prescribed derivative polynomial from
its left endpoint. The integration constant is fixed by the global
continuous representative, so the resulting function is conforming. -/
theorem OneDimForestMesh.mem_fe_of_coordinateGradientPolynomial_internal {D : SpatialInterval}
    {roots : {m : ℕ // 0 < m}} [Fact (Bornology.IsBounded (D.openDomain : Set X₁))]
    (M : OneDimForestMesh D roots) (p : {q : ℕ // 1 ≤ q}) (u : SpatialH10 n₁ D.openDomain)
    (q : M.cells.toFinset → degreeLT ℝ (p.val+1))
    (hq : ∀ c : M.cells.toFinset,⇑(D.h10CoordinateDerivativeInternal u) =ᵐ[volume.restrict (Ioo c.val.left c.val.right)]
      (q c).val.derivative.eval) :
    u∈oneDimConformingFESpace D roots p M := by
  obtain ⟨v,_,_,_,hv,hinc⟩ := D.h10_exists_coordinatePrimitive_internal u
  intro c hc
  let s : M.cells.toFinset := ⟨c,List.mem_toFinset.mpr hc⟩
  let a := (q s).val
  let d := v c.left-a.eval c.left
  have hC : C d∈degreeLT ℝ (p.val+1) := by
    rw [mem_degreeLT]
    exact degree_C_le.trans_lt (by exact_mod_cast Nat.zero_lt_succ p.val)
  refine ⟨⟨a+C d,(degreeLT ℝ (p.val+1)).add_mem (q s).property hC⟩,?_⟩
  obtain ⟨hl,hr⟩ := M.cell_inside c hc
  have hp (t) (ht : t∈Ioo c.left c.right) : v t=a.eval t+d := by
    have e := hinc c.left t hl ht.1.le (ht.2.le.trans hr)
    have hh := (hq s).filter_mono (ae_mono (Measure.restrict_mono_set volume
      (Ioo_subset_Ioo (le_refl c.left) ht.2.le)))
    have hd : (∫ z in c.left..t,(D.h10CoordinateDerivativeInternal u z : ℝ)) =
        ∫ z in c.left..t,a.derivative.eval z := by
      rw [intervalIntegral.integral_of_le ht.1.le,intervalIntegral.integral_of_le ht.1.le,
        integral_Ioc_eq_integral_Ioo,integral_Ioc_eq_integral_Ioo]
      exact integral_congr_ae hh
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a:=c.left) (b:=t)
      (fun z _ => a.hasDerivAt z) (a.derivative.differentiable.continuous.intervalIntegrable c.left t)
    dsimp only [d]
    linarith only [e,hd,hFTC]
  let uH : Lp ℝ 2 (volume.restrict (D.openDomain : Set X₁)) := u.value.val
  have hvalue : (fun t => uH (EuclideanSpace.single 0 t)) =ᵐ[volume.restrict (Ioo D.left D.right)] v :=
    (D.coordinatePullback_ae_internal uH).symm.trans hv
  have hvlocal := hvalue.filter_mono (ae_mono (Measure.restrict_mono_set volume (Ioo_subset_Ioo hl hr)))
  have hreal : ∀ᵐ t ∂(volume.restrict (Ioo c.left c.right)),uH (EuclideanSpace.single 0 t)=(a+C d).eval ((EuclideanSpace.single 0 t : X₁) 0) := by
    filter_upwards [hvlocal,ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=c.left) (b:=c.right))] with t ht hi
    simpa [EuclideanSpace.single] using ht.trans (hp t hi)
  have he := (c.dirichletCell_ae_coordinate_iff_internal (fun y => uH y=(a+C d).eval (y 0))).mpr hreal
  exact he.filter_mono (ae_mono (Measure.restrict_mono_measure Measure.restrict_le_self c.oneDimClosedCell))

end SpaceTimeOptimality.Optimality
