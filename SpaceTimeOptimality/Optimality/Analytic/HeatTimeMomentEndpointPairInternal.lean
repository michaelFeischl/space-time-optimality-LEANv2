module

public import SpaceTimeOptimality.Optimality.Analytic.HeatTimeMomentLeftEndpointInternal

/-! The physical L² distance between two inputs controls the endpoint
values of their time moments at both endpoints, uniformly in the slab. -/

public section

open MeasureTheory Set
open scoped InnerProductSpace

namespace SpaceTimeOptimality.Optimality

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

theorem heatTimeMomentOn_endpoint_pair_internal {a b : ℝ} {h : a<b} {k : ℕ}
    {u v : Lp V 2 (volume.restrict (Ioc a b))} {P Q : PolynomialModule ℝ V}
    (hp : IsHeatTimeMomentOnInternal a b h k u P) (hq : IsHeatTimeMomentOnInternal a b h k v Q) :
    ∀ x∈({a,b} : Set ℝ), (b-a)*‖PolynomialModule.eval x P-PolynomialModule.eval x Q‖^2 ≤
      ((k:ℝ)+1)^2*‖u-v‖^2 := by
  let L := heatPolynomialModule_evalLp_Ioc_internal (E:=V) a b h
  have hD n (hn : k<n) : (P-Q).coeff n=0 := by
    change P.coeff n-Q.coeff n=0
    rw [hp.1 n hn,hq.1 n hn,sub_self]
  have ho (R : PolynomialModule ℝ V) (hr : ∀ n,k<n → R.coeff n=0) :
      ⟪(u-v)-L (P-Q),L R⟫_ℝ=0 := by
    have e : (u-v)-L (P-Q)=(u-L P)-(v-L Q) := by
      rw [show L (P-Q)=L P-L Q from heatTimeMoment_evalLp_sub_internal a b h P Q]
      abel
    rw [e,inner_sub_left,hp.2 R hr,hq.2 R hr,sub_self]
  have bound : ‖L (P-Q)‖^2≤‖u-v‖^2 := by
    calc
      _ ≤ ‖(u-v)-L (P-Q)‖^2+‖L (P-Q)‖^2 := le_add_of_nonneg_left (sq_nonneg _)
      _ = ‖((u-v)-L (P-Q))+L (P-Q)‖^2 := by
        rw [norm_add_sq_real,ho (P-Q) hD]
        ring
      _ = _ := by rw [sub_add_cancel]
  intro x hx
  have hx' : x=a ∨ x=b := by simpa using hx
  have hh : (b-a)*‖PolynomialModule.eval x (P-Q)‖^2 ≤ ((k:ℝ)+1)^2*‖L (P-Q)‖^2 := by
    rcases hx' with rfl|rfl
    · exact heatPolynomialModule_left_norm_sq_le_internal _ _ h k _ hD
    · exact heatPolynomialModule_endpoint_norm_sq_le_internal _ _ h k _ hD
  rw [map_sub] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left bound (sq_nonneg _))

end SpaceTimeOptimality.Optimality
