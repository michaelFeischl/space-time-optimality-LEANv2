module

public import SpaceTimeOptimality.Optimality.Analytic.HeatWeakGraphVolterraSurjectiveInternal

/-! Continuous solvability and uniqueness of the heat equation in the
source FTC space for any prescribed initial trace having a graph lift. -/

public section

open TopologicalSpace MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0<d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))] (T : {t : ℝ // 0<t})

local notation "V" => SpatialH10 n Ω
local notation "D" => SpatialH10Dual n Ω
local notation "μT" => volume.restrict (Ioo (0:ℝ) T.val)
local notation "F" => Lp V 2 μT
local notation "Z" => heatAmbientGraphPointInternal n Ω T
local notation "B" => heatAmbientGraphBilinearInternal n Ω T

/-- Reconstruction in the exact domain of the physical FTC graph field. -/
theorem heatAmbientGraphPoint_injective_internal : Function.Injective Z := by
  intro x y h
  have he : x.val.1=y.val.1 := congrArg (fun z : HeatAmbientGraphCoordinatesInternal n Ω T => z.fst.snd) h
  apply Subtype.ext
  refine Prod.ext he ?_
  exact heatAmbientXFTCIntersection_pair_unique_internal n Ω T x.val.1 x.val.2 y.val.2
    x.property (y.property.trans (congrArg (heatTimePivotLpInternal n Ω T) he.symm))

/-- The heat equation has precisely one physical solution for each actual
V*-valued load and each initial H trace that admits a lift in X. -/
theorem heatAmbientGraph_existsUnique_solution_of_lift_internal (w : HeatAmbientXFTCIntersection n Ω T)
    (d : Lp D 2 μT) :
    ∃! u : HeatAmbientXFTCIntersection n Ω T, (Z u).snd=(Z w).snd ∧
      ∀ v : F, B (Z u) v=heatTimeDualPairingInternal n Ω T d v := by
  let R := heatTimeRieszInverseInternal n Ω T
  let W := heatWeakGraphCoordinateLinearInternal n Ω T
  let b := heatAmbientAsWeakGraphInternal n Ω T w
  let y := R d-(R (Z w).fst.fst+(Z w).fst.snd)
  obtain ⟨x,hx⟩ := heatWeakHomogeneousPairOperator_surjective_internal n Ω T y
  let g := heatWeakPairValueLinearInternal n Ω T x.val
  have hg0 : (W g).snd=0 := x.property
  have hgd : (W g).fst.fst=x.val.val.2 :=
    ((heatWeakTimeGraphInternal_hasDerivative_iff n Ω T g x.val.val.2).mp x.val.property).symm
  have hr : R (W g).fst.fst+(W g).fst.snd=y := by
    rw [hgd]
    exact hx
  let t := g+b
  obtain ⟨P,hP⟩ := (heatAmbientXFTCIntersection_iff_weakDerivative_internal n Ω T t.val).mpr t.property
  let u : HeatAmbientXFTCIntersection n Ω T := ⟨(t.val,P),hP⟩
  have ht : heatAmbientAsWeakGraphInternal n Ω T u=t := Subtype.ext rfl
  have hZ : Z u=W g+Z w :=
    (heatWeakGraphCoordinateLinear_asWeak_internal n Ω T u).symm.trans ((congrArg W ht).trans
      ((map_add W g b).trans (congrArg (W g+·) (heatWeakGraphCoordinateLinear_asWeak_internal n Ω T w))))
  have h₀ : (Z u).snd=(Z w).snd := by
    calc
      _ = (W g).snd+(Z w).snd := congrArg (fun z : HeatAmbientGraphCoordinatesInternal n Ω T => z.snd) hZ
      _ = _ := by rw [hg0,zero_add]
  have hE (v : F) : B (Z u) v=heatTimeDualPairingInternal n Ω T d v := by
    rw [hZ,map_add,add_apply]
    change inner ℝ (R (W g).fst.fst+(W g).fst.snd) v+inner ℝ (R (Z w).fst.fst+(Z w).fst.snd) v=_
    rw [← inner_add_left,hr,sub_add_cancel]
    exact heatTimeRieszInverse_pair_internal n Ω T d v
  refine ⟨u,⟨h₀,hE⟩,?_⟩
  intro q hq
  have hb : B (Z q)=B (Z u) := by
    ext v
    exact (hq.2 v).trans (hE v).symm
  have hn := heatAmbientGraph_norm_sub_le_residual_internal n Ω T q u (hq.1.trans h₀.symm)
  change ‖Z q-Z u‖≤‖B (Z q-Z u)‖ at hn
  rw [map_sub,hb,sub_self,norm_zero] at hn
  exact heatAmbientGraphPoint_injective_internal n Ω T (sub_eq_zero.mp (norm_le_zero_iff.mp hn))

end SpaceTimeOptimality.Optimality
