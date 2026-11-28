module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedTimeEquation
public import SpaceTimeOptimality.Optimality.Analytic.HeatPhysicalProjectedSlabSolveInternal
public import SpaceTimeOptimality.Optimality.Analytic.TimePartitionContinuousGluingInternal

/-! Assemble the selected physical projected-load slab equations in every
space dimension using the actual reduced outgoing values as the next traces. -/

@[expose] public section

open Set MeasureTheory TopologicalSpace

namespace SpaceTimeOptimality.Optimality

variable (n : {d : ℕ // 0 < d}) (Ω : Opens (EuclideanSpace ℝ (Fin n.val)))
    [Fact (Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin n.val))))]
    {T : {t : ℝ // 0 < t}} (I : TimePartition T) (j : ℕ)

local notation "V" => SpatialH10 n Ω
local notation "H" => SpatialL2 n Ω

theorem heatPhysicalProjectedTime_existsUnique_internal (S D : Fin I.slabCount → Submodule ℝ V)
    (hfin : ∀ i, FiniteDimensional ℝ (S i)) (hcur : ∀ i, D i ≤ S i)
    (hnext : ∀ i l : Fin I.slabCount, i.succ=l.castSucc → D i ≤ S l)
    (x₀ : V) (hx₀ : x₀ ∈ S ⟨0,I.slabCount_pos⟩) (f : Lp H 2 (volume.restrict (Ioo 0 T.val))) :
    ∃! P, HeatPhysicalProjectedTimeEquationInternal n Ω I j S D x₀ f P := by
  let E (m : Fin (I.slabCount+1)) := {x : V // ∀ i : Fin I.slabCount, i.castSucc=m → x ∈ S i}
  let first : E 0 := ⟨x₀,fun i hi => by
    have hiv := congrArg (fun l : Fin (I.slabCount+1) => l.val) hi
    have he : i = ⟨0,I.slabCount_pos⟩ := Fin.ext hiv
    exact he ▸ hx₀⟩
  let solve (i) (x : E i.castSucc) := heatPhysicalProjectedSlab_existsUnique_internal n Ω I i j
    (S i) (D i) (hfin i) (hcur i) x.val (x.property i rfl) f
  let next (i : Fin I.slabCount) (x : E i.castSucc) : E i.succ :=
    ⟨PolynomialModule.eval (I.cut i.succ) (solve i x).choose,fun l hl =>
      hnext i l hl.symm (solve i x).choose_spec.1.2.2.2.1⟩
  let w (m : Fin (I.slabCount+1)) : E m := Fin.induction first next m
  let P (i : Fin I.slabCount) := (solve i (w i.castSucc)).choose
  have hP (i) : HeatPhysicalProjectedSlabEquationInternal n Ω I i j (S i) (D i) (w i.castSucc).val f (P i) :=
    (solve i (w i.castSucc)).choose_spec.1
  have hr (i) : PolynomialModule.eval (I.cut i.succ) (P i) = (w i.succ).val := rfl
  refine ⟨P,⟨fun m => (w m).val,rfl,fun i => ⟨hP i,hr i⟩⟩,?_⟩
  rintro Q ⟨z,hz,hQ⟩
  have same (i : Fin I.slabCount) (hi : z i.castSucc = (w i.castSucc).val) : Q i=P i := by
    apply (solve i (w i.castSucc)).unique _ (hP i)
    exact hi ▸ (hQ i).1
  have hcut (m : Fin (I.slabCount+1)) : z m=(w m).val := by
    induction m using Fin.induction with
    | zero => exact hz
    | succ i hi => exact ((hQ i).2).symm.trans ((congrArg (PolynomialModule.eval (I.cut i.succ)) (same i hi)).trans (hr i))
  exact funext fun i => same i (hcut _)

/-- The polynomials of any such solution glue uniquely into an actual
continuous V-valued function on the entire closed time interval. -/
theorem heatPhysicalProjectedTime_continuousRepresentative_internal
    (S D : Fin I.slabCount → Submodule ℝ V) (x₀ : V) (f : Lp H 2 (volume.restrict (Ioo 0 T.val)))
    (P : Fin I.slabCount → PolynomialModule ℝ V) (h : HeatPhysicalProjectedTimeEquationInternal n Ω I j S D x₀ f P) :
    ∃! u : C(Icc (0:ℝ) T.val,V), ∀ i t, t∈Icc (I.cut i.castSucc) (I.cut i.succ) →
      ∀ ht : t ∈ Icc 0 T.val, u ⟨t,ht⟩ = PolynomialModule.eval t (P i) := by
  obtain ⟨w,_,hw⟩ := h
  let F (i : Fin I.slabCount) : C(Icc (I.cut i.castSucc) (I.cut i.succ),V) :=
    ⟨fun t => PolynomialModule.eval t.val (P i),(heatTemporalPolynomial_eval_continuous_internal (P i)).comp continuous_subtype_val⟩
  apply I.existsUnique_continuousMap_of_closedSlab_agree F
  intro i l hil _ _
  exact (hw i).2.trans ((congrArg w hil).trans (hw l).1.2.1.symm)

end SpaceTimeOptimality.Optimality
