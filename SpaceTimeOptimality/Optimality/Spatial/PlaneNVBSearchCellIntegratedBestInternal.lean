module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellPriceInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBSearchCellChildBestInternal

/-! Integrated best errors under physical planar cell bisection, for any
actual time slab and any global spatial L² field. -/

@[expose] public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

noncomputable def planeNVBSearchCellErrorOperatorInternal {μ : Measure NVBPlane}
    (B : TwoDimNVBTriangle) (h : volume.restrict B.triangle.closedInterior≤μ)
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (P : Lp E 2 (volume.restrict B.triangle.closedInterior) →L[ℝ] Lp E 2 (volume.restrict B.triangle.closedInterior)) :
    Lp E 2 μ →L[ℝ] Lp E 2 (volume.restrict B.triangle.closedInterior) :=
  (ContinuousLinearMap.id ℝ _-P).comp (planeNVBSearchCellRestrictLpInternal h E)

theorem planeNVBSearchCellIntegratedBest_internal {μ : Measure NVBPlane}
    {T : {t : ℝ // 0<t}} (K : TimePartition T) (s : Fin K.slabCount)
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (P : (B : TwoDimNVBTriangle) → Lp E 2 (volume.restrict B.triangle.closedInterior) →L[ℝ]
      Lp E 2 (volume.restrict B.triangle.closedInterior))
    (B B₀ B₁ : TwoDimNVBTriangle)
    (hB : volume.restrict B.triangle.closedInterior≤μ)
    (h₀ : volume.restrict B₀.triangle.closedInterior≤μ) (h₁ : volume.restrict B₁.triangle.closedInterior≤μ)
    (e₀ : B₀=B.selectedChild false) (e₁ : B₁=B.selectedChild true)
    (best : ∀ z : Lp E 2 (volume.restrict B.triangle.closedInterior),
      let R := fun d => planeNVBSearchCellRestrictLpInternal (B.searchCell_child_measure_subset_internal d) E
      let err := fun d => ‖R d z-P (B.selectedChild d) (R d z)‖^2
      err false+err true≤‖z-P B z‖^2)
    (g : Lp (Lp E 2 μ) 2 (volume.restrict (Ioo 0 T.val))) :
    planeNVBSearchCellTimeEnergyInternal K s (planeNVBSearchCellErrorOperatorInternal B₀ h₀ (P B₀)) g+
      planeNVBSearchCellTimeEnergyInternal K s (planeNVBSearchCellErrorOperatorInternal B₁ h₁ (P B₁)) g≤
      planeNVBSearchCellTimeEnergyInternal K s (planeNVBSearchCellErrorOperatorInternal B hB (P B)) g := by
  subst B₀
  subst B₁
  let R := planeNVBSearchCellRestrictLpInternal hB E
  let C := fun d => B.selectedChild d
  let hC := fun d => (B.searchCell_child_measure_subset_internal d).trans hB
  let S := fun d => planeNVBSearchCellRestrictLpInternal (hC d) E
  let V := planeNVBSearchCellErrorOperatorInternal B hB (P B)
  let D := fun d => planeNVBSearchCellErrorOperatorInternal (C d) (hC d) (P (C d))
  have comp_eq (d : Bool) (z : Lp E 2 μ) :
      planeNVBSearchCellRestrictLpInternal (B.searchCell_child_measure_subset_internal d) E (R z)=S d z := by
    apply Lp.ext
    exact (planeNVBSearchCellRestrictLp_ae_internal _ _).trans
      (((planeNVBSearchCellRestrictLp_ae_internal hB z).filter_mono (ae_mono (B.searchCell_child_measure_subset_internal d))).trans
        (planeNVBSearchCellRestrictLp_ae_internal (hC d) z).symm)
  have point (t : ℝ) : ‖D false (g t)‖^2+‖D true (g t)‖^2≤‖V (g t)‖^2 := by
    have hh := best (R (g t))
    dsimp only at hh
    have dval (d : Bool) : D d (g t)=S d (g t)-P (C d) (S d (g t)) := rfl
    have vval : V (g t)=R (g t)-P B (R (g t)) := rfl
    rw [dval,dval,vval]
    simpa only [comp_eq] using hh
  have hμ : volume.restrict (K.slab s) ≤ volume.restrict (Ioo 0 T.val) := by
    rw [← heatTimeSlabMeasure_Ioo_eq_Ioc_internal T K s]
    exact heatTimeSlabMeasure_le_global_internal T K s
  have hchild (d : Bool) : Integrable (fun t => ‖D d (g t)‖^2) (volume.restrict (K.slab s)) :=
    ((D d).comp_memLp' ((Lp.memLp g).mono_measure hμ)).integrable_norm_pow (p:=2) (by decide)
  have hparent : Integrable (fun t => ‖V (g t)‖^2) (volume.restrict (K.slab s)) :=
    (V.comp_memLp' ((Lp.memLp g).mono_measure hμ)).integrable_norm_pow (p:=2) (by decide)
  change (planeNVBSearchCellTimeEnergyInternal K s (D false) g : ℝ)+
    (planeNVBSearchCellTimeEnergyInternal K s (D true) g : ℝ)≤(planeNVBSearchCellTimeEnergyInternal K s V g : ℝ)
  rw [planeNVBSearchCellTimeEnergy_eq_internal,planeNVBSearchCellTimeEnergy_eq_internal,planeNVBSearchCellTimeEnergy_eq_internal]
  let f₀ := fun t => ‖D false (g t)‖^2
  let f₁ := fun t => ‖D true (g t)‖^2
  have h₀ : Integrable f₀ (volume.restrict (K.slab s)) := hchild false
  have h₁ : Integrable f₁ (volume.restrict (K.slab s)) := hchild true
  exact (integral_add h₀ h₁).symm.le.trans (integral_mono (h₀.add h₁) hparent point)

end SpaceTimeOptimality.Optimality
