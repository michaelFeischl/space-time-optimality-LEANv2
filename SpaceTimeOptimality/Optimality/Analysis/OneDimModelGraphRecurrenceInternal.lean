module

public import SpaceTimeOptimality.Optimality.Analysis.OneDimModelEstimatorRecurrenceInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimGradientChangeAmbientInternal

/-! The recomputed recurrence with an explicit strict factor and the actual
ambient graph energy of the selected solutions' difference. -/

public section

open MeasureTheory Set

namespace SpaceTimeOptimality.Optimality

/-- After an actual bulk-valid step, the only remaining perturbation besides
the computed graph energy is the spatial estimator on the zero-load difference
trial. The old estimator has a strictly contractive coefficient. -/
theorem oneDimModel_nestedStep_graph_recurrence_internal
    (domain : SpatialInterval) (roots : {n : ℕ // 0 < n}) (tEnd : {t : ℝ // 0 < t})
    (p : {q : ℕ // 1 ≤ q}) (k : {q : ℕ // 2 ≤ q})
    (Cgrad : {c : ℝ // 1 ≤ c}) (CrCFL : {c : ℝ // 0 < c})
    (P : OneDimSpaceTimeMesh domain roots tEnd) (hP : P.IsAdmissible Cgrad CrCFL)
    (Q : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P)
    (load : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 tEnd.val)))
    (u₀ : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain)
    (hload : OneDimModelLoadHasInitialH1Internal domain roots tEnd P load)
    (θ : {r : ℝ // 0 < r ∧ r ≤ 1}) (M : Finset Q.val.BulkTag)
    (hpos : 0 < oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload)
    (hm : let η := oneDimRadauModelLocalIndicatorSqInternal domain roots tEnd p k Cgrad CrCFL P hP Q load u₀ hload
      Q.val.IsBulkMarking (fun i => (η (.inl i)).val) (fun t => (η (.inr t)).val) θ.val M) :
    letI : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
    let η := fun A => oneDimRadauModelEstimatorInternal domain roots tEnd p k Cgrad CrCFL P hP A load u₀ hload
    let sol := fun A => oneDimRadauSolution domain roots tEnd p k Cgrad CrCFL P hP A load u₀
    let a := (1+θ.val/4)*(1-θ.val/2)
    0 < a ∧ a < 1 ∧ ∃ U : OneDimAdmissibleComparisonMesh domain roots tEnd k Cgrad CrCFL P,
      Q.val.IsNestedMarkedOutputInternal k Cgrad CrCFL M.toLeft M.toRight U.val ∧ Q.val.Reachable k U.val ∧ U ≠ Q ∧
      ∃ e : OneDimRadauTrialGlobalLpIntersection domain roots tEnd U.val p k,
        e.val.val = (sol U).val.val-(sol Q).val.val ∧
        (η U)^2 ≤ a*(η Q)^2 + (1+4/θ.val)*
          ((4*(k.val:ℝ)/(2*(k.val:ℝ)-1)) * heatAmbientXSourceEnergyInternal ⟨1,Nat.zero_lt_one⟩ domain.openDomain tEnd
            (oneDimRadauTrialAmbientX_internal domain roots tEnd U.val p k e) +
            ∑ q : U.val.PrismTag, oneDimRadauPrismTagSqInternal U.val p k e 0 q) := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  intro η sol a
  obtain ⟨U,hout,href,hne,e,he,h⟩ := oneDimModel_nestedStep_recomputed_recurrence_internal domain roots tEnd p k Cgrad CrCFL
    P hP Q load u₀ hload θ M hpos hm
  have ha := oneDimModel_bulkRecurrenceCoefficient_internal θ.val θ.property.1 θ.property.2
  refine ⟨ha.1,ha.2,U,hout,href,hne,e,he,?_⟩
  let Z := ∫ t in Ioc 0 tEnd.val, oneDimTrialGradientChangeDensityInternal domain roots tEnd p k Q.val U.val (sol Q) (sol U) t
  let c := 4*(k.val:ℝ)/(2*(k.val:ℝ)-1)
  have hZ : 0 ≤ Z := integral_nonneg fun t => sq_nonneg _
  have hk : (2:ℝ) ≤ k.val := by exact_mod_cast k.property
  have hc : 0 ≤ c := div_nonneg (by positivity) (by linarith only [hk])
  have hZx := oneDimTrialGradientChange_le_ambient_internal p k Q.val U.val (sol Q) (sol U) e he
  have hδ : 0<θ.val/4 := div_pos θ.property.1 (by norm_num)
  have hs := h (θ.val/4) hδ
  have hfactor : 1/(θ.val/4)=4/θ.val := by ring
  change (η U)^2 ≤ (1+θ.val/4)*((1-θ.val/2)*(η Q)^2) + (1+1/(θ.val/4))*((Real.sqrt c*Real.sqrt Z)^2+_) at hs
  rw [← mul_assoc,hfactor,mul_pow,Real.sq_sqrt hc,Real.sq_sqrt hZ] at hs
  have hweight : 0 ≤ 1 + 4 / θ.val :=
    add_nonneg zero_le_one (div_nonneg (by norm_num) θ.property.1.le)
  exact hs.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (add_le_add (mul_le_mul_of_nonneg_left hZx hc) le_rfl) hweight))

end SpaceTimeOptimality.Optimality
