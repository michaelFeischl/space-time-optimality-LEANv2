module

public import SpaceTimeOptimality.Optimality.Analytic.HeatPiecewisePolynomialFTCInternal

/-! Actual Hilbert-valued coarse-interval derivatives and their scalar
coordinates, obtained from the original fine piecewise polynomial. -/
public section
open MeasureTheory Set
namespace SpaceTimeOptimality.Optimality

/-- The same true Hilbert derivative discrepancy realizes every scalar mode.
All scalar witnesses with the actual fine-slab derivative equations agree with
its continuous-linear-map image; no derivative response is assumed. -/
theorem TimePartition.piecewisePolynomial_coarseDerivative_internal
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {T : {t : ℝ // 0 < t}} (F : TimePartition T)
    (U : Fin F.slabCount → PolynomialModule ℝ E) (v : ℝ → E)
    (hv : ∀ q t, t ∈ Icc (F.cut q.castSucc) (F.cut q.succ) →
      v t = PolynomialModule.eval t (U q))
    (I : TimePartition T) (B : Fin I.slabCount → PolynomialModule ℝ E) :
    ∃ G : (i : Fin I.slabCount) → Lp E 2
      (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))),
      (∀ i q, ∀ᵐ t ∂volume.restrict
        (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
        G i t = PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U q-B i))) ∧
      ∀ i (L : E →L[ℝ] ℝ)
        (g : Lp ℝ 2 (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ)))),
        (∀ q, ∀ᵐ t ∂volume.restrict
          (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
          g t = L (PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U q-B i)))) →
        g = L.compLp (G i) := by
  classical
  have cut_mem (q : Fin (I.slabCount+1)) : I.cut q ∈ Icc 0 T.val := by
    constructor
    · rw [← I.cut_zero]
      exact I.cut_strictMono.monotone (Fin.zero_le _)
    · rw [← I.cut_last]
      exact I.cut_strictMono.monotone (Fin.le_last _)
  have hlocal (i : Fin I.slabCount) :
      ∃ G : Lp E 2 (volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))),
        ∀ q, ∀ᵐ t ∂volume.restrict
          (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
          G t = PolynomialModule.eval t (heatPolynomialModuleDerivativeInternal (U q-B i)) := by
    obtain ⟨D,hD,_⟩ := F.mapped_piecewisePolynomial_FTC_internal
      (ContinuousLinearMap.id ℝ E) (fun q => U q-B i)
      (fun t => v t-PolynomialModule.eval t (B i)) (fun q t ht => by rw [hv q t ht,map_sub])
    have hμ : volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ)) ≤
        volume.restrict (Ioo 0 T.val) :=
      Measure.restrict_mono_set volume (Ioo_subset_Ioo (cut_mem i.castSucc).1 (cut_mem i.succ).2)
    let G := ((Lp.memLp D).mono_measure hμ).toLp D
    have he : ⇑G =ᵐ[volume.restrict (Ioo (I.cut i.castSucc) (I.cut i.succ))] D :=
      ((Lp.memLp D).mono_measure hμ).coeFn_toLp
    refine ⟨G,?_⟩
    intro q
    exact (he.filter_mono (ae_mono (Measure.restrict_mono_set volume inter_subset_right))).trans
      ((hD q).filter_mono (ae_mono (Measure.restrict_mono_set volume inter_subset_left)))
  choose G hG using hlocal
  refine ⟨G,hG,?_⟩
  intro i L g hg
  apply Lp.ext
  have cover : (⋃ q : Fin F.slabCount,
      F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)) =
      Ioo (I.cut i.castSucc) (I.cut i.succ) := by
    rw [← iUnion_inter, F.iUnion_slab_eq_Ioc]
    apply inter_eq_right.mpr
    intro t ht
    exact ⟨(cut_mem i.castSucc).1.trans_lt ht.1,ht.2.le.trans (cut_mem i.succ).2⟩
  have eqLocal : ∀ q : Fin F.slabCount,
      ⇑g =ᵐ[volume.restrict (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ))]
      ⇑(L.compLp (G i)) := by
    intro q
    have hc : ∀ᵐ t ∂volume.restrict
        (F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ)),
        (L.compLp (G i)) t = L (G i t) := (L.coeFn_compLp (G i)).filter_mono
      (ae_mono (Measure.restrict_mono_set volume inter_subset_right))
    filter_upwards [hg q,hG i q,hc] with t ht hgt hct
    exact ht.trans ((congrArg L hgt).symm.trans hct.symm)
  have he := (ae_eq_restrict_iUnion_iff (μ := volume)
    (fun q : Fin F.slabCount => F.slab q ∩ Ioo (I.cut i.castSucc) (I.cut i.succ))
    (g : ℝ → ℝ) (L.compLp (G i) : ℝ → ℝ)).mpr eqLocal
  rwa [cover] at he

end SpaceTimeOptimality.Optimality
