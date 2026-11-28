module

public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleZeroExtensionBoundsInternal
public import SpaceTimeOptimality.Optimality.Spatial.PlaneNVBCellBubbleZeroExtensionL2Internal
public import SpaceTimeOptimality.Optimality.Analytic.SpatialH10GradientCharacterization

/-! Zero extension of the physical cubic-bubble test into the actual
Dirichlet Sobolev value/weak-gradient graph. -/

public section

open Set Filter MeasureTheory TopologicalSpace
open scoped Topology ContDiff

namespace SpaceTimeOptimality.Optimality.TwoDimNVBTriangle

theorem cellBubble_h10_zeroExtension_internal (t : TwoDimNVBTriangle)
    (f : NVBPlane → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f)
    (Ω : Opens NVBPlane) (hΩ : interior t.triangle.closedInterior ⊆ Ω)
    (hbounded : Bornology.IsBounded (Ω : Set NVBPlane)) :
    ∃ (w : SpatialH10 ⟨2, by decide⟩ Ω)
      (v : Lp ℝ 2 (volume.restrict (Ω : Set NVBPlane)))
      (G : Lp NVBPlane 2 (volume.restrict (Ω : Set NVBPlane))),
      w.value.val=v ∧ w.gradient ⟨2, by decide⟩ Ω=G ∧
      ⇑v =ᵐ[volume.restrict (Ω : Set NVBPlane)]
        (interior t.triangle.closedInterior).indicator (fun x => t.cellBubbleInternal x * f x) ∧
      ⇑G =ᵐ[volume.restrict (Ω : Set NVBPlane)]
        (interior t.triangle.closedInterior).indicator (gradient (fun x => t.cellBubbleInternal x * f x)) := by
  let μ := volume.restrict (Ω : Set NVBPlane)
  letI : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr hbounded.measure_lt_top.ne
  let φ (n : ℕ) : TestFunction Ω ℝ ⊤ := (t.cellBubbleCompactApprox_test_internal n f hf Ω hΩ).choose
  have hφ n : ⇑(φ n) = t.cellBubbleCompactApproxInternal n f :=
    (t.cellBubbleCompactApprox_test_internal n f hf Ω hΩ).choose_spec
  let g := fun x => t.cellBubbleInternal x * f x
  let K := interior t.triangle.closedInterior
  have hd : ContDiff ℝ (⊤ : ℕ∞) g := t.cellBubble_smooth_internal.mul hf
  have hgrad {z : NVBPlane → ℝ} (hz : ContDiff ℝ (⊤ : ℕ∞) z) : Continuous (gradient z) :=
    (InnerProductSpace.toDual ℝ NVBPlane).symm.continuous.comp (hz.continuous_fderiv (by simp))
  have he (x : NVBPlane) : ∀ᶠ n in atTop,
      φ n x=K.indicator g x ∧ gradient (φ n : NVBPlane → ℝ) x=K.indicator (gradient g) x := by
    by_cases hx : x∈K
    · filter_upwards [t.cellBubbleCompactApprox_eventually_internal f x hx] with n hn
      simp only [hφ,indicator_of_mem hx]
      exact ⟨hn.eq_of_nhds, hn.gradient_eq⟩
    · exact Eventually.of_forall fun n => by
        have hn := (t.cellBubbleCompactApprox_local_internal n f x).2 hx
        simp only [hφ,indicator_of_notMem hx]
        exact ⟨hn.eq_of_nhds, by simpa [gradient] using hn.gradient_eq⟩
  obtain ⟨A,B,hA,hB,h⟩ := t.cellBubbleCompactApprox_uniform_internal f hf
  have hb₁ n x : ‖φ n x‖≤A := by rw [hφ]; exact (h n x).1
  have hb₂ n x : ‖gradient (φ n : NVBPlane → ℝ) x‖≤B := by
    rw [hφ,gradient,LinearIsometryEquiv.norm_map]; exact (h n x).2
  have hb (x : NVBPlane) : ‖K.indicator g x‖≤A ∧ ‖K.indicator (gradient g) x‖≤B := by
    obtain ⟨n,h₁,h₂⟩ := (he x).exists
    exact ⟨h₁ ▸ hb₁ n x,h₂ ▸ hb₂ n x⟩
  have hm₁ n : MemLp (φ n : NVBPlane → ℝ) 2 μ :=
    MemLp.of_bound (φ n).continuous.aestronglyMeasurable A (.of_forall (hb₁ n))
  have hm₂ n : MemLp (gradient (φ n : NVBPlane → ℝ)) 2 μ :=
    MemLp.of_bound (hgrad (φ n).contDiff).aestronglyMeasurable B (.of_forall (hb₂ n))
  have hK : MeasurableSet K := isOpen_interior.measurableSet
  have hf₁ : MemLp (K.indicator g) 2 μ :=
    MemLp.of_bound (hd.continuous.aestronglyMeasurable.indicator hK) A (.of_forall fun x => (hb x).1)
  have hf₂ : MemLp (K.indicator (gradient g)) 2 μ :=
    MemLp.of_bound ((hgrad hd).aestronglyMeasurable.indicator hK) B (.of_forall fun x => (hb x).2)
  have h₁ := planeNVBCellBubble_tendsto_L2_internal _ _ hm₁ hf₁ A hA hb₁ (fun x => (he x).mono fun _ h => h.1)
  have h₂ := planeNVBCellBubble_tendsto_L2_internal _ _ hm₂ hf₂ B hB hb₂ (fun x => (he x).mono fun _ h => h.2)
  have hgraph : (hf₁.toLp _,hf₂.toLp _) ∈ spatialSmoothGraphClosure ⟨2, by decide⟩ Ω := by
    change (hf₁.toLp _,hf₂.toLp _) ∈ closure (range (spatialSmoothGraph ⟨2, by decide⟩ Ω))
    apply mem_closure_of_tendsto (h₁.prodMk_nhds h₂)
    exact Eventually.of_forall fun n => ⟨φ n,rfl⟩
  let w : SpatialH10 ⟨2, by decide⟩ Ω := ⟨⟨hf₁.toLp _,hf₂.toLp _,hgraph⟩⟩
  have hw := (SpatialH10.mem_graph_iff_eq_gradient ⟨2, by decide⟩ Ω w (hf₂.toLp _)).mp hgraph
  exact ⟨w,hf₁.toLp _,hf₂.toLp _,rfl,hw.symm,hf₁.coeFn_toLp,hf₂.coeFn_toLp⟩

end SpaceTimeOptimality.Optimality.TwoDimNVBTriangle
