module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimSearchCellProjectionRefinementInternal
public import SpaceTimeOptimality.Optimality.Analytic.OneDimFiniteSearchChildSupportInternal
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellVolume

/-! Subadditivity of the actual physical coarsening weights, before and after
the finite fine-forest cutoff. -/

public section

open Set MeasureTheory

namespace SpaceTimeOptimality.Optimality

variable {domain : SpatialInterval} {roots : {m : ℕ // 0<m}} {T : {t : ℝ // 0<t}}
    (F : OneDimSpaceTimeMesh domain roots T) (p : {q : ℕ // 1≤q}) (k : {q : ℕ // 2≤q})
    (u : OneDimRadauTrialGlobalLpIntersection domain roots T F p k)
    (f : Lp (SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) 2 (volume.restrict (Ioo 0 T.val)))

theorem oneDimPhysicalSearchWeight_midpoint_le_internal (j : Fin F.time.slabCount) (s : SpatialInterval)
    (hs : s.oneDimClosedCell ⊆ domain.oneDimClosedCell) :
    let w := oneDimPhysicalSearchWeightInternal F p k u f j
    w (s.midpointChild false)+w (s.midpointChild true)≤w s := by
  let : Fact (Bornology.IsBounded (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := ⟨domain.openDomain_isBounded⟩
  let c := s.midpointChild
  have hc b : (c b).oneDimClosedCell ⊆ domain.oneDimClosedCell := (s.midpointChild_closed_subset_internal b).trans hs
  let E (a : SpatialInterval) (ha : a.oneDimClosedCell ⊆ domain.oneDimClosedCell) (d : Bool)
      (z : SpatialL2 ⟨1,Nat.zero_lt_one⟩ domain.openDomain) :=
    let v := domain.searchCellRestrictionInternal a ha z
    ‖v-a.searchCellProjectorInternal p.val d v‖^2
  have sub (d) (z) : E (c false) (hc false) d z + E (c true) (hc true) d z ≤ E s hs d z := by
    have hrestrict b : oneDimSubcellL2RestrictionInternal s (c b) (s.midpointChild_closed_subset_internal b)
        (domain.searchCellRestrictionInternal s hs z)=domain.searchCellRestrictionInternal (c b) (hc b) z := by
      apply Lp.ext
      exact ((oneDimSubcellL2RestrictionInternal_ae ..).trans
        ((domain.searchCellRestrictionInternal_ae s hs z).filter_mono
          (ae_mono (Measure.restrict_mono_set volume (s.midpointChild_closed_subset_internal b))))).trans
          (domain.searchCellRestrictionInternal_ae (c b) (hc b) z).symm
    simpa only [E,← hrestrict] using s.searchCellProjector_midpoint_error_internal p.val d (domain.searchCellRestrictionInternal s hs z)
  let C := PiLp.proj (𝕜:=ℝ) (p:=2) (β:=fun _ : Fin 1 => ℝ) 0
  let g t := C.compLp (oneDimGradientCLM_internal domain (u.val.val t))
  let IG (a : SpatialInterval) (ha : a.oneDimClosedCell ⊆ domain.oneDimClosedCell) :=
    ∫ t in F.time.slab j, E a ha true (g t)
  let IF (a : SpatialInterval) (ha : a.oneDimClosedCell ⊆ domain.oneDimClosedCell) :=
    ∫ t in F.time.slab j, E a ha false (f t)
  let V (a : SpatialInterval) := (volume a.oneDimClosedCell).toReal^2
  let w := oneDimPhysicalSearchWeightInternal F p k u f j
  have eqn (a ha) : IntegrableOn (fun t => E a ha true (g t)) (F.time.slab j) ∧
      IntegrableOn (fun t => E a ha false (f t)) (F.time.slab j) ∧ (w a : ℝ)=IG a ha+V a*IF a ha :=
    oneDimPhysicalSearchWeightInternal_eq F p k u f j a ha
  have hg : IG (c false) (hc false)+IG (c true) (hc true) ≤ IG s hs := by
    dsimp only [IG]
    rw [← integral_add (eqn _ (hc false)).1 (eqn _ (hc true)).1]
    exact integral_mono ((eqn _ (hc false)).1.add (eqn _ (hc true)).1) (eqn _ hs).1 (fun t => sub true (g t))
  have hf : IF (c false) (hc false)+IF (c true) (hc true) ≤ IF s hs := by
    dsimp only [IF]
    rw [← integral_add (eqn _ (hc false)).2.1 (eqn _ (hc true)).2.1]
    exact integral_mono ((eqn _ (hc false)).2.1.add (eqn _ (hc true)).2.1) (eqn _ hs).2.1 (fun t => sub false (f t))
  have hv b : V (c b) ≤ V s := by
    simp only [V,c,SpatialInterval.oneDimClosedCell_volume_toReal,s.midpointChild_length]
    nlinarith [sq_nonneg (s.right-s.left)]
  have nonnegF a ha : 0≤IF a ha := integral_nonneg (fun _ => sq_nonneg _)
  change w (c false)+w (c true)≤w s
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_add,(eqn _ (hc false)).2.2,(eqn _ (hc true)).2.2,(eqn _ hs).2.2]
  have hdata := mul_le_mul_of_nonneg_left hf (sq_nonneg (volume s.oneDimClosedCell).toReal)
  change V s*(_+_)≤V s*_ at hdata
  rw [mul_add] at hdata
  linarith only [hg,hdata,mul_le_mul_of_nonneg_right (hv false) (nonnegF _ (hc false)),
    mul_le_mul_of_nonneg_right (hv true) (nonnegF _ (hc true))]

theorem oneDimFinitePhysicalSearchWeight_midpoint_le_internal (I : ℝ × ℝ)
    (A : OneDimForestMesh domain roots) (s : SpatialInterval) (hs : s∈A.cells) :
    let w := oneDimFiniteSearchWeightInternal F I (oneDimPhysicalSearchWeightInternal F p k u f)
    w (s.midpointChild false)+w (s.midpointChild true)≤w s :=
  oneDimFiniteSearchWeight_children_le_internal F I _ A s hs fun j =>
    oneDimPhysicalSearchWeight_midpoint_le_internal F p k u f j s
      ((SpatialInterval.oneDimClosedCell_subset_iff_endpoints ..).mpr (A.cell_inside s hs))

end SpaceTimeOptimality.Optimality
