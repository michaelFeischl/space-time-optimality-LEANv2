module

public import SpaceTimeOptimality.Optimality.Spatial.OneDimForestMinCellLengthSpec
public import SpaceTimeOptimality.Optimality.Spatial.OneDimClosedCellMeshSize
public import SpaceTimeOptimality.Optimality.Spatial.OneDimFERepresentativeAE
public import SpaceTimeOptimality.Optimality.Analytic.SpatialL2
public import Mathlib.MeasureTheory.Function.Holder
public import Mathlib.Tactic.Measurability

public section

open TopologicalSpace MeasureTheory

namespace SpaceTimeOptimality.Optimality

/-- A positive total representative of the one-dimensional physical cell size.
At shared endpoints it takes the positive minimum cell length; that choice is
irrelevant to restricted-volume `L²` classes. -/
@[expose] noncomputable def OneDimForestMesh.meshSize
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    EuclideanSpace ℝ (Fin 1) → ℝ := by
  classical
  exact fun x => max M.minCellLength
    (∑ c ∈ M.cells.toFinset,
      if c.left < x 0 ∧ x 0 < c.right then c.right - c.left else 0)

/-- The inverse mesh-size representative on the same whole Euclidean carrier. -/
@[expose] noncomputable def OneDimForestMesh.meshSizeInv
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    EuclideanSpace ℝ (Fin 1) → ℝ := fun x => (M.meshSize x)⁻¹

/-- The mesh-size representative is strictly positive everywhere. -/
theorem OneDimForestMesh.meshSize_pos
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (x : EuclideanSpace ℝ (Fin 1)) : 0 < M.meshSize x := by
  unfold OneDimForestMesh.meshSize
  exact M.minCellLength_pos.trans_le (le_max_left _ _)

/-- The mesh-size representative equals the physical cell length on that
cell's strict interior. -/
theorem OneDimForestMesh.meshSize_eq_cellLength_of_interior
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (c : SpatialInterval) (hc : c ∈ M.cells)
    (x : EuclideanSpace ℝ (Fin 1))
    (hx : c.left < x 0 ∧ x 0 < c.right) :
    M.meshSize x = c.right - c.left := by
  classical
  have hsum : (∑ d ∈ M.cells.toFinset,
      if d.left < x 0 ∧ x 0 < d.right then d.right - d.left else 0) =
      c.right - c.left := by
    calc
      (∑ d ∈ M.cells.toFinset,
        if d.left < x 0 ∧ x 0 < d.right then d.right - d.left else 0) =
          (if c.left < x 0 ∧ x 0 < c.right then c.right - c.left else 0) := by
            apply Finset.sum_eq_single c
            · intro d hd hdc
              have hnot : ¬ (d.left < x 0 ∧ x 0 < d.right) := by
                intro hxd
                exact M.cells_interior_disjoint c d hc (List.mem_toFinset.mp hd)
                  (Ne.symm hdc) (x 0) hx hxd
              simp only [hnot, ite_false]
            · intro hnot
              exact False.elim (hnot (List.mem_toFinset.mpr hc))
      _ = c.right - c.left := ite_eq_left hx
  unfold OneDimForestMesh.meshSize
  rw [hsum, max_eq_right (M.minCellLength_le_cellLength c hc)]

/-- The pointwise cell equation holds almost everywhere on each actual
closed physical cell, with exactly the source's one-dimensional volume size. -/
theorem OneDimForestMesh.meshSize_ae_cell
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (c : SpatialInterval) (hc : c ∈ M.cells) :
    ∀ᵐ x ∂(volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))),
      x ∈ c.oneDimClosedCell →
        M.meshSize x = ((volume c.oneDimClosedCell).toReal) ^ (1 / (1 : ℝ)) := by
  have hclosed : ∀ᵐ x ∂((volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))).restrict
      c.oneDimClosedCell),
      M.meshSize x = ((volume c.oneDimClosedCell).toReal) ^ (1 / (1 : ℝ)) := by
    apply (oneDimFE_ae_closedCell_iff_openCell domain c).2
    have hopen : MeasurableSet
        {x : EuclideanSpace ℝ (Fin 1) | c.left < x 0 ∧ x 0 < c.right} :=
      (oneDimFE_openCell_eq_interior c).symm ▸ isOpen_interior.measurableSet
    filter_upwards [ae_restrict_mem hopen] with x hx
    rw [M.meshSize_eq_cellLength_of_interior c hc x hx,
      c.oneDimClosedCell_volume_rpow_eq_diam, c.oneDimClosedCell_diam]
  exact (ae_restrict_iff' c.oneDimClosedCell_measurableSet).1 hclosed

/-- A finite physical mesh gives a finite pointwise upper bound for its
mesh-size representative. -/
theorem OneDimForestMesh.meshSize_le_finiteBound
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    : ∃ B : ℝ, ∀ x : EuclideanSpace ℝ (Fin 1), M.meshSize x ≤ B := by
  classical
  refine ⟨max M.minCellLength
    (M.cells.toFinset.sum fun c => c.right - c.left), ?_⟩
  intro x
  unfold OneDimForestMesh.meshSize
  apply max_le_max le_rfl
  apply Finset.sum_le_sum
  intro c hc
  split_ifs
  · exact le_rfl
  · exact sub_nonneg.mpr c.left_lt_right.le

/-- The reciprocal mesh size is positive and bounded for each fixed forest. -/
theorem OneDimForestMesh.meshSizeInv_bounds
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (x : EuclideanSpace ℝ (Fin 1)) :
    0 < M.meshSizeInv x ∧
      M.meshSizeInv x ≤ M.minCellLength⁻¹ := by
  have hmin := M.minCellLength_pos
  have hle : M.minCellLength ≤ M.meshSize x := by
    unfold OneDimForestMesh.meshSize
    exact le_max_left _ _
  constructor
  · exact inv_pos.mpr (M.meshSize_pos x)
  · exact inv_anti₀ hmin hle

/-- The finite interior-indicator mesh-size representative is measurable. -/
theorem OneDimForestMesh.meshSize_measurable
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : Measurable M.meshSize := by
  classical
  unfold OneDimForestMesh.meshSize
  have hcoord : Continuous (fun x : EuclideanSpace ℝ (Fin 1) => x 0) :=
    PiLp.continuous_apply (p := 2) (β := fun _ : Fin 1 => ℝ) 0
  have hterm (c : SpatialInterval) : Measurable
      (fun x : EuclideanSpace ℝ (Fin 1) =>
        if c.left < x 0 ∧ x 0 < c.right then c.right - c.left else 0) := by
    have hset : MeasurableSet
        {x : EuclideanSpace ℝ (Fin 1) | c.left < x 0 ∧ x 0 < c.right} :=
      (isOpen_Ioo.preimage hcoord).measurableSet
    exact Measurable.ite hset measurable_const measurable_const
  have hsum : Measurable (fun x : EuclideanSpace ℝ (Fin 1) =>
      ∑ c ∈ M.cells.toFinset,
        if c.left < x 0 ∧ x 0 < c.right then c.right - c.left else 0) :=
    Finset.measurable_fun_sum _ (fun c _ => hterm c)
  exact measurable_const.max hsum

/-- The positive reciprocal mesh-size representative is measurable. -/
theorem OneDimForestMesh.meshSizeInv_measurable
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) : Measurable M.meshSizeInv := by
  unfold OneDimForestMesh.meshSizeInv
  exact M.meshSize_measurable.inv

/-- The bounded mesh size belongs to `L∞` under the actual restricted-volume measure. -/
theorem OneDimForestMesh.meshSize_memLpTop
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    MemLp M.meshSize ⊤
      (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := by
  obtain ⟨B, hB⟩ := M.meshSize_le_finiteBound
  apply memLp_top_of_bound M.meshSize_measurable.aestronglyMeasurable B
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (M.meshSize_pos x)]
  exact hB x

/-- The bounded reciprocal mesh size also belongs to restricted-volume `L∞`. -/
theorem OneDimForestMesh.meshSizeInv_memLpTop
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    MemLp M.meshSizeInv ⊤
      (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := by
  apply memLp_top_of_bound M.meshSizeInv_measurable.aestronglyMeasurable
    M.minCellLength⁻¹
  filter_upwards [] with x
  rw [Real.norm_eq_abs, abs_of_pos (M.meshSizeInv_bounds x).1]
  exact (M.meshSizeInv_bounds x).2

/-- The `L∞` class of the exact fixed-mesh size on the restricted domain. -/
noncomputable def OneDimForestMesh.meshSizeLpTop
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    Lp ℝ ⊤ (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
  M.meshSize_memLpTop.toLp M.meshSize

/-- The `L∞` class of its reciprocal on the same restricted domain. -/
noncomputable def OneDimForestMesh.meshSizeInvLpTop
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    Lp ℝ ⊤ (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) :=
  M.meshSizeInv_memLpTop.toLp M.meshSizeInv

private instance : ENNReal.HolderTriple ⊤ 2 2 := ⟨by simp⟩

/-- Multiplication by the fixed-mesh size on restricted-domain spatial `L²`. -/
private noncomputable def OneDimForestMesh.mulMeshSizeLinear
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    Lp ℝ 2 (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) →ₗ[ℝ]
    Lp ℝ 2 (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) where
  toFun v := M.meshSizeLpTop • v
  map_add' v w := Lp.add_smul M.meshSizeLpTop v w
  map_smul' c v := (Lp.smul_comm c M.meshSizeLpTop v).symm

/-- The exact fixed-mesh size acts continuously on restricted-domain `L²`. -/
noncomputable def OneDimForestMesh.mulMeshSize
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    SpatialL2 ⟨1, by decide⟩ domain.openDomain →L[ℝ]
      SpatialL2 ⟨1, by decide⟩ domain.openDomain :=
  M.mulMeshSizeLinear.mkContinuous ‖M.meshSizeLpTop‖
    (fun v => Lp.norm_smul_le M.meshSizeLpTop v)

/-- Multiplication by the inverse fixed-mesh size, as a real-linear map on
the actual restricted-domain spatial `L²` carrier. -/
private noncomputable def OneDimForestMesh.mulMeshSizeInvLinear
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    Lp ℝ 2 (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) →ₗ[ℝ]
    Lp ℝ 2 (volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) where
  toFun v := M.meshSizeInvLpTop • v
  map_add' v w := Lp.add_smul M.meshSizeInvLpTop v w
  map_smul' c v := (Lp.smul_comm c M.meshSizeInvLpTop v).symm

/-- Continuous multiplication by `h_M⁻¹` on the actual restricted-domain
spatial `L²` carrier. Its norm depends on this fixed mesh. -/
noncomputable def OneDimForestMesh.mulMeshSizeInv
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount) :
    SpatialL2 ⟨1, by decide⟩ domain.openDomain →L[ℝ]
      SpatialL2 ⟨1, by decide⟩ domain.openDomain :=
  M.mulMeshSizeInvLinear.mkContinuous ‖M.meshSizeInvLpTop‖
    (fun v => Lp.norm_smul_le M.meshSizeInvLpTop v)

/-- The fixed-mesh inverse-weighted spatial `L²` norm from the source. -/
noncomputable def OneDimForestMesh.inverseWeightedL2Norm
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (v : SpatialL2 ⟨1, by decide⟩ domain.openDomain) : ℝ :=
  ‖M.mulMeshSizeInv v‖

/-- The mesh-size multiplier is pointwise multiplication by the exact
physical mesh-size representative almost everywhere. -/
theorem OneDimForestMesh.mulMeshSize_ae
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (v : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    ∀ᵐ x ∂(volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))),
      (let f : Lp ℝ 2 (volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := M.mulMeshSize v
       f x) = M.meshSize x *
        (let g : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := v
         g x) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  let v' : Lp ℝ 2 μ := v
  have hm : ∀ᵐ x ∂μ,
      (M.meshSizeLpTop • v' : Lp ℝ 2 μ) x = M.meshSizeLpTop x • v' x :=
    Lp.coeFn_lpSMul M.meshSizeLpTop v'
  have hw := MemLp.coeFn_toLp M.meshSize_memLpTop
  filter_upwards [hm, hw] with x hmx hwx
  change (M.meshSizeLpTop • v' : Lp ℝ 2 μ) x = M.meshSize x * v' x
  change M.meshSizeLpTop x = M.meshSize x at hwx
  simpa only [Pi.smul_apply', smul_eq_mul, hwx] using hmx

/-- The inverse-weighted multiplier agrees almost everywhere with pointwise
multiplication by the reciprocal physical mesh size. This characterizes the
operator on `L²` classes independently of representative choices. -/
theorem OneDimForestMesh.mulMeshSizeInv_ae
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (v : SpatialL2 ⟨1, by decide⟩ domain.openDomain) :
    ∀ᵐ x ∂(volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))),
      (let f : Lp ℝ 2 (volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := M.mulMeshSizeInv v
       f x) = M.meshSizeInv x *
        (let g : Lp ℝ 2 (volume.restrict
          (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := v
         g x) := by
  let μ : Measure (EuclideanSpace ℝ (Fin 1)) :=
    volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))
  let v' : Lp ℝ 2 μ := v
  have hm : ∀ᵐ x ∂(volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))),
      (M.meshSizeInvLpTop • v' : Lp ℝ 2
        (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))) x =
      M.meshSizeInvLpTop x • v' x :=
    Lp.coeFn_lpSMul M.meshSizeInvLpTop v'
  have hw := MemLp.coeFn_toLp M.meshSizeInv_memLpTop
  filter_upwards [hm, hw] with x hmx hwx
  change (M.meshSizeInvLpTop • v' : Lp ℝ 2
    (volume.restrict (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1))))) x =
      M.meshSizeInv x * v' x
  change M.meshSizeInvLpTop x = M.meshSizeInv x at hwx
  simpa only [Pi.smul_apply', smul_eq_mul, hwx] using hmx

/-- Any almost-everywhere representative of an `L²` class gives the same
inverse-weighted class. -/
theorem OneDimForestMesh.mulMeshSizeInv_ae_of_ae_eq
    {domain : SpatialInterval} {rootCount : {n : ℕ // 0 < n}}
    (M : OneDimForestMesh domain rootCount)
    (v : SpatialL2 ⟨1, by decide⟩ domain.openDomain)
    (g : EuclideanSpace ℝ (Fin 1) → ℝ)
    (hg : ∀ᵐ x ∂(volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))),
      (let f : Lp ℝ 2 (volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := v
       f x) = g x) :
    ∀ᵐ x ∂(volume.restrict
      (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))),
      (let f : Lp ℝ 2 (volume.restrict
        (domain.openDomain : Set (EuclideanSpace ℝ (Fin 1)))) := M.mulMeshSizeInv v
       f x) = M.meshSizeInv x * g x := by
  filter_upwards [M.mulMeshSizeInv_ae v, hg] with x hmul hrep
  rw [← hrep]
  exact hmul

end SpaceTimeOptimality.Optimality
