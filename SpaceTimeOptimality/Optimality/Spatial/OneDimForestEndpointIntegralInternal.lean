module

public import SpaceTimeOptimality.Optimality.Analytic.OneDimDirichletLocalizationPiecewiseInternal
public import Mathlib.Order.Interval.Set.Disjoint

/-! A function with zero integral on each physical mesh cell has zero
primitive at every mesh endpoint, also when adjacent widths differ. -/

public section

open Set MeasureTheory Classical

namespace SpaceTimeOptimality.Optimality

variable {D : SpatialInterval} {roots : {m : ℕ // 0<m}} (M : OneDimForestMesh D roots)

private theorem side_of_leaf_left (S A : M.cells.toFinset) : S.val.right≤A.val.left ∨ A.val.left≤S.val.left := by
  by_cases he : S=A
  · exact Or.inr (he ▸ le_rfl)
  have hd : Disjoint (Ioo S.val.left S.val.right) (Ioo A.val.left A.val.right) := Set.disjoint_left.mpr
    (fun t hs ha => M.cells_interior_disjoint S.val A.val (List.mem_toFinset.mp S.property)
      (List.mem_toFinset.mp A.property) (fun h => he (Subtype.ext h)) t hs ha)
  have ht := Ioo_disjoint_Ioo.mp hd
  have hs := S.val.left_lt_right
  have ha := A.val.left_lt_right
  rcases le_total S.val.left A.val.left with hl|hl
  · rw [max_eq_right hl] at ht
    rcases min_le_iff.mp ht with h|h
    · exact Or.inl h
    · exact False.elim (ha.not_ge h)
  · exact Or.inr hl

/-- All physical left mesh endpoints have zero primitive when the
integrable function has mean zero on every leaf. The same argument
applies to the final endpoint by adding all the cells. -/
theorem OneDimForestMesh.integral_to_leaf_left_eq_zero_internal (g : ℝ → ℝ)
    (hg : IntegrableOn g (Ioo D.left D.right))
    (hm : ∀ c : M.cells.toFinset,(∫ t in Ioo c.val.left c.val.right,g t)=0) (A : M.cells.toFinset) :
    (∫ t in D.left..A.val.left,g t)=0 := by
  let T := Iio A.val.left
  have hpart := M.sum_realCellIntegral_internal (T.indicator g) (hg.indicator measurableSet_Iio)
  have hz (S : M.cells.toFinset) : (∫ t in Ioo S.val.left S.val.right,T.indicator g t)=0 := by
    rcases side_of_leaf_left M S A with h|h
    · calc
        _ = ∫ t in Ioo S.val.left S.val.right,g t := by
          apply integral_congr_ae
          filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=S.val.left) (b:=S.val.right))] with t ht
          exact Set.indicator_of_mem (ht.2.trans_le h : t∈T) _
        _ = 0 := hm S
    · apply integral_eq_zero_of_ae
      filter_upwards [ae_restrict_mem (μ:=volume) (measurableSet_Ioo (a:=S.val.left) (b:=S.val.right))] with t ht
      exact Set.indicator_of_notMem (not_lt.mpr (h.trans ht.1.le) : t∉T) _
  obtain ⟨ha,hb⟩ := M.cell_inside A.val (List.mem_toFinset.mp A.property)
  have hT : Ioo D.left D.right ∩ T=Ioo D.left A.val.left := by
    ext t
    constructor
    · exact fun h => ⟨h.1.1,h.2⟩
    · exact fun h => ⟨⟨h.1,h.2.trans_le (A.val.left_lt_right.le.trans hb)⟩,h.2⟩
  simp_rw [hz] at hpart
  rw [Finset.sum_const_zero,setIntegral_indicator measurableSet_Iio,hT] at hpart
  rw [intervalIntegral.integral_of_le ha,integral_Ioc_eq_integral_Ioo]
  exact hpart.symm

end SpaceTimeOptimality.Optimality
