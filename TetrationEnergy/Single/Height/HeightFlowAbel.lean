import TetrationEnergy.Single.Height.HeightFlowPrimitive

/-!
# The normalized travel coordinate on an open interval

Positivity and analyticity persist a little beyond each endpoint.
The resulting single open interval lets us use one genuine inverse
throughout the closed range of heights.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Recover
open Set Filter Topology MeasureTheory Welding
variable {a b x : ℝ} {v : ℝ → ℝ}

theorem speed_interval (hv : Speed a b v) (ha : AnalyticOnNhd ℝ v (Icc 0 1)) :
    ∃ l r : ℝ, Icc 0 1 ⊆ Ioo l r ∧ ∀ y ∈ Ioo l r, 0 < v y ∧ AnalyticAt ℝ v y := by
  let s := {y | 0 < v y ∧ AnalyticAt ℝ v y}
  have hs (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : s ∈ 𝓝 y :=
    ((ha y hy).continuousAt.eventually (lt_mem_nhds (hv.pos.trans_le (hv.lower y hy)))).and
      (ha y hy).eventually_analyticAt
  obtain ⟨l,r₀,⟨hl,hr₀⟩,h₀⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hs 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨l₁,r,⟨hl₁,hr⟩,h₁⟩ :=
    mem_nhds_iff_exists_Ioo_subset.mp (hs 1 (right_mem_Icc.mpr zero_le_one))
  refine ⟨l,r,Icc_subset_Ioo hl hr,fun y hy => ?_⟩
  rcases lt_or_ge y 0 with h|h
  · exact h₀ ⟨hy.1,h.trans hr₀⟩
  rcases le_or_gt y 1 with k|k
  · exact ⟨hv.pos.trans_le (hv.lower y ⟨h,k⟩),ha y ⟨h,k⟩⟩
  exact h₁ ⟨hl₁.trans k,hy.2⟩

/-- A common interval for the two-sided derivative, analyticity and strict monotonicity. -/
theorem abel_interval (hv : Speed a b v) (ha : AnalyticOnNhd ℝ v (Icc 0 1)) :
    ∃ l r : ℝ, Icc 0 1 ⊆ Ioo l r ∧ AnalyticOnNhd ℝ (recoveredAbel v) (Ioo l r) ∧
      StrictMonoOn (recoveredAbel v) (Ioo l r) ∧ ∀ y ∈ Ioo l r,
        0 < v y ∧ HasDerivAt (recoveredAbel v) ((v y)⁻¹ / time v 1) y := by
  obtain ⟨l,r,hs,hv'⟩ := speed_interval hv ha
  have hin : AnalyticOnNhd ℝ (fun y => (v y)⁻¹) (Ioo l r) :=
    fun y hy => (hv' y hy).2.inv (hv' y hy).1.ne'
  have hc := hin.continuousOn
  have hd (y : ℝ) (hy : y ∈ Ioo l r) : HasDerivAt (time v) ((v y)⁻¹) y := by
    have h₀ := hs (left_mem_Icc.mpr zero_le_one)
    exact intervalIntegral.integral_hasDerivAt_right
      (hc.mono (ordConnected_Ioo.uIcc_subset h₀ hy)).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc y hy) (hin y hy).continuousAt
  have he (y : ℝ) (hy : y ∈ Ioo l r) :
      HasDerivAt (recoveredAbel v) ((v y)⁻¹ / time v 1) y :=
    ((hd y hy).div_const (time v 1)).sub_const 1
  have ht : AnalyticOnNhd ℝ (time v) (Ioo l r) :=
    fun y hy => analytic_of_hasDerivAt (hin y hy)
      ((isOpen_Ioo.eventually_mem hy).mono hd)
  have hA : AnalyticOnNhd ℝ (recoveredAbel v) (Ioo l r) :=
    fun y hy => (ht y hy).div_const.sub analyticAt_const
  refine ⟨l,r,hs,hA,?_,fun y hy => ⟨(hv' y hy).1,he y hy⟩⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _) hA.continuousOn
  intro y hy
  have hy' := interior_subset hy
  rw [(he y hy').deriv]
  exact div_pos (inv_pos.mpr (hv' y hy').1) (time_pos hv)

theorem abel_analytic (hv : Speed a b v) (ha : AnalyticOnNhd ℝ v (Icc 0 1)) :
    AnalyticOnNhd ℝ (recoveredAbel v) (Icc 0 1) := by
  obtain ⟨_,_,hs,hA,_⟩ := abel_interval hv ha
  exact hA.mono hs

theorem abel_hasDerivAt_germ (hv : Speed a b v) (ha : AnalyticOnNhd ℝ v (Icc 0 1))
    (hx : x ∈ Icc (0:ℝ) 1) :
    ∀ᶠ y in 𝓝 x, HasDerivAt (recoveredAbel v) ((v y)⁻¹ / time v 1) y := by
  obtain ⟨_,_,hs,_,_,hd⟩ := abel_interval hv ha
  exact (isOpen_Ioo.eventually_mem (hs hx)).mono fun y hy => (hd y hy).2

theorem abel_deriv_germ (hv : Speed a b v) (ha : AnalyticOnNhd ℝ v (Icc 0 1))
    (hx : x ∈ Icc (0:ℝ) 1) :
    ∀ᶠ y in 𝓝 x, deriv (recoveredAbel v) y = (v y)⁻¹ / time v 1 :=
  (abel_hasDerivAt_germ hv ha hx).mono fun _ h => h.deriv

theorem abel_deriv_pos (hv : Speed a b v) (ha : AnalyticOnNhd ℝ v (Icc 0 1))
    (hx : x ∈ Icc (0:ℝ) 1) : 0 < deriv (recoveredAbel v) x := by
  rw [(abel_deriv_germ hv ha hx).self_of_nhds]
  exact div_pos (inv_pos.mpr (hv.pos.trans_le (hv.lower x hx))) (time_pos hv)

end TetrationEnergy.Single.Recover
