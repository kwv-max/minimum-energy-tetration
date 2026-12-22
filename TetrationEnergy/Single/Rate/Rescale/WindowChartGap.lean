import TetrationEnergy.Single.Rate.Reference.EndCharts
import TetrationEnergy.Single.Rate.Rescale.WeightBase

/-!
# Depth and the weight ratio in strip coordinates

Use the exact Möbius identities on the closed strip. The depth vanishes
on either boundary line, while the denominator in the weight remains
nonzero at every finite point.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real
variable {T : ℝ} {z : ℂ}

theorem chi_depth_ratio (hT : T ∈ Ioo 0 π) (hz : z ∈ Strip.closedStrip) :
    depth (Strip.chi T z) / ‖diskFactor T (Strip.chi T z)‖ = sin z.im / sin T := by
  have ht := sin_pos_of_mem_Ioo hT
  have hw := diskFactor_pos (Strip.chi_mem_away hT hz).2
  rw [div_eq_div_iff hw.ne' ht.ne',depth]
  apply mul_right_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (Strip.chi_den_ne hT hz)))
  linear_combination sin T * Strip.chi_gap hT hz - sin z.im * Strip.chi_factor hT hz

theorem chi_depth_bounds (hT : T ∈ Ioo 0 π) (hz : z ∈ Strip.closedStrip)
    (hn : ‖1 - circleMap 0 1 T * Complex.exp z‖^2 ∈ Icc (1/2:ℝ) 2) :
    0 ≤ depth (Strip.chi T z) ∧
      2 * sin T * Real.exp z.re * sin z.im ≤ depth (Strip.chi T z) ∧
      depth (Strip.chi T z) ≤ 8 * sin T * Real.exp z.re := by
  have ht := sin_pos_of_mem_Ioo hT
  have hs := sin_nonneg_of_nonneg_of_le_pi hz.1 hz.2
  have hg := Strip.chi_gap hT hz
  have hd : 0 ≤ 1 - ‖Strip.chi T z‖^2 := nonneg_of_mul_nonneg_left
    (hg.symm ▸ (by positivity : 0 ≤ 4 * sin T * Real.exp z.re * sin z.im))
    (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1/2) hn.1)
  refine ⟨hd,?_,?_⟩
  · unfold depth
    linarith only [hg,mul_le_mul_of_nonneg_left hn.2 hd]
  unfold depth
  have he := mul_le_mul_of_nonneg_left (Real.sin_le_one z.im)
    (show 0 ≤ 4 * sin T * Real.exp z.re by positivity)
  linarith only [hg,mul_le_mul_of_nonneg_left hn.1 hd,he]

theorem eventually_chi_den (T : ℝ) {g : ℂ → ℂ}
    (h : Tendsto (fun s => Complex.exp (g s)) leftward (𝓝 0)) :
    ∀ᶠ s in leftward, ‖1 - circleMap 0 1 T * Complex.exp (g s)‖^2 ∈ Icc (1/2:ℝ) 2 := by
  have ht : Tendsto (fun s => ‖1 - circleMap 0 1 T * Complex.exp (g s)‖^2)
      leftward (𝓝 1) := by
    simpa using! (((h.const_mul (circleMap 0 1 T)).const_sub 1).norm.pow 2)
  exact ht.eventually (Icc_mem_nhds (by norm_num) (by norm_num))

/-- Uniform comparison of a complex exponential with its horizontal
growth on a strip enlarged by one unit in each vertical direction. -/
theorem exp_mul_bounds (σ : ℂ) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ s : ℂ, s.im ∈ Icc (-1) (π+1) →
      c * Real.exp (σ.re*s.re) ≤ ‖Complex.exp (σ*s)‖ ∧
        ‖Complex.exp (σ*s)‖ ≤ C * Real.exp (σ.re*s.re) := by
  let M := |σ.im| * (π+1)
  refine ⟨Real.exp (-M),Real.exp M,exp_pos _,exp_pos _,fun s hs => ?_⟩
  have hm : |-(σ.im*s.im)| ≤ M := by
    rw [abs_neg,abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith [hs.1,pi_pos],hs.2⟩)
      (abs_nonneg _)
  rw [Complex.norm_exp,Complex.mul_re,sub_eq_add_neg,add_comm,Real.exp_add]
  exact ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr (abs_le.mp hm).1) (exp_pos _).le,
    mul_le_mul_of_nonneg_right (exp_le_exp.mpr (abs_le.mp hm).2) (exp_pos _).le⟩

end TetrationEnergy.Single.Rate
