import TetrationEnergy.Single.Orbit.OrbitChart

/-! Two elementary disk estimates. The derivative of the logarithmic
parameter grows at most exponentially in the absolute abscissa. On a
trimmed strip the ratio of the corner factor to the disk gap is bounded. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp
open scoped Real

variable {L T : ℝ} {σ ψ D V : ℂ → ℂ} {z w a b : ℂ}

def radialCost (T : ℝ) := 4 / ‖1 - (Maps.a T)^2‖
def angularCost (T : ℝ) := Real.sin T / Real.sin 0.03

theorem radial_pos (hT : T ∈ Ioo (0:ℝ) π) : 0 < radialCost T :=
  div_pos (by norm_num) (norm_pos_iff.mpr (Maps.one_sub_sq hT))

theorem sin_margin : 0 < Real.sin 0.03 :=
  Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.pi_gt_three])

theorem angular_pos (hT : T ∈ Ioo (0:ℝ) π) : 0 < angularCost T :=
  div_pos (Real.sin_pos_of_mem_Ioo hT) sin_margin

theorem denominator (T : ℝ) (z : ℂ) :
    ‖1 - Maps.a T * exp z‖^2 ≤ 4 * Real.exp |z.re| * Real.exp z.re := by
  have hu := norm_sub_le 1 (Maps.a T * exp z)
  rw [norm_one,norm_mul,Maps.a_norm,one_mul,norm_exp] at hu
  have h₁ := Real.exp_le_exp.mpr (neg_le_abs z.re)
  have h₂ := Real.exp_le_exp.mpr (le_abs_self z.re)
  have h₃ := Real.one_le_exp_iff.mpr (abs_nonneg z.re)
  calc
    _ ≤ (1 + Real.exp z.re)^2 := pow_le_pow_left₀ (norm_nonneg _) hu _
    _ = (Real.exp (-z.re) + 2 + Real.exp z.re) * Real.exp z.re := by
      rw [add_mul,add_mul,← Real.exp_add,neg_add_cancel,Real.exp_zero]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [h₁,h₂,h₃]) (Real.exp_pos _).le

theorem radial_bound (hT : T ∈ Ioo (0:ℝ) π) (hw : w ∈ disk) :
    ‖deriv (Maps.logParam T) w‖ ≤ radialCost T * Real.exp |(Maps.logParam T w).re| := by
  have hm := ball_subset_away T hw
  have hn := Maps.frac_den (T := T) (w := w) (fun h => hm.2 (Or.inr h))
  have hd := Maps.one_sub_sq hT
  have hf := Maps.frac_ne hm
  have he : 1 - Maps.a T * Maps.frac T w = (1 - (Maps.a T)^2)/(1-Maps.a T*w) := by
    unfold Maps.frac Corner.parameter
    field_simp
    ring
  have hg : deriv (Maps.logParam T) w =
      -((1 - Maps.a T * exp (Maps.logParam T w))^2) /
        ((1 - (Maps.a T)^2) * exp (Maps.logParam T w)) := by
    rw [Maps.logParam_deriv hT hm,Maps.exp_logParam hm,he]
    field_simp
    ring
  have hp := norm_pos_iff.mpr hd
  rw [hg,norm_div,norm_neg,norm_pow,norm_mul,norm_exp,radialCost]
  rw [div_le_iff₀ (mul_pos hp (Real.exp_pos _))]
  apply (denominator T (Maps.logParam T w)).trans
  exact le_of_eq (by field_simp)

theorem angular_bound (hT : T ∈ Ioo (0:ℝ) π) (hw : w ∈ disk)
    (hs : (Maps.logParam T w).im ∈ Icc 0.03 (π-0.03)) :
    ‖diskFactor T w‖ / (1-‖w‖^2) ≤ angularCost T := by
  have hh := Strip.chi_ratio hT (Maps.logParam_open hT hw)
  rw [Maps.chi_logParam hT (ball_subset_away T hw)] at hh
  rw [hh,angularCost]
  apply div_le_div_of_nonneg_left (Real.sin_pos_of_mem_Ioo hT).le sin_margin
  rcases le_total (Maps.logParam T w).im (π/2) with ht|ht
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos]) ht hs.1
  · rw [← Real.sin_pi_sub (Maps.logParam T w).im]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos])
      (by linarith only [ht]) (by linarith only [hs.2])

namespace Shape
variable (s : Shape L T σ)
include s

theorem density_bound (p : Sewing L ψ D) (c : Window L T σ z V w a b)
    (hz : z ∈ basin L) (hr : Hit σ T z) :
    density T (W L T σ ψ) V w ≤
      (‖deriv (low L ψ) z‖ * (radialCost T * Real.exp |(Maps.logParam T w).re|))^2 *
        angularCost T := by
  have hs := (s.far_control c.slab (by rw [c.re_eq]; exact hr.1)).1
  have hd := radial_bound s.angle c.disk_mem
  rw [density,s.window_speed p c hz (s.hit_U hr),norm_mul,norm_mul,mul_div_assoc]
  refine mul_le_mul (pow_le_pow_left₀ (by positivity) ?_ 2)
    (angular_bound s.angle c.disk_mem c.margin)
    (div_nonneg (norm_nonneg _) (disk_gap c.disk_mem).le) (sq_nonneg _)
  exact mul_le_mul_of_nonneg_left
    ((mul_le_of_le_one_left (norm_nonneg _) hs).trans hd) (norm_nonneg _)

theorem window_growth :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {z V w a b}, Window L T σ z V w a b → Hit σ T z →
      |(Maps.logParam T w).re| ≤ 1.51 * |z.re| + C := by
  obtain ⟨C,hC,h⟩ := s.row_growth
  refine ⟨C,hC,fun {z V w a b} c hz => ?_⟩
  have hb := h _ c.slab (by rw [c.re_eq]; exact hz.1)
  rwa [c.re_eq,add_re,c.re_a,add_zero] at hb

end Shape
end TetrationEnergy.Single.Orbit
