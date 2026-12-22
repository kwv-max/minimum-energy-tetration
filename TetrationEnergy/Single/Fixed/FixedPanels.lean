import TetrationEnergy.Single.Fixed.FixedResidual

/-! A reduction of the remaining residual certificate to finite panels.
The midpoint, derivative, and cost conditions in `panel` are exactly the
quantities that need checking on each subinterval. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set MeasureTheory Filter
open scoped ComplexConjugate

structure Panel (f : ℝ → ℂ) (s t cost : ℝ) : Prop where
  point : ∀ x ∈ Icc s t, ‖f x‖ < 0.0005 ∧ ‖deriv f x‖ < 0.002
  integral : (∫ x in s..t, ‖f x‖) ≤ cost

theorem panel {f : ℝ → ℂ} (hf : Differentiable ℝ f) {s t c R Z D : ℝ}
    (hs : s = c - R) (ht : t = c + R) (hr : 0 ≤ R)
    (hd : ∀ x ∈ Icc s t, ‖deriv f x‖ ≤ D) (hd' : D < 0.002)
    (hm : ‖f c‖ + D*R ≤ Z) (hz : Z < 0.0005) :
    Panel f s t (2*R*Z) := by
  have hc : c ∈ Icc s t := ⟨by linarith,by linarith⟩
  have hp : 0 ≤ D := (norm_nonneg _).trans (hd _ hc)
  have hb (x : ℝ) (hx : x ∈ Icc s t) : ‖f x‖ ≤ Z := by
    have he := (convex_Icc s t).norm_image_sub_le_of_norm_deriv_le (fun x _ => hf x) hd hc hx
    have he' : ‖x-c‖ ≤ R := by
      rw [Real.norm_eq_abs,abs_le]
      exact ⟨by linarith only [hs,hx.1],by linarith only [ht,hx.2]⟩
    have hk := he.trans (mul_le_mul_of_nonneg_left he' hp)
    exact (norm_le_norm_sub_add (f x) (f c)).trans (by linarith only [hk,hm])
  refine ⟨fun x hx => ⟨(hb _ hx).trans_lt hz,(hd _ hx).trans_lt hd'⟩,?_⟩
  have hi := intervalIntegral.integral_mono_on (μ := volume) (hc.1.trans hc.2)
    (hf.continuous.norm.intervalIntegrable _ _) intervalIntegrable_const hb
  rw [intervalIntegral.integral_const,smul_eq_mul,show t - s = 2*R by linarith] at hi
  exact hi

theorem Panel.append {f : ℝ → ℂ} (hf : Continuous f) {s x t c d : ℝ}
    (h₁ : Panel f s x c) (h₂ : Panel f x t d) : Panel f s t (c+d) := by
  constructor
  · intro y hy
    rcases le_total y x with he|he
    · exact h₁.point y ⟨hy.1,he⟩
    · exact h₂.point y ⟨he,hy.2⟩
  · rw [← intervalIntegral.integral_add_adjacent_intervals
      (hf.norm.intervalIntegrable s x) (hf.norm.intervalIntegrable x t)]
    exact add_le_add h₁.integral h₂.integral

private theorem exp_far : exp (-0.60*16) < 0.00009 := by
  have he : (2.7:ℝ)^9 ≤ exp 9 := by
    rw [show (9:ℝ) = (↑(9:ℕ) : ℝ)*1 by norm_num, exp_nat_mul]
    exact pow_le_pow_left₀ (by norm_num) (le_trans (by norm_num) exp_one_gt_d9.le) 9
  have hh : (12000:ℝ) < exp (9+0.6) := by
    rw [exp_add]
    exact lt_of_lt_of_le (by norm_num) (mul_le_mul he (add_one_le_exp _)
      (by norm_num) (exp_pos _).le)
  rw [show (-0.60:ℝ)*16 = -(9+0.6) by norm_num,exp_neg,← one_div,div_lt_iff₀ (exp_pos _)]
  linarith only [hh]

private theorem integral_far (R : ℝ) : (∫ t in (16:ℝ)..R, exp (-0.60*t)) ≤ 0.00015 := by
  have hd (t : ℝ) : HasDerivAt (fun x : ℝ => exp (-0.60*x) / (-0.60))
      (exp (-0.60*t)) t := by
    refine ((((hasDerivAt_id' t).const_mul (-0.60)).exp).div_const (-0.60)).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
    ((show Continuous (fun t : ℝ => exp (-0.60*t)) by fun_prop).intervalIntegrable _ _)]
  rw [← sub_div,div_le_iff_of_neg (by norm_num)]
  linarith only [exp_far,exp_pos (-0.60*R)]

namespace Fit
variable {L r A : ℝ} {l : Pairs}

theorem E_diff (h : Fit L l r A) : Differentiable ℝ (E L l) := by
  intro x
  obtain ⟨_,hd,_⟩ := h.E_derivative x
  exact hd.differentiableAt

theorem residual_sup (h : Fit L l r A) {cost : ℝ} (hc : Panel (E L l) 0 16 cost)
    (x : ℝ) : ‖E L l x‖ < 0.0005 ∧ ‖deriv (E L l) x‖ < 0.002 := by
  rcases le_total 16 |x| with hx | hx
  · have he := (exp_le_exp.mpr (mul_le_mul_of_nonpos_left hx (by norm_num :
      (-0.60:ℝ) ≤ 0))).trans_lt exp_far
    exact ⟨(h.residual_tail hx).1.trans (he.trans (by norm_num)),
      (h.residual_tail hx).2.trans (he.trans (by norm_num))⟩
  have hi := hc.point |x| ⟨abs_nonneg _,hx⟩
  rcases le_total 0 x with hs|hs
  · rwa [abs_of_nonneg hs] at hi
  · rwa [abs_of_nonpos hs,E_neg,Complex.norm_conj,h.E_derivative_symmetry] at hi

theorem residual_mass (h : Fit L l r A) {cost : ℝ} (hc : Panel (E L l) 0 16 cost)
    (hk : cost < 0.00185) : Integrable (E L l) ∧ (∫ t : ℝ, ‖E L l t‖) < 0.004 := by
  have hd := h.E_diff.continuous
  have hu : ∀ᶠ R : ℝ in atTop, (∫ t in -R..R, ‖E L l t‖) ≤ 2*(cost+0.00015) := by
    filter_upwards [eventually_ge_atTop (16:ℝ)] with R hr
    have hf : (∫ t in (16:ℝ)..R, ‖E L l t‖) ≤ 0.00015 := by
      refine le_trans (intervalIntegral.integral_mono_on hr (hd.norm.intervalIntegrable _ _)
        ((show Continuous (fun t : ℝ => exp (-0.60*t)) by fun_prop).intervalIntegrable _ _)
        ?_) (integral_far R)
      intro t ht
      have ht' := h.residual_tail (ht.1.trans (le_abs_self _))
      rw [abs_of_nonneg (le_trans (by norm_num) ht.1)] at ht'
      exact ht'.1.le
    have hm : (∫ t in -R..(0:ℝ), ‖E L l t‖) = ∫ t in (0:ℝ)..R, ‖E L l t‖ := by
      have ht := intervalIntegral.integral_comp_neg (fun t => ‖E L l t‖) (a := 0) (b := R)
      simp only [neg_zero,E_neg,Complex.norm_conj] at ht
      exact ht.symm
    rw [← intervalIntegral.integral_add_adjacent_intervals (hd.norm.intervalIntegrable (-R) 0)
      (hd.norm.intervalIntegrable 0 R),hm,← two_mul,
      ← intervalIntegral.integral_add_adjacent_intervals (hd.norm.intervalIntegrable 0 16)
      (hd.norm.intervalIntegrable 16 R)]
    exact mul_le_mul_of_nonneg_left (add_le_add hc.integral hf) (by norm_num)
  have hi : Integrable (E L l) := integrable_of_intervalIntegral_norm_bounded _
    (fun _ => hd.integrableOn_Ioc) tendsto_neg_atTop_atBot tendsto_id hu
  exact ⟨hi, (le_of_tendsto (intervalIntegral_tendsto_integral hi.norm
    tendsto_neg_atTop_atBot tendsto_id) hu).trans_lt (by linarith only [hk])⟩

end Fit
end TetrationEnergy.Single.Fixed
