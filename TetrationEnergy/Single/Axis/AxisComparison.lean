import TetrationEnergy.Single.Axis.AxisIntegral

/-! Three closed-form comparisons for the translated inverse integrals.
The last one uses the tangent bound exp x ≥ 1 + x. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Axis
open Real Set MeasureTheory

def bottomCap (c h : ℝ) : ℝ :=
  if c = 0 then π-h else (exp (-c*h)-exp (-c*π))/c

private theorem int_affine_exp {r : ℝ} (hr : r ≠ 0) (a b : ℝ) :
    (∫ y in a..b, exp (-r*(y-π))) =
      (exp (-r*(a-π))-exp (-r*(b-π)))/r := by
  have hd (y : ℝ) : HasDerivAt (fun z => -exp (-r*(z-π))/r) (exp (-r*(y-π))) y := by
    refine (((((hasDerivAt_id' y).sub_const π).const_mul (-r)).exp.neg).div_const r).congr_deriv ?_
    field_simp
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun y => exp (-r*(y-π))) by fun_prop).intervalIntegrable _ _)]
  ring

private theorem int_bottom (c h : ℝ) :
    (∫ y in π+h..2*π, exp (-c*(y-π))) = bottomCap c h := by
  unfold bottomCap
  split_ifs with hc
  · simp [hc,intervalIntegral.integral_const]
    ring
  rw [int_affine_exp hc,add_sub_cancel_left,show 2*π-π = π by ring]

private theorem int_line (r h : ℝ) :
    (∫ y in π..π+h, 1-r*(y-π)) = h-r*h^2/2 := by
  have hd (y : ℝ) : HasDerivAt (fun z => (z-π) - r*(z-π)^2/2) (1-r*(y-π)) y := by
    have ht := (hasDerivAt_id' y).sub_const π
    refine (ht.fun_sub (((ht.pow 2).const_mul r).div_const 2)).congr_deriv ?_
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hd x)
    ((show Continuous (fun y => 1-r*(y-π)) by fun_prop).intervalIntegrable _ _)]
  ring

namespace Control

variable {F : ℝ → ℝ} {p : Parameters} {w h : ℝ}

theorem top_bound (H : Control p F) (hr : 0 < p.rate) (hc : 0 ≤ p.drift)
    (hw : w ∈ Icc 0 π) (hh : h ∈ Icc 0 π) :
    exp p.lo * travel F (π-w) (π+h) ≤ (exp (p.rate*w)-1)/p.rate + h := by
  have ha := sub_nonneg.mpr hw.2
  have hb := sub_le_self π hw.1
  have hd := le_add_of_nonneg_right (a := π) hh.1
  have he : π+h ≤ 2*π := by linarith only [hh.2]
  have hu := H.scaled_le (v := p.lo) ha hb (hd.trans he)
    (g := fun y => exp (-p.rate*(y-π))) (by fun_prop) (by
      intro y hy
      apply exp_le_exp.mpr
      linarith only [(H.left y ⟨ha.trans hy.1,hy.2⟩).1])
  have hv := H.scaled_le (v := p.lo) pi_pos.le hd he (g := fun _ => 1) continuous_const (by
    intro y hy
    apply exp_le_one_iff.mpr
    linarith only [mul_nonneg hc (sub_nonneg.mpr hy.1),(H.right y ⟨hy.1,hy.2.trans he⟩)])
  rw [int_affine_exp hr.ne',show -p.rate*(π-w-π) = p.rate*w by ring,
    sub_self,mul_zero,exp_zero] at hu
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,add_sub_cancel_left] at hv
  rw [← H.split ha hb hd he,mul_add]
  exact add_le_add hu hv

theorem bottom_bound (H : Control p F) (hh : h ∈ Icc 0 π) :
    exp p.lo * travel F (π+h) (2*π) ≤ bottomCap p.drift h := by
  rw [← int_bottom]
  refine H.scaled_le (add_nonneg pi_pos.le hh.1) (by linarith only [hh.2]) le_rfl
    (by fun_prop) ?_
  intro y hy
  apply exp_le_exp.mpr
  linarith only [H.right y ⟨(le_add_of_nonneg_right hh.1).trans hy.1,hy.2⟩]

theorem cross_bound (H : Control p F) (hw : w ∈ Icc 0 π) (hh : h ∈ Icc 0 0.8) :
    w + (h-p.rate*h^2/2) ≤ exp p.hi * travel F (π-w) (π+h) := by
  have ha := sub_nonneg.mpr hw.2
  have hb := sub_le_self π hw.1
  have hd := le_add_of_nonneg_right (a := π) hh.1
  have he : π+h ≤ 2*π := by linarith only [hh.2,pi_gt_three]
  have hu := H.le_scaled (v := p.hi) ha hb (hd.trans he)
    (g := fun _ => 1) continuous_const (by
      intro y hy
      exact one_le_exp_iff.mpr (sub_nonneg.mpr (H.left y ⟨ha.trans hy.1,hy.2⟩).2))
  have hv := H.le_scaled (v := p.hi) pi_pos.le hd he
    (g := fun y => 1-p.rate*(y-π)) (by fun_prop) (by
      intro y hy
      apply le_trans _ (add_one_le_exp _)
      linarith only [H.short y ⟨hy.1,hy.2.trans (add_le_add_right hh.2 _)⟩])
  rw [intervalIntegral.integral_const,smul_eq_mul,mul_one,sub_sub_cancel] at hu
  rw [int_line] at hv
  rw [← H.split ha hb hd he,mul_add]
  exact add_le_add hu hv

end Control

end TetrationEnergy.Single.Fixed.Axis

