import TetrationEnergy.Single.Fixed.Branch.FixedGSeam
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.MeanValue

/-! One damped fixed-point iteration works on both strips. We use it for
injectivity on the wide strip, and for existence on the narrow one. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

namespace Gluing

def band (r : ℝ) := {z : ℂ | |z.im| ≤ r}

theorem band_convex (r : ℝ) : Convex ℝ (band r) := by
  have he : band r = {z : ℂ | -r ≤ z.im} ∩ {z : ℂ | z.im ≤ r} := by
    ext z
    simp only [band,Set.mem_setOf_eq,Set.mem_inter_iff,abs_le]
  rw [he]
  exact (convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _)

def step (L : ℝ) (z : ℂ) := z - G L z/2

private theorem damped {D : ℂ} {k : ℝ} (hd : D ≠ 0) (hk : 0 ≤ k)
    (hh : (4-4*k^2)*‖D‖^2 ≤ 4*D.re-1) : ‖1-D⁻¹/2‖ ≤ k := by
  rw [show 1-D⁻¹/2 = (2*D-1)/D/2 by field_simp,
    norm_div,norm_div,Complex.norm_two,div_le_iff₀ (by norm_num : (0 : ℝ) < 2),
    div_le_iff₀ (norm_pos_iff.mpr hd)]
  apply le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (by positivity)
  rw [sub_one_sq,norm_mul,Complex.norm_two,mul_re]
  norm_num
  linarith only [hh]

theorem damped_wide {D : ℂ} (hd : D ≠ 0) (hr : 0.56 < D.re) (hb : ‖D-2‖ < 2) :
    ‖1-D⁻¹/2‖ ≤ 0.991 := by
  have hh := norm_le_norm_sub_add D 2
  rw [Complex.norm_two] at hh
  have hu : ‖D‖ ≤ 4 := by linarith only [hh,hb]
  apply damped hd (by norm_num)
  linarith only [hr,pow_le_pow_left₀ (norm_nonneg _) hu 2]

theorem damped_narrow {D : ℂ} (hd : D ≠ 0) (hb : ‖D-1‖ < 0.36) :
    ‖1-D⁻¹/2‖ ≤ 0.634 := by
  have hr := (re_le_norm _).trans_lt hb
  rw [sub_re,one_re] at hr
  have hh := pow_le_pow_left₀ (norm_nonneg _) hb.le 2
  rw [sub_one_sq] at hh
  apply damped hd (by norm_num)
  linarith only [hr,hh]

end Gluing

namespace Certificate
variable {L : ℝ} {z : ℂ}

theorem step_deriv (h : Certificate L) (hc : Chart z) :
    HasDerivAt (step L) (1-deriv (G L) z/2) z :=
  (hasDerivAt_id' z).fun_sub ((h.G_analytic hc).differentiableAt.hasDerivAt.div_const 2)

private theorem step_ends (h : Certificate L) (ht : 3 ≤ |z.re|) :
    ‖1-deriv (G L) z/2‖ ≤ 0.55 := by
  have hh := norm_le_norm_sub_add (2-deriv (G L) z) 1
  rw [show (2:ℂ)-deriv (G L) z-1 = -(deriv (G L) z-1) by ring,norm_neg,norm_one] at hh
  rw [show 1-deriv (G L) z/2 = (2-deriv (G L) z)/2 by ring,norm_div,Complex.norm_two]
  linarith only [hh,(h.G_ends ht).2,exp_end ht]

theorem step_wide (h : Certificate L) (hs : |z.im| ≤ 2.43) :
    ‖1-deriv (G L) z/2‖ ≤ 0.991 := by
  rcases le_total |z.re| 3 with ht|ht
  · obtain ⟨hr,hb⟩ := disk_wide (c₁_bound h) (U_wide hs) (U_parabola hs)
      (h.G_reciprocal_bound hs ht)
    simpa only [inv_inv] using damped_wide (inv_ne_zero (h.G_deriv_ne (strip_chart hs))) hr hb
  · exact (h.step_ends ht).trans (by norm_num)

theorem step_narrow (h : Certificate L) (hs : |z.im| ≤ θ L) :
    ‖1-deriv (G L) z/2‖ ≤ 0.634 := by
  rcases le_total |z.re| 3 with ht|ht
  · have hs' : |z.im| ≤ 2.43 := by linarith only [h.theta.2,hs]
    have hb := disk_narrow (c₁_bound h) (U_narrow h hs) (h.G_reciprocal_bound hs' ht)
    simpa only [inv_inv] using damped_narrow (inv_ne_zero (h.G_deriv_ne (strip_chart hs'))) hb
  · exact (h.step_ends ht).trans (by norm_num)

theorem step_lipschitz (h : Certificate L) {r k : ℝ} (hr : r ≤ 2.43)
    (hb : ∀ {t : ℂ}, |t.im| ≤ r → ‖1-deriv (G L) t/2‖ ≤ k)
    {x y : ℂ} (hx : |x.im| ≤ r) (hy : |y.im| ≤ r) :
    ‖step L x - step L y‖ ≤ k*‖x-y‖ :=
  (band_convex r).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f' := fun t => 1-deriv (G L) t/2)
    (fun _ ht => (h.step_deriv (strip_chart (le_trans ht hr))).hasDerivWithinAt)
    (fun _ ht => hb ht) hy hx

theorem G_injective (h : Certificate L) : Set.InjOn (G L) (band 2.43) := by
  intro x hx y hy he
  have hh := h.step_lipschitz le_rfl h.step_wide hx hy
  rw [step,step,he,sub_sub_sub_cancel_right] at hh
  exact sub_eq_zero.mp (norm_le_zero_iff.mp (by linarith only [hh]))

end Certificate
end TetrationEnergy.Single.Fixed
