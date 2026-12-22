import TetrationEnergy.Single.Fixed.Branch.FixedGContraction
import Mathlib.Topology.MetricSpace.Contracting

/-! A quantitative image theorem for the narrow strip. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing
open scoped NNReal

theorem Gluing.band_closed (r : ℝ) : IsClosed (band r) :=
  isClosed_le Complex.continuous_im.abs continuous_const

private theorem half_im (z : ℂ) : (z/2).im = z.im/2 := by
  rw [div_im]
  norm_num
  ring

namespace Certificate
variable {L : ℝ} {z w : ℂ}

theorem step_vertical (h : Certificate L) (hz : |z.im| ≤ θ L) :
    |(step L z).im| ≤ 0.634*|z.im| := by
  have hr : θ L ≤ 2.43 := by linarith only [h.theta.2]
  have hzr : |(z.re : ℂ).im| ≤ θ L := by
    rw [ofReal_im,abs_zero];exact h.root.angle.1.le
  have he := (abs_im_le_norm _).trans (h.step_lipschitz hr h.step_narrow hz hzr)
  have hs : (step L (z.re : ℂ)).im = 0 := by rw [step,sub_im,h.G_real,half_im];simp
  have hd : ‖z - (z.re : ℂ)‖ = |z.im| := by
    rw [show z - (z.re : ℂ) = z.im * I by linear_combination -re_add_im z,
      norm_mul,norm_I,mul_one,norm_real,Real.norm_eq_abs]
  rwa [sub_im,hs,sub_zero,hd] at he

theorem G_vertical_lower (h : Certificate L) (hz : |z.im| ≤ θ L) :
    0.732*|z.im| ≤ |(G L z).im| := by
  have he := abs_le.mp (h.step_vertical hz)
  rw [step,sub_im,half_im] at he
  rcases le_total 0 z.im with hp|hn
  · rw [abs_of_nonneg hp] at he ⊢
    linarith only [he.2,le_abs_self (G L z).im]
  · rw [abs_of_nonpos hn] at he ⊢
    linarith only [he.1,neg_le_abs (G L z).im]

theorem G_covers (h : Certificate L) (hw : |w.im| ≤ 0.732*θ L) :
    ∃ z : ℂ, |z.im| ≤ θ L ∧ G L z = w := by
  let s := band (θ L)
  let f := fun z => step L z + w/2
  have hm : Set.MapsTo f s s := by
    intro z hz
    change |z.im| ≤ θ L at hz
    change |(step L z + w/2).im| ≤ θ L
    rw [add_im,half_im]
    refine (abs_add_le _ _).trans ?_
    rw [abs_div,abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hw,h.step_vertical hz,hz]
  let k : ℝ≥0 := ⟨0.634,by norm_num⟩
  have hc : ContractingWith k (hm.restrict f s s) := by
    refine ⟨show (0.634 : ℝ) < 1 by norm_num,hm.lipschitzOnWith_iff_restrict.mp ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    unfold f
    rw [add_sub_add_right_eq_sub]
    exact h.step_lipschitz (by linarith only [h.theta.2] : θ L ≤ 2.43) h.step_narrow hx hy
  have hz : (0 : ℂ) ∈ s := by
    change |(0 : ℂ).im| ≤ θ L
    rw [zero_im,abs_zero]; exact h.root.angle.1.le
  obtain ⟨z,hz',he,-⟩ := ContractingWith.exists_fixedPoint'
    (band_closed (θ L)).isComplete hm hc hz (edist_ne_top _ _)
  change z - G L z / 2 + w / 2 = z at he
  exact ⟨z,hz',by linear_combination -2*he⟩

theorem G_unique_preimage (h : Certificate L) (hw : |w.im| ≤ 0.73*θ L) :
    ∃! z : ℂ, |z.im| < θ L ∧ G L z = w := by
  obtain ⟨z,hz,he⟩ := h.G_covers (w := w) (by linarith only [hw,h.root.angle.1])
  have hz' : |z.im| < θ L := by
    have hv := h.G_vertical_lower hz
    rw [he] at hv
    linarith only [hv,hw,h.root.angle.1]
  refine ⟨z,⟨hz',he⟩,fun y hy => h.G_injective ?_ ?_ (hy.2.trans he.symm)⟩
  · change |y.im| ≤ 2.43
    linarith only [hy.1,h.theta.2]
  · change |z.im| ≤ 2.43
    linarith only [hz,h.theta.2]

end Certificate
end TetrationEnergy.Single.Fixed
