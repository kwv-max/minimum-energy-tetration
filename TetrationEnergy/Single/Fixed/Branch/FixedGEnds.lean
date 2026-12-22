import TetrationEnergy.Single.Fixed.Branch.FixedGBase
import Mathlib.Data.Real.Sign

/-! Both infinite ends of the complex seam. All estimates are uniform in
the imaginary part. No cut in the imaginary direction is used here. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

namespace Gluing

theorem exp_end {x : ℝ} (hx : 3 ≤ x) : Real.exp (-x) < 0.05 := by
  rw [Real.exp_neg,← one_div,div_lt_iff₀ (Real.exp_pos _)]
  linarith only [exp_three.1,Real.exp_le_exp.mpr hx]

theorem right_chart {z : ℂ} (ht : 3 ≤ z.re) :
    Chart z ∧ ‖Pq z‖ ≤ 1.06 ∧ ‖Qq z‖ ≤ 1.06 * Real.exp (-z.re) := by
  have he : ‖exp (-z)‖ = Real.exp (-z.re) := by rw [norm_exp,neg_re]
  have hd : 0.95 < ‖1+exp (-z)‖ := by
    have hh := norm_le_norm_sub_add (1:ℂ) (-exp (-z))
    rw [norm_one,sub_neg_eq_add,norm_neg,he] at hh
    linarith only [hh,exp_end ht]
  have hd' : 0 < ‖1+exp (-z)‖ := lt_trans (by norm_num) hd
  have hp : ‖Pq z‖ ≤ 1.06 := by
    rw [← Qq_neg,Qq,norm_inv,← one_div,div_le_iff₀ hd']
    linarith only [hd]
  have hq : ‖Qq z‖ ≤ 1.06 * Real.exp (-z.re) := by
    rw [← Pq_neg,Pq,norm_div,he,div_le_iff₀ hd']
    linarith only [mul_lt_mul_of_pos_left hd (Real.exp_pos (-z.re)), Real.exp_pos (-z.re)]
  have hn := ne_neg (norm_pos_iff.mp hd')
  rw [neg_neg] at hn
  exact ⟨⟨hn,hp.trans (by norm_num),by linarith only [hq,exp_end ht]⟩,hp,hq⟩

theorem end_chart {z : ℂ} (ht : 3 ≤ |z.re|) : Chart z := by
  rcases le_total 0 z.re with hh|hh
  · rw [abs_of_nonneg hh] at ht
    exact (right_chart ht).1
  · rw [abs_of_nonpos hh] at ht
    have he := (right_chart (z := -z) (by rwa [neg_re])).1.neg
    rwa [neg_neg] at he

end Gluing

namespace Certificate
variable {L : ℝ} {z : ℂ}

theorem G_right (h : Certificate L) (ht : 3 ≤ z.re) :
    ‖G L z - z + (ℓ L : ℂ)‖ < 2*Real.exp (-z.re) ∧
    ‖deriv (G L) z - 1‖ < 2*Real.exp (-z.re) := by
  obtain ⟨hc,hp,hq⟩ := right_chart ht
  have he := Real.exp_pos (-z.re)
  have hb : ‖Yc L z‖ ≤ 1.42 * Real.exp (-z.re) := by
    rw [Yc,norm_mul,h.theta_norm]
    have hk := mul_le_mul h.theta.2.le hq (norm_nonneg _) (by norm_num)
    linarith only [hk,he]
  have hb' : ‖Yc L z‖ ≤ 0.08 := by linarith only [hb,exp_end ht]
  have ha : ‖X L z‖ ≤ 1.42 := by
    rw [X,norm_mul,h.theta_norm]
    exact (mul_le_mul h.theta.2.le hp (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hd : ‖X L z - (θ L : ℂ)‖ = ‖Yc L z‖ := by
    rw [show X L z - (θ L : ℂ) = -Yc L z by linear_combination XY_sum hc L,norm_neg]
  constructor
  · have hk := H_near (w := X L z) h (hd.le.trans hb')
    rw [hd,H_endpoint h] at hk
    rw [show G L z-z+(ℓ L : ℂ) = (H (X L z) - -(ℓ L : ℂ)) - H (Yc L z) by
      unfold G; ring]
    refine (norm_sub_le _ _).trans_lt ?_
    linarith only [hk,H_small (h.Yc_ne hc) hb',hb,he]
  · have h₁ : ‖deriv H (X L z)‖ ≤ 1.1 :=
      (H_deriv_bound (h.X_ne hc) ha).trans (by linarith only [ha])
    have h₂ : ‖deriv H (Yc L z)‖ ≤ 0.06 :=
      (H_deriv_bound (h.Yc_ne hc) (hb'.trans (by norm_num))).trans (by linarith only [hb'])
    rw [(h.G_deriv hc).deriv,add_sub_cancel_left,mul_right_comm (θ L : ℂ) (Pq z),
      ← Yc, norm_mul,norm_mul]
    have hu := (norm_add_le _ _).trans (add_le_add h₁ h₂)
    have hv := mul_le_mul hb hp (norm_nonneg _) (by positivity)
    exact (mul_le_mul hv hu (norm_nonneg _) (by positivity)).trans_lt (by linarith only [he])

theorem G_left (h : Certificate L) (ht : z.re ≤ -3) :
    ‖G L z - z - (ℓ L : ℂ)‖ < 2*Real.exp z.re ∧
    ‖deriv (G L) z - 1‖ < 2*Real.exp z.re := by
  have hx := h.G_right (z := -z) (by rw [neg_re]; linarith)
  have hc := end_chart (z := z) (by linarith [neg_le_abs z.re])
  rw [G_odd,neg_re,neg_neg,h.G_deriv_even hc,
    show -G L z - -z + (ℓ L : ℂ) = -(G L z-z-(ℓ L : ℂ)) by ring,norm_neg] at hx
  exact hx

theorem G_ends (h : Certificate L) (ht : 3 ≤ |z.re|) :
    ‖G L z - z + (↑(Real.sign z.re * ℓ L) : ℂ)‖ < 2*Real.exp (-|z.re|) ∧
    ‖deriv (G L) z - 1‖ < 2*Real.exp (-|z.re|) := by
  rcases le_total 0 z.re with hs|hs
  · rw [abs_of_nonneg hs] at ht ⊢
    rw [Real.sign_of_pos (by linarith : 0 < z.re),one_mul]
    exact h.G_right ht
  · rw [abs_of_nonpos hs] at ht ⊢
    rw [Real.sign_of_neg (by linarith : z.re < 0),neg_one_mul,ofReal_neg,
      ← sub_eq_add_neg,neg_neg]
    exact h.G_left (by linarith)

theorem G_end_bounds (h : Certificate L) (ht : 3 ≤ |z.re|) :
    ‖G L z - z‖ < 0.42 ∧ 0.73 < (deriv (G L) z).re ∧ |(deriv (G L) z).im| < 1 := by
  obtain ⟨ha,hb⟩ := h.G_ends ht
  have he := exp_end ht
  have hs : ‖(↑(Real.sign z.re * ℓ L) : ℂ)‖ = ℓ L := by
    rw [norm_real,Real.norm_eq_abs,abs_mul,abs_of_pos (by linarith [h.ell.1] : 0 < ℓ L)]
    rcases le_total 0 z.re with hs|hs
    · rw [abs_of_nonneg hs] at ht
      rw [Real.sign_of_pos (by linarith : 0 < z.re),abs_one,one_mul]
    · rw [abs_of_nonpos hs] at ht
      rw [Real.sign_of_neg (by linarith : z.re < 0),abs_neg,abs_one,one_mul]
  have hl := norm_le_norm_sub_add (G L z-z) (-(↑(Real.sign z.re * ℓ L) : ℂ))
  rw [sub_neg_eq_add,norm_neg,hs] at hl
  have hr := abs_lt.mp ((abs_re_le_norm _).trans_lt hb)
  have hi := (abs_im_le_norm _).trans_lt hb
  rw [sub_re,one_re] at hr
  rw [sub_im,one_im,sub_zero] at hi
  exact ⟨by linarith only [ha,hl,h.ell.2,he],by linarith only [hr.1,he],
    by linarith only [hi,he]⟩

end Certificate
end TetrationEnergy.Single.Fixed
