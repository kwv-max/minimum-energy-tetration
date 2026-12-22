import TetrationEnergy.Single.Fixed.Branch.FixedGDecay

/-! Uniform analytic control for all lower continuation steps in the
outer region. Bounds hold for every intermediate iterate. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing

namespace Gluing

theorem mul_error {a b : ℂ} {p q : ℝ} (ha : ‖a-1‖ ≤ p)
    (hb : ‖b-1‖ ≤ Real.exp q - 1) :
    ‖a*b-1‖ ≤ Real.exp (p+q) - 1 := by
  have hbn : ‖b‖ ≤ Real.exp q := by
    have hn := norm_le_norm_sub_add b 1
    rw [norm_one] at hn
    linarith only [hn,hb]
  have h1 : ‖a-1‖ ≤ Real.exp p - 1 := by linarith only [ha,Real.add_one_le_exp p]
  have hm := mul_le_mul h1 hbn (norm_nonneg _) ((norm_nonneg _).trans h1)
  rw [show a*b-1 = (a-1)*b+(b-1) by ring,Real.exp_add]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  linarith only [hb,hm]

theorem inv_error {d : ℂ} {t : ℝ} (ht : t ≤ 1) (he : ‖d-1‖ < 0.019*t) :
    ‖d⁻¹-1‖ < 0.02*t := by
  have ht' : 0 < t := by linarith only [norm_nonneg (d-1),he]
  have hp : 0.98 < ‖d‖ := by
    have hn := norm_le_norm_sub_add (1 : ℂ) d
    rw [norm_one,norm_sub_rev] at hn
    linarith only [ht,he,hn]
  have hd : 0 < ‖d‖ := lt_trans (by norm_num) hp
  rw [← one_div,div_sub_one (norm_pos_iff.mp hd),norm_div,norm_sub_rev,div_lt_iff₀ hd]
  linarith only [he,mul_lt_mul_of_pos_left hp ht',ht']

end Gluing

namespace Certificate
variable {L x : ℝ} {z : ℂ} {n : ℕ}

theorem down_iterate_bound (h : Certificate L) (hx : 8.5 ≤ x)
    (hz : x/1.41 ≤ |z.re|) (hn : (n : ℝ) ≤ steps x) :
    x/1.41 - 0.42*n ≤ |((down L)^[n] z).re| ∧ AnalyticAt ℂ ((down L)^[n]) z ∧
    ‖deriv ((down L)^[n]) z - 1‖ ≤ Real.exp (n * (2*Real.exp (-radius x))) - 1 := by
  induction n with
  | zero =>
    rw [Function.iterate_zero]
    exact ⟨by simpa,analyticAt_id,by simp⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hn
    have hn' : (n : ℝ) ≤ steps x := by linarith only [hn]
    obtain ⟨hr,ha,hd⟩ := ih hn'
    let t := (down L)^[n] z
    have hr' : radius x ≤ |t.re| := by
      unfold radius t
      linarith only [hr,hn']
    have ht : 3 ≤ |t.re| := by linarith only [hr',radius_bound hx,hx]
    have hc := end_chart ht
    rw [Function.iterate_succ']
    refine ⟨?_,(h.down_analytic hc).comp ha,?_⟩
    · rw [Function.comp_apply,down_re,Nat.cast_succ]
      have hg := (abs_re_le_norm _).trans_lt (h.G_end_bounds ht).1
      rw [sub_re] at hg
      have hb : |t.re| ≤ |(G L t).re - t.re| + |(G L t).re| := by
        have hu := norm_le_norm_sub_add t.re (G L t).re
        rw [norm_sub_rev] at hu
        simpa only [Real.norm_eq_abs] using hu
      unfold t at hg hb
      linarith only [hg,hb,hr]
    · rw [deriv_comp _ (h.down_analytic hc).differentiableAt ha.differentiableAt,
        h.down_deriv hc,Nat.cast_succ,add_mul,one_mul,add_comm]
      exact mul_error ((h.G_ends ht).2.le.trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hr')) (by norm_num))) hd

theorem down_iterate (h : Certificate L) (hx : 8.5 ≤ x)
    (hz : x/1.41 ≤ |z.re|) (hn : (n : ℝ) ≤ steps x) :
    5.3 < |((down L)^[n] z).re| ∧ AnalyticAt ℂ ((down L)^[n]) z ∧
    ‖deriv ((down L)^[n]) z - 1‖ < 0.019*weight x ∧
    ‖(deriv ((down L)^[n]) z)⁻¹ - 1‖ < 0.02*weight x := by
  obtain ⟨hr,ha,hd⟩ := h.down_iterate_bound hx hz hn
  have he := hd.trans_lt (product_error hx hn)
  refine ⟨?_,ha,he,inv_error (weight_le hx) he⟩
  have hb := radius_bound hx
  unfold radius at hb
  linarith only [hx,hb,hn,hr]

end Certificate
end TetrationEnergy.Single.Fixed
