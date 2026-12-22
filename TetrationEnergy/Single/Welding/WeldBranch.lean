import TetrationEnergy.Single.Welding.WeldSymmetry

/-! Two determinations of the logarithm across the vertical seam. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology Fixed
open scoped Real

variable {z : ℂ} {e : ℝ}

def safe (z : ℂ) := 1 - exp (-z) ∈ slitPlane

def between (e : ℝ) (z : ℂ) := e*z.im ∈ Ioo 0 (2*π)

theorem between.neg (hz : between e z) : between (-e) (-z) := by
  simpa [between] using hz

theorem between.open_set (e : ℝ) : IsOpen {z | between e z} :=
  isOpen_Ioo.preimage (continuous_const.mul continuous_im)

theorem between.safe (he : |e| = 1) (hz : between e z) : safe z := by
  have hh : |z.im| < 2*π := by
    rw [← one_mul |z.im|,← he,← abs_mul,abs_of_pos hz.1]
    exact hz.2
  have hn : z.im ≠ 0 := fun h => by have := hz.1; rw [h,mul_zero] at this; exact lt_irrefl _ this
  have hne := mt (Real.cos_eq_one_iff_of_lt_of_lt (abs_lt.mp hh).1 (abs_lt.mp hh).2).mp hn
  unfold Weld.safe
  rw [mem_slitPlane_iff,sub_re,sub_im,one_re,one_im,exp_re,exp_im,neg_im,Real.sin_neg,Real.cos_neg]
  by_cases h : Real.sin z.im = 0
  · left
    have hm := Real.sin_sq_add_cos_sq z.im
    rw [h] at hm
    have hcos : Real.cos z.im = -1 := by
      rcases sq_eq_one_iff.mp (show Real.cos z.im ^ 2 = 1 by linarith) with he'|he'
      · exact (hne he').elim
      · exact he'
    rw [hcos]
    linarith [Real.exp_pos (-z).re]
  · right
    rw [zero_sub]
    exact neg_ne_zero.mpr (mul_ne_zero (Real.exp_pos _).ne' (neg_ne_zero.mpr h))

theorem safe.exp_ne (h : safe z) : exp z - 1 ≠ 0 := by
  apply sub_ne_zero.mpr
  intro he
  have hn := (mem_slitPlane_iff_arg.mp h).2
  simp [exp_neg,he] at hn

theorem safe.deriv (hz : safe z) : HasDerivAt K ((exp z-1)⁻¹) z := by
  have he := ((hasDerivAt_id' z).neg.cexp.const_sub (1:ℂ)).clog hz
  unfold K
  convert! he using 1
  simp only [Pi.neg_apply,exp_neg,mul_neg,mul_one,neg_neg]
  have hn := exp_ne_zero z
  have hn' := hz.exp_ne
  field_simp

theorem K_difference_deriv (he : |e| = 1) (hz : between e z) :
    HasDerivAt (fun w => K (-w) - K w - w) 0 z := by
  have h := (((hz.neg.safe (by rwa [abs_neg])).deriv.comp z
    (hasDerivAt_id' z).neg).sub (hz.safe he).deriv).sub (hasDerivAt_id' z)
  convert! h using 1
  simp only [exp_neg]
  have hn := exp_ne_zero z
  have hn' := (hz.safe he).exp_ne
  have hn'' := (hz.neg.safe (by rwa [abs_neg])).exp_ne
  rw [exp_neg] at hn''
  have hn₃ : 1 - exp z ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp hn').symm
  field_simp
  ring

theorem K_difference (he : |e| = 1) (hz : between e z) :
    K (-z) - K z = z - ((e*π : ℝ):ℂ)*I := by
  let S : Set ℂ := {w | between e w}
  have hc : Convex ℝ S := by
    have ha : IsLinearMap ℝ (fun w : ℂ => e*w.im) :=
      (e • imLm).isLinear
    exact (convex_halfSpace_gt ha 0).inter (convex_halfSpace_lt ha (2*π))
  let a := ((e*π : ℝ):ℂ)*I
  have ha : a ∈ S := by
    have h : e*a.im = π := by
      rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl <;> simp [a]
    change e*a.im ∈ Ioo 0 (2*π)
    rw [h]
    exact ⟨Real.pi_pos,by linarith [Real.pi_pos]⟩
  have heq : K (-a) = K a := by
    rcases (abs_eq (by norm_num : (0:ℝ) ≤ 1)).mp he with rfl|rfl <;>
      simp [K,a,exp_pi_mul_I,exp_neg_pi_mul_I]
  have hh := hc.norm_image_sub_le_of_norm_deriv_le (f := fun w => K (-w) - K w - w)
    (C := 0) (fun _ h => (K_difference_deriv he h).differentiableAt)
    (fun _ h => by rw [(K_difference_deriv he h).deriv,norm_zero]) ha hz
  rw [zero_mul] at hh
  have hh := norm_eq_zero.mp (le_antisymm hh (norm_nonneg _))
  rw [sub_eq_zero,heq] at hh
  change _ = z-a
  linear_combination hh

end TetrationEnergy.Single.Weld
