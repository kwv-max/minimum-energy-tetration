import TetrationEnergy.Single.Geometry.MapsAngle

/-!
# The exponential on the central part of the lower edge

If b = exp(−a), the loss of cosine contributes at most
1.25 ‖P‖ (1−b²) to the squared distance from 1. The result is a
convex combination of ‖P−1‖² and 1 + 1.25 ‖P‖. This bypasses the
need to subdivide the lower edge into small numerical rectangles.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Real Fixed
variable {L a C : ℝ} {z w : ℂ}

private theorem radius_loss (ha : 0 ≤ a) : 2*a*exp (-a) ≤ 1 - exp (-a)^2 := by
  have h := mul_le_mul_of_nonneg_right (self_le_sinh_iff.mpr ha) (exp_pos (-a)).le
  rw [sinh_eq, div_mul_eq_mul_div, sub_mul, ← exp_add, add_neg_cancel, exp_zero] at h
  linarith

private theorem direction_loss (hc : Certificate L) (ha : 0 ≤ a)
    (hi : |w.im| ≤ θ L + 1.25*a) :
    cos (θ L) - 1.25*a ≤ cos w.im := by
  rcases le_or_gt |w.im| (θ L) with h|h
  · have ht := cos_le_cos_of_nonneg_of_le_pi (abs_nonneg w.im) hc.root.angle.2.le h
    rw [cos_abs] at ht
    linarith
  have ht' := (neg_le_abs _).trans (abs_cos_sub_cos_le |w.im| (θ L))
  rw [cos_abs, abs_of_pos (sub_pos.mpr h)] at ht'
  linarith

private theorem norm_fixed (hc : Certificate L) : ‖P L‖ = exp (L*m L) := by
  have h := congrArg norm hc.root.fixed
  rw [Complex.norm_exp,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
    zero_mul,sub_zero] at h
  exact h.symm

private theorem cos_fixed (hc : Certificate L) : ‖P L‖ * cos (θ L) = m L := by
  have h := congrArg Complex.re hc.root.fixed
  rw [norm_fixed hc]
  simpa only [Complex.exp_re,Complex.mul_re,Complex.mul_im,Complex.ofReal_im,
    Complex.ofReal_re,zero_mul,sub_zero,add_zero,P,hc.root.theta_eq] using h

theorem sq_dist_one (z : ℂ) : ‖z-1‖^2 = ‖z‖^2 + 1 - 2*z.re := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_sub,
    map_one, map_one, mul_one]

theorem exp_dist_bound (hc : Certificate L) (ha : 0 ≤ a)
    (hr : w.re = L*m L - a) (hi : |w.im| ≤ θ L + 1.25*a) :
    ‖Complex.exp w - 1‖^2 ≤
      ‖P L - 1‖^2 * exp (-a)^2 + (1 + 1.25*‖P L‖)*(1 - exp (-a)^2) := by
  have he : exp w.re = ‖P L‖ * exp (-a) := by
    rw [hr, norm_fixed hc, ← exp_add, sub_eq_add_neg]
  have hb := (exp_pos (-a)).le
  have h₁ := mul_le_mul_of_nonneg_left (direction_loss hc ha hi)
    (mul_nonneg (norm_nonneg (P L)) hb)
  have h₂ := mul_le_mul_of_nonneg_left (radius_loss ha) (norm_nonneg (P L))
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hb (exp_le_one_iff.mpr (neg_nonpos.mpr ha))) hc.m_range.1.le
  have h₄ := congrArg (fun x : ℝ => x * exp (-a)) (cos_fixed hc)
  rw [sq_dist_one, sq_dist_one, Complex.norm_exp, Complex.exp_re, he]
  change _ ≤ (‖P L‖ ^ 2 + 1 - 2 * m L) * _ + _
  linarith only [h₁,h₂,h₃,h₄]

theorem central_step (hc : Certificate L) (hs : z.im ∈ Icc (-2.43) 0)
    (hn : 1 + Complex.exp z ≠ 0) (hp : gauge (P L) ≤ C)
    (hq : 1 + 1.25*‖P L‖ ≤ C^2) :
    gauge (Complex.exp ((L:ℂ) * J₀ L z)) ≤ C := by
  let w := (L:ℂ) * J₀ L z
  let a := L*m L - w.re
  have ha : 0 ≤ a := (phase_bound hc hs hn).1
  have hi : |w.im| ≤ θ L + 1.25*a := (phase_bound hc hs hn).2
  have hb : exp (-a) ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr ha)
  have hr : w.re = L*m L - a := (sub_sub_cancel _ _).symm
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hp
  change max ‖Complex.exp w‖ ‖Complex.exp w - 1‖ ≤ C
  apply max_le
  · rw [Complex.norm_exp,hr,sub_eq_add_neg,exp_add, ← norm_fixed hc]
    exact (mul_le_of_le_one_right (norm_nonneg _) hb).trans h₀
  apply le_of_sq_le_sq _ ((norm_nonneg _).trans h₁)
  apply (exp_dist_bound hc ha hr hi).trans
  have hh : 0 ≤ 1 - exp (-a)^2 := sub_nonneg.mpr (pow_le_one₀ (exp_pos _).le hb)
  calc
    _ ≤ C^2 * exp (-a)^2 + C^2 * (1 - exp (-a)^2) :=
      add_le_add (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) h₁ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right hq hh)
    _ = _ := by ring

end TetrationEnergy.Single.Maps
