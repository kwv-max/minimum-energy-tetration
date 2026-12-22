import TetrationEnergy.Single.Seams.SignWeldBounds

/-!
# Propagation of the seam estimates

The real part of the logarithm on each edge lies between the two
extreme corrected seam values. The imaginary part is controlled
pointwise directly by the integral equation in the plane. The estimates
for exp(stripH) hold up to the closed edges.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Real Fixed Contour Warp
variable {L c A B C a b K M M₂ M₃ : ℝ} {u : Cb} {z : ℂ}

namespace Outside
variable (p : Outside L u c)
include p

theorem stripH_range (h : Certificate L)
    (ha : ∀ x, A ≤ (u x).re) (hb : ∀ x, (u x).re+J L x ≤ B)
    (hz : z ∈ closedFlat (θ L) (2*π)) :
    (stripH L u c z).re ∈ Icc A B := by
  have ht : θ L < 2*π := by linarith only [h.theta.2,pi_gt_three]
  have h₁ (w : ℂ) (hw : w.im = θ L) : (stripH L u c w).re ∈ Icc A B := by
    obtain ⟨t,he⟩ := h.g_bijective.2 w.re
    have hh := p.stripH_bottom t
    rw [he,← hw,point_parts] at hh
    rw [hh,Complex.add_re,Complex.ofReal_re]
    exact ⟨(ha t).trans (le_add_of_nonneg_right (h.J_pos t).le),hb t⟩
  have h₂ (w : ℂ) (hw : w.im = 2*π) : (stripH L u c w).re ∈ Icc A B := by
    have hh := p.stripH_top w.re
    rw [← hw,point_parts] at hh
    rw [hh]
    exact ⟨ha _,(le_add_of_nonneg_right (h.J_pos _).le).trans (hb _)⟩
  constructor
  · have hr : (-stripH L u c z).re ≤ -A + 0*(2*π-z.im) := by
      apply strip_interpolate (F := fun w => -stripH L u c w) ht le_rfl
        (p.stripH_analytic h).differentiableOn.neg (p.stripH_cont h).neg
        (M := 0) _ _ _ hz
      · intro w hw
        rw [Complex.neg_re]
        exact neg_nonpos.mpr (p.stripH_rough h hw).1
      · intro w hw
        simpa using neg_le_neg (h₁ w hw).1
      · intro w hw
        rw [Complex.neg_re]
        exact neg_le_neg (h₂ w hw).1
    simpa using hr
  · have hr := strip_interpolate ht (B := 0) (A := B) le_rfl
      (p.stripH_analytic h).differentiableOn (p.stripH_cont h)
      (fun _ hw => (p.stripH_rough h hw).2)
      (fun w hw => by simpa using (h₁ w hw).2) (fun w hw => (h₂ w hw).2) hz
    simpa using hr

theorem strip_deriv_range (h : Certificate L)
    (ha : ∀ x, A ≤ (u x).re) (hb : ∀ x, (u x).re+J L x ≤ B)
    (hi : ∀ x y, |(H L (h₀ L) 1 u x y).im| ≤ C)
    (hc : C ≤ 0.132) (hz : z ∈ flat (θ L) (2*π)) :
    exp A*cos C ≤ (deriv (χ L u c) z).re ∧ ‖deriv (χ L u c) z‖ ≤ exp B := by
  have hr := p.stripH_range h ha hb (flat_subset _ _ hz)
  have he : |(stripH L u c z).im| ≤ C := hi _ _
  have hc' : cos C ≤ cos (stripH L u c z).im := by
    simpa using cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith only [hc,pi_gt_three]) he
  have hp : 0 ≤ cos C := cos_nonneg_of_mem_Icc
    ⟨by linarith only [(abs_nonneg _).trans he,pi_pos], by linarith only [hc,pi_gt_three]⟩
  rw [p.inverse_deriv _ hz,Complex.exp_re,Complex.norm_exp]
  exact ⟨mul_le_mul (exp_le_exp.mpr hr.1) hc' hp (exp_pos _).le,exp_le_exp.mpr hr.2⟩

end Outside

/-- The exact bounds supplied to the two applications, on the full
strip and along the line through the pole. -/
structure StripBounds (L : ℝ) (u : Cb) (c A B C K a b M M₂ M₃ : ℝ) : Prop where
  real : ∀ z ∈ closedFlat (θ L) (2*π), (stripH L u c z).re ∈ Icc A B
  angle : ∀ z, |(stripH L u c z).im| ≤ C
  deriv_range : ∀ z ∈ flat (θ L) (2*π), a ≤ (deriv (χ L u c) z).re ∧ ‖deriv (χ L u c) z‖ ≤ b
  slant : ∀ z ∈ flat (θ L) (2*π), |(deriv (χ L u c) z).im| ≤ K*(deriv (χ L u c) z).re
  pole : PoleDerivs L u c M M₂ M₃

theorem Outside.strip_bounds (p : Outside L u c) (h : Certificate L)
    (ha : ∀ x, A ≤ (u x).re) (hb : ∀ x, (u x).re+J L x ≤ B)
    (hi : ∀ x y, |(H L (h₀ L) 1 u x y).im| ≤ C)
    (hc : C ≤ 0.132) (hk : 0 ≤ K) (hs : C ≤ K*(1-C^2/2))
    (hl : a ≤ exp A * (1-C^2/2)) (hu : exp B ≤ b) (hd : PoleDerivs L u c M M₂ M₃) :
    StripBounds L u c A B C K a b M M₂ M₃ := by
  refine ⟨fun _ hz => p.stripH_range h ha hb hz,fun _ => hi _ _,?_,?_,hd⟩
  · intro z hz
    obtain ⟨hp,hq⟩ := p.strip_deriv_range h ha hb hi hc hz
    exact ⟨hl.trans ((mul_le_mul_of_nonneg_left one_sub_sq_div_two_le_cos
      (exp_pos _).le).trans hp),hq.trans hu⟩
  · intro z hz
    rw [p.inverse_deriv _ hz,Complex.exp_im,Complex.exp_re,abs_mul,abs_of_pos (exp_pos _),
      mul_left_comm K]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    have he : |(stripH L u c z).im| ≤ C := hi _ _
    apply (abs_sin_le_abs.trans he).trans
    refine hs.trans (mul_le_mul_of_nonneg_left ?_ hk)
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hh
    change _ ≤ cos (stripH L u c z).im
    linarith only [hh, one_sub_sq_div_two_le_cos (x := (stripH L u c z).im)]

end TetrationEnergy.Single.Weld
