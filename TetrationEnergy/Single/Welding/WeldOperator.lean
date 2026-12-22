import TetrationEnergy.Single.Welding.WeldIntegrals
import Mathlib.Topology.MetricSpace.Contracting

/-! The same integral operator, with the opposite orientation, is used
on the complementary component of the seam. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology Fixed
open scoped Real

def Box.imagErr (b : Box) := (0.76*b.M/2 + 0.091*(π^2/(3*b.a)))/(2*π)
def Box.realErr (b : Box) := (0.76*(b.M*b.width)/2 + 0.091*(π^2/(3*b.a)))/(2*π)
def Box.ratio (b : Box) := (0.76*b.M/2 + 0.34*(b.M/b.a))/(2*π)

structure Bounds (b : Box) (h₀ : ℝ) : Prop where
  lower : b.lo ≤ h₀ - 0.17/2 - b.realErr
  upper : h₀ + b.realErr ≤ b.hi
  sides : b.imagErr ≤ b.width
  strict : b.ratio < 1

variable {b : Box} {L e h0 : ℝ} {u v : Cb}

theorem Box.ratio_pos (b : Box) : 0 < b.ratio := by
  have := b.max_pos
  have := b.pos
  unfold ratio
  positivity

def scale (e : ℝ) (z : ℂ) := (e:ℂ) * (z * (-I)) / (2 * π)

def center (L h0 e x y : ℝ) : ℝ := h0 + (e*y/(2*π) - 1/2)*J L x

def H (L h0 e : ℝ) (u : ℝ → ℂ) (x y : ℝ) : ℂ :=
  (center L h0 e x y : ℂ) + scale e (lin L u x / 2 - logPart L u x y)

def step (L h0 e : ℝ) (u : ℝ → ℂ) (x : ℝ) : ℂ := H L h0 e u x 0

theorem scale_norm (he : |e| = 1) (z : ℂ) : ‖scale e z‖ = ‖z‖/(2*π) := by
  simp [scale,he,abs_of_pos Real.pi_pos]

theorem scale_re (he : |e| = 1) (z : ℂ) : |(scale e z).re| = |z.im|/(2*π) := by
  have hh : scale e z = (((e / (2*π) : ℝ) : ℂ) * (z * -I)) := by
    simp only [scale,ofReal_div,ofReal_mul,ofReal_ofNat]
    ring
  rw [hh,mul_re,ofReal_re,ofReal_im]
  simp [abs_mul,abs_div,he,abs_of_pos Real.pi_pos,div_mul_eq_mul_div]

theorem scale_sub (e : ℝ) (z w : ℂ) : scale e z - scale e w = scale e (z-w) := by
  unfold scale; ring

theorem H_cont (h : Certificate L) (hu : mapsBox b u) (h0 e : ℝ) :
    Continuous (fun p : ℝ × ℝ => H L h0 e u p.1 p.2) := by
  unfold H scale center
  have hc := h.J_continuous
  have hi := lin_continuous h hu
  have hl := log_continuous h hu
  fun_prop

theorem H_im (h : Certificate L) (hu : mapsBox b u) (he : |e| = 1) (x y : ℝ) :
    |(H L h0 e u x y).im| ≤ b.imagErr := by
  rw [H,add_im,ofReal_im,zero_add]
  refine (abs_im_le_norm _).trans ?_
  rw [scale_norm he,Box.imagErr]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sub_le _ _).trans
  rw [norm_div,Complex.norm_ofNat]
  exact add_le_add (div_le_div_of_nonneg_right (lin_bound h hu _) (by norm_num))
    (log_bound h hu _ _)

theorem H_re (h : Certificate L) (hu : mapsBox b u) (he : |e| = 1) (x y : ℝ) :
    |(H L h0 e u x y).re - center L h0 e x y| ≤ b.realErr := by
  rw [H,add_re,ofReal_re,add_sub_cancel_left,scale_re he,Box.realErr]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [sub_im]
  apply (abs_sub _ _).trans
  apply add_le_add _ ((abs_im_le_norm _).trans (log_bound h hu _ _))
  rw [Complex.div_ofNat_im,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
  exact div_le_div_of_nonneg_right (lin_im_bound h hu _) (by norm_num)

theorem step_maps (h : Certificate L) (hu : mapsBox b u) (he : |e| = 1) (hb : Bounds b h0) :
    mapsBox b (step L h0 e u) := by
  intro x
  obtain ⟨hj,hx,hr⟩ := h.J_bounds x
  obtain ⟨hl,hr'⟩ := abs_le.mp (H_re (h0 := h0) h hu he x 0)
  simp only [center,mul_zero,zero_div,zero_sub] at hl hr'
  unfold step
  exact ⟨by linarith [hb.lower],by linarith [hb.upper],(H_im h hu he _ _).trans hb.sides⟩

theorem H_pair (h : Certificate L) (hu : mapsBox b u) (hv : mapsBox b v) (he : |e| = 1)
    (x y : ℝ) : ‖H L h0 e u x y - H L h0 e v x y‖ ≤ b.ratio * ‖u-v‖ := by
  rw [H,H,add_sub_add_left_eq_sub,scale_sub,scale_norm he,
    sub_sub_sub_comm,← sub_div,Box.ratio,div_mul_eq_mul_div,add_mul,div_mul_eq_mul_div,mul_assoc,
    mul_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply (norm_sub_le _ _).trans
  rw [norm_div,Complex.norm_ofNat]
  exact add_le_add (div_le_div_of_nonneg_right (lin_pair h hu hv _) (by norm_num))
    (log_pair h hu hv _ _)

end TetrationEnergy.Single.Weld
