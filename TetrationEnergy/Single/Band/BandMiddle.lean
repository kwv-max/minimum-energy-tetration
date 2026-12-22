import TetrationEnergy.Single.Band.BandExtension

/-! On the middle row the imaginary part decreases away from the axis.
The horizontal change of the real part measures the steepness exactly. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Weld Warp Fixed
open scoped Real ComplexConjugate

def middle (L : ℝ) (u : Cb) (c T : ℝ) : ℝ := vertical (Φ L u c) 0 (π+T) - 2*π

namespace Data
variable {L c T A x y : ℝ} {u : Cb} (d : Data L u c T A)
include d

theorem core_mem (hx : |x| ≤ 8.5) (hy : y ∈ Icc T (T+π)) :
    point x y ∈ Warp.band (tau u c) (upper (tau u c)) := by
  rw [point_band,upper]
  constructor <;> linarith only [d.tau_core hx,hy.1,hy.2,d.tau_lower x,d.upper_height,
    Real.pi_gt_three]

theorem core_base (hx : |x| ≤ 8.5) (hy : y ∈ Icc T (T+π)) :
    point x y ∈ base u c :=
  band_subset _ _ (d.core_mem hx hy)

theorem basic_right (hx : x ∈ Icc (0:ℝ) 8.5) (hy : y ∈ Icc T (T+π)) :
    vertical (Φ L u c) 0 y - A*|(Φ L u c (point x y)).re| ≤ (Φ L u c (point x y)).im ∧
    (Φ L u c (point x y)).im ≤ vertical (Φ L u c) 0 y := by
  let f := fun t => Φ L u c (point t y)
  let a := fun t => deriv (Φ L u c) (point t y)
  let r := fun t => (f t).re
  let s := fun t => (f t).im
  have hm (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8.5) :=
    d.core_mem (show |t| ≤ 8.5 by rw [abs_of_nonneg ht.1]; exact ht.2) hy
  have hr (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8.5) : HasDerivAt r (a t).re t :=
    (horizontal_re (d.p.vert.strict_deriv (hm t ht))).hasDerivAt
  have hs (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8.5) : HasDerivAt s (a t).im t :=
    (horizontal_im (d.p.vert.strict_deriv (hm t ht))).hasDerivAt
  have hk (t : ℝ) (ht : t ∈ Icc (0:ℝ) 8.5) :
      HasDerivAt (fun b => s b + A*r b) ((a t).im + A*(a t).re) t :=
    (hs t ht).add ((hr t ht).const_mul A)
  have h₁ : MonotoneOn (fun b => s b + A*r b) (Icc (0:ℝ) 8.5) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun b => (a b).im + A*(a b).re)
      (convex_Icc _ _) (fun b hb => (hk b hb).continuousAt.continuousWithinAt)
      (fun b hb => (hk b (interior_subset hb)).hasDerivWithinAt)
    intro b hb
    exact neg_le_iff_add_nonneg.mp
      (abs_le.mp (d.basic_slope (band_subset _ _ (hm b (interior_subset hb))))).1
  have h₂ : AntitoneOn s (Icc (0:ℝ) 8.5) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f' := fun b => (a b).im)
      (convex_Icc _ _) (fun b hb => (hs b hb).continuousAt.continuousWithinAt)
      (fun b hb => (hs b (interior_subset hb)).hasDerivWithinAt)
    intro b hb
    have hb' := interior_subset hb
    rw [interior_Icc] at hb
    have hp : 0 < (point b y - (c:ℂ)*I).re := by simpa using hb.1
    change (deriv (Φ L u c) (point b y)).im ≤ 0
    rw [(base_deriv d.cert d.p (band_subset _ _ (hm b hb'))).deriv]
    exact (d.p.solved.vector_im_neg d.cert hp).le
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 8.5 := by norm_num
  have hr₀ : r 0 = 0 := by
    have he := (d.basic_re (band_subset _ _ (hm 0 h₀))).1
    rw [point_re,abs_zero] at he
    exact abs_nonpos_iff.mp (by unfold r f;linarith only [he])
  have h := h₁ h₀ hx hx.1
  change s 0 + A*r 0 ≤ s x + A*r x at h
  rw [hr₀] at h
  refine ⟨?_,h₂ h₀ hx hx.1⟩
  change s 0 - A*|r x| ≤ s x
  linarith only [h,mul_le_mul_of_nonneg_left (le_abs_self (r x)) d.A_range.1]

theorem basic_row (hx : |x| ≤ 8.5) (hy : y ∈ Icc T (T+π)) :
    vertical (Φ L u c) 0 y - A*|(Φ L u c (point x y)).re| ≤ (Φ L u c (point x y)).im ∧
    (Φ L u c (point x y)).im ≤ vertical (Φ L u c) 0 y := by
  have h := d.basic_right ⟨abs_nonneg x,hx⟩ hy
  rcases le_total 0 x with hp|hp
  · rwa [abs_of_nonneg hp] at h
  rw [abs_of_nonpos hp,show point (-x) y = -conj (point x y) by apply Complex.ext <;> simp,
    base_reflect d.cert d.p,neg_re,conj_re,abs_neg,neg_im,conj_im,neg_neg] at h
  exact h

theorem middle_row (hx : |x| ≤ 8.5) :
    middle L u c T - A*|(Φ L u c (point x (T+π))).re| ≤
      (Φ L u c (point x (T+π))).im - 2*π ∧
    (Φ L u c (point x (T+π))).im - 2*π ≤ middle L u c T := by
  have h := d.basic_row hx (right_mem_Icc.mpr (le_add_of_nonneg_right Real.pi_pos.le))
  rw [middle,add_comm π T]
  constructor <;> linarith only [h.1,h.2]

end Data
end TetrationEnergy.Single.Band
