import TetrationEnergy.Single.General.Phase
import TetrationEnergy.Single.General.Trig
import TetrationEnergy.Single.General.Symbol
import TetrationEnergy.Single.General.AngleRoot

/-!
# A base-independent sufficient condition for the Fourier estimate

The radial index ν alone controls both the phase length and the gap
between cosine and the exponential. This eliminates the two numerical
windows for u and δ in the original Fourier argument.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Welding

variable {L : ℝ}

private theorem small_angle_log (h : Root L (θ L)) (ht : θ L ≤ π/2) :
    0 < ℓ L ∧ ℓ L ≤ θ L ^ 2 / 4 ∧ 4 * ℓ L ^ 2 ≤ θ L ^ 2 := by
  obtain ⟨ha,hb⟩ := ell_quadratic h.angle.1 ht
  refine ⟨ha,hb,?_⟩
  have hh : 2 * ℓ L ≤ θ L := by
    change ℓ L ≤ θ L ^ 2 / 4 at hb
    nlinarith only [hb, mul_le_mul_of_nonneg_left
      (show θ L ≤ 2 by linarith [pi_lt_d2]) h.angle.1.le]
  change 0 < ℓ L at ha
  nlinarith only [pow_le_pow_left₀ (show 0 ≤ 2 * ℓ L by linarith) hh 2]

theorem nu_gt_three (h : Root L (θ L)) (ht : θ L ≤ π/2) : 3 < ν L := by
  have hp := sq_pos_of_pos h.angle.1
  rw [nu_eq,lt_div_iff₀ (by positivity)]
  nlinarith only [hp, (small_angle_log h ht).2.2,
    mul_le_mul_of_nonneg_left ht h.angle.1.le]

private theorem delta_small (h : Root L (θ L)) (ht : θ L ≤ π/2) :
    θ L ≤ δ L := by
  have hm := (small_angle_log h ht).2.2
  have hn : (2*π + θ L)*ℓ L^2 ≤ (2*π - θ L)*θ L^2 := by
    linarith only [mul_le_mul_of_nonneg_left hm
        (show 0 ≤ 2*π + θ L by linarith [pi_pos,h.angle.1]),
      mul_le_mul_of_nonneg_right (show 2*π+θ L ≤ 4*(2*π-θ L) by linarith [pi_pos])
        (sq_nonneg (θ L))]
  rw [phase_vertical h,le_div_iff₀ (phase_norm_pos h),
    Complex.normSq_apply,beta_re,beta_im]
  field_simp
  linarith only [hn]

private theorem small_angle_cos (h : Root L (θ L)) (ht : θ L ≤ π/2) :
    cos (δ L) < exp (-u L) := by
  have hd := delta_small h ht
  have hdp := h.angle.1.trans_le hd
  have hlt : δ L ≤ π := by
    by_contra! hbad
    nlinarith only [phase_resonance h, sq_nonneg (u L),
      mul_lt_mul_of_pos_right (nu_gt_three h ht) (phase_length_pos h),
      mul_lt_mul_of_pos_right hbad hdp]
  apply cos_lt_exp_of_sq hdp hlt
  have hb : 1/2 < Complex.normSq (β L) := by
    have he : 3/4 ≤ (β L).re := by
      rw [beta_re,le_sub_comm,div_le_iff₀ two_pi_pos]
      linarith
    rw [Complex.normSq_apply]
    nlinarith only [pow_le_pow_left₀ (by norm_num) he 2, sq_nonneg (β L).im]
  rw [phase_horizontal h,div_lt_iff₀ (phase_norm_pos h)]
  linarith only [(small_angle_log h ht).2.1, pow_le_pow_left₀ h.angle.1.le hd 2,
    mul_lt_mul_of_pos_left hb (sq_pos_of_pos hdp)]

theorem phase_width (h : Root L (θ L)) (hn : 7/3 ≤ ν L) :
    δ L ^ 2 + u L ^ 2 ≤ 3*π/2*δ L := by
  linarith only [phase_resonance h,mul_le_mul_of_nonneg_right hn (phase_length_pos h).le]

/-- If θ ≥ π/2, the index forces δ to stay above 8π/17. -/
theorem delta_floor (h : Root L (θ L)) (hn : 7/3 ≤ ν L) (ht : π/2 ≤ θ L) :
    8*π/17 ≤ δ L := by
  have hp := h.angle.1
  rw [nu_eq,le_div_iff₀ (by positivity)] at hn
  rw [phase_vertical h,le_div_iff₀ (phase_norm_pos h),
    Complex.normSq_apply,beta_re,beta_im]
  field_simp
  linarith only [hn,mul_le_mul_of_nonneg_left ht pi_pos.le]

private theorem exp_mild {u : ℝ} (hu : u ≤ 9/4) : 1/10 < exp (-u) := by
  calc
    (1/10:ℝ) < (-9/256+1 : ℝ)^64 := by norm_num
    _ ≤ exp (-9/256)^64 := pow_le_pow_left₀ (by norm_num) (add_one_le_exp _) _
    _ = exp (-9/4) := by rw [← Real.exp_nat_mul]; norm_num
    _ ≤ _ := Real.exp_le_exp.mpr (by linarith)

theorem phase_cos_gap (h : Root L (θ L)) (hn : 7/3 ≤ ν L) :
    cos (δ L) < exp (-u L) := by
  have hw := phase_width h hn
  rcases le_total (θ L) (π/2) with ht|ht
  · exact small_angle_cos h ht
  have hf := delta_floor h hn ht
  rcases le_total (δ L) (π/2) with hd|hd
  · have hs : u L^2 ≤ π^2/2 := by
      nlinarith only [hw, mul_nonneg (sub_nonneg.mpr hd)
        (show 0 ≤ π-δ L by linarith [pi_pos])]
    have hu : u L ≤ 9/4 := by
      nlinarith only [hs,pow_le_pow_left₀ pi_pos.le pi_lt_d2.le 2]
    rw [← sin_pi_div_two_sub]
    exact (sin_le (sub_nonneg.mpr hd)).trans_lt
      (lt_trans (by linarith [pi_lt_d2] : π/2 - δ L < 1/10) (exp_mild hu))
  apply lt_of_le_of_lt (cos_nonpos_of_pi_div_two_le_of_le hd _) (exp_pos _)
  by_contra! he
  nlinarith only [hw,sq_nonneg (u L),mul_lt_mul_of_pos_right he (pi_div_two_pos.trans_le hd)]

def FourierBound (L : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, mass (exp (-2*π*s)) (exp (-u L-δ L*s)) ≤
    C * energy (exp (-2*π*s)) (exp (-u L-δ L*s)) (cos (u L*s-δ L))

theorem fourier_of_index (h : Root L (θ L)) (hn : 7/3 ≤ ν L) : FourierBound L :=
  continuous_fourier_lower_extended (phase_horizontal_pos h)
    ((phase_vertical_pos_iff h).mpr (by linarith)) (phase_width h hn) (phase_cos_gap h hn)

theorem fourier_of_base {a : ℝ} (ha : exp (1 / exp 1) < a) (hu : a ≤ exp (π/2)) :
    FourierBound (log a) := by
  obtain ⟨h, ht⟩ := (root_angle_log_iff ((exp_pos _).trans ha)).mpr ⟨ha,hu⟩
  exact fourier_of_index h (by linarith [nu_gt_three h ht])

end TetrationEnergy.Single.Fixed
