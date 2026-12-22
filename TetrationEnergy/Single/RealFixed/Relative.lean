import TetrationEnergy.Single.Height.Heights
import TetrationEnergy.Single.Height.RecoverUniform

/-! Relative error of the inverse all the way to the zero at height -1. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real

open Set Welding Recover
variable {a b h x ε : ℝ} {v w : ℝ → ℝ}

theorem elapsed_le (hw : Speed a b w) (hx : x ∈ Icc (0:ℝ) 1) :
    time w x ≤ x/a := by
  have h₀ := (left_mem_Icc.mpr zero_le_one : (0:ℝ) ∈ Icc 0 1)
  have he : (∫ t in (0:ℝ)..x, (w t)⁻¹) ≤ ∫ _ in (0:ℝ)..x, a⁻¹ := by
    apply intervalIntegral.integral_mono_on hx.1 (integrable hw h₀ hx hx.1)
      intervalIntegrable_const
    intro t ht
    simpa only [one_div] using one_div_le_one_div_of_le hw.pos
      (hw.lower t (Icc_subset_Icc_right hx.2 ht))
  rwa [intervalIntegral.integral_const,smul_eq_mul,sub_zero,← div_eq_mul_inv] at he

theorem time_error (hv : Speed a b v) (hw : Speed a b w)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |v t - w t| ≤ ε) (hx : x ∈ Icc (0:ℝ) 1) :
    |time v x - time w x| ≤ ε/a^2 * x := by
  have h := time_sub_error hv hw hd (left_mem_Icc.mpr zero_le_one) hx hx.1
  rwa [show time v 0 = 0 by simp [time],show time w 0 = 0 by simp [time],
    sub_zero,sub_zero,sub_zero] at h

def sensitivity (a b : ℝ) := b * (1+b/a) / a^2

theorem relative_inverse (hv : Speed a b v) (hw : Speed a b w)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |v t - w t| ≤ ε) (hh : h ∈ Icc (-1:ℝ) 0) :
    |recoveredInverse v h - recoveredInverse w h| ≤
      sensitivity a b * ε * recoveredInverse w h := by
  let x := recoveredInverse v h
  let y := recoveredInverse w h
  have hx := (inverse_bijective hv).mapsTo hh
  have hy := (inverse_bijective hw).mapsTo hh
  have hb := top_pos hv
  have ha := hv.pos
  have hs : 0 ≤ h+1 := by linarith [hh.1]
  have heps : 0 ≤ ε := (abs_nonneg _).trans (hd 1 (right_mem_Icc.mpr zero_le_one))
  have hrel : h+1 ≤ b/a*y := by
    calc
      _ ≤ (h+1) * (b * time w 1) := le_mul_of_one_le_right hs (time_bound hw)
      _ = b * time w y := by rw [mul_left_comm,← inverse_time hw hh]
      _ ≤ b * (y / a) := mul_le_mul_of_nonneg_left (elapsed_le hw hy) hb.le
      _ = _ := by ring
  have h₁ := time_error hv hw hd (right_mem_Icc.mpr zero_le_one)
  rw [mul_one] at h₁
  have eq : time v x - time v y =
      (h+1)*(time v 1 - time w 1) - (time v y - time w y) := by
    unfold x y
    rw [inverse_time hv hh,inverse_time hw hh]
    ring
  refine (hv.inverse_dist hx hy).trans ?_
  change b * |time v x - time v y| ≤ _
  rw [eq]
  have hu := abs_sub ((h+1)*(time v 1 - time w 1)) (time v y - time w y)
  rw [abs_mul,abs_of_nonneg hs] at hu
  have h₂ := hu.trans (add_le_add
    (mul_le_mul hrel h₁ (abs_nonneg _) (hs.trans hrel)) (time_error hv hw hd hy))
  refine (mul_le_mul_of_nonneg_left h₂ hb.le).trans_eq ?_
  unfold sensitivity y
  ring

private theorem log_upper (hv : Speed a b v) (hw : Speed a b w)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |v t - w t| ≤ ε) (hh : h ∈ Ioc (-1:ℝ) 0) :
    log (recoveredInverse v h) - log (recoveredInverse w h) ≤ sensitivity a b * ε := by
  have hp := (HeightSeed.of_speed hv).pos _ hh
  have hq := (HeightSeed.of_speed hw).pos _ hh
  rw [← Real.log_div hp.ne' hq.ne']
  refine (Real.log_le_sub_one_of_pos (div_pos hp hq)).trans ?_
  rw [sub_le_iff_le_add,div_le_iff₀ hq,add_mul,one_mul,← sub_le_iff_le_add]
  exact (le_abs_self _).trans (relative_inverse hv hw hd (Ioc_subset_Icc_self hh))

theorem log_inverse (hv : Speed a b v) (hw : Speed a b w)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |v t - w t| ≤ ε) (hh : h ∈ Ioc (-1:ℝ) 0) :
    |log (recoveredInverse v h) - log (recoveredInverse w h)| ≤ sensitivity a b * ε := by
  have he : ∀ t ∈ Icc (0:ℝ) 1, |w t - v t| ≤ ε := fun t ht =>
    (abs_sub_comm _ _).trans_le (hd t ht)
  exact abs_sub_le_iff.mpr ⟨log_upper hv hw hd hh, log_upper hw hv he hh⟩

end TetrationEnergy.Single.RealFixed
