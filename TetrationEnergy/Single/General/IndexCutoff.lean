import TetrationEnergy.Single.General.Index
import TetrationEnergy.Single.General.Sector

/-!
# An explicit range for the Fourier estimate

The trial angle 2.21974 gives a logarithmic base above 15 and an index
above 7/3. To enclose its sine and cosine we double a certified angle and
add a small rational increment. All decimal endpoints are rational.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set

private theorem cutoff_increment :
    Box (sin 0.046817688) 0.0468005 0.0468006 ∧
    Box (cos 0.046817688) 0.998903 0.998905 := by
  have ht : |(0.046817688:ℝ)| ≤ 1 := by norm_num
  have hs := abs_sub_le_iff.mp (Real.sin_bound ht)
  have hc := abs_sub_le_iff.mp (Real.cos_bound ht)
  rw [abs_of_pos (by norm_num : (0:ℝ) < 0.046817688)] at hs hc
  refine ⟨⟨by norm_num,?_,?_⟩,⟨by norm_num,?_,?_⟩⟩ <;>
    linarith only [hs.1,hs.2,hc.1,hc.2]

private theorem cutoff_trig :
    Box (sin 2.21974) 0.79672 0.79673 ∧ Box (-cos 2.21974) 0.60434 0.60435 := by
  have hs : Box (sin (2*1.086461156)) 0.824133 0.824134 := by
    rw [sin_two_mul]
    apply ((Box.two.mul two_left.sine).mul two_left.cosine).enclose <;> norm_num
  have hc : Box (-cos (2*1.086461156)) 0.566395 0.566396 := by
    rw [cos_two_mul,neg_sub]
    apply (Box.one.sub (Box.two.mul two_left.cosine.sq) (by norm_num)).enclose <;> norm_num
  have hh := (hs.mul cutoff_increment.2).sub (hc.mul cutoff_increment.1) (by norm_num)
  rw [neg_mul,sub_neg_eq_add] at hh
  have hk := (hc.mul cutoff_increment.2).add (hs.mul cutoff_increment.1)
  rw [show (2.21974:ℝ) = 2*1.086461156 + 0.046817688 by norm_num,sin_add,cos_add,
    neg_sub,sub_eq_add_neg,add_comm (sin _ * sin _),← neg_mul]
  exact ⟨hh.enclose (by norm_num) (by norm_num) (by norm_num),
    hk.enclose (by norm_num) (by norm_num) (by norm_num)⟩

private theorem cutoff_log :
    Box (log (2.21974 / sin 2.21974)) 1.0246 1.0247 := by
  have hr := (Box.point (by norm_num : (0:ℝ) < 2.21974)).div cutoff_trig.1
  have hk : Box (log (2.21974 / sin 2.21974 / 2)) 0.33146 0.33152 := by
    apply (hr.div Box.two).logBound <;> norm_num [ePoly]
  have he := hk.add Box.logTwo
  rw [log_div hr.positive.ne' two_ne_zero,sub_add_cancel] at he
  apply he.enclose <;> norm_num

private theorem log_fifteen_lt : log 15 < 2.7082 := by
  have he : (1.71882:ℝ) ≤ exp 0.54164 := by
    apply exp_lower <;> norm_num [ePoly]
  rw [log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 15),
    show (2.7082:ℝ) = (5:ℕ)*0.54164 by norm_num,exp_nat_mul]
  exact lt_of_lt_of_le (by norm_num) (pow_le_pow_left₀ (by norm_num) he 5)

private theorem cutoff_base : 15 < exp (equation 2.21974) := by
  have hc := (((Box.point (by norm_num : (0:ℝ) < 2.21974)).mul cutoff_trig.2).div
    cutoff_trig.1).lo
  rw [mul_neg,neg_div] at hc
  rw [← log_lt_iff_lt_exp (by norm_num : (0:ℝ) < 15),equation]
  linarith only [log_fifteen_lt,cutoff_log.lo,hc]

theorem nu_fifteen_gt : 7/3 < ν 15 := by
  have ht : (2.21974:ℝ) ∈ Ioo 0 π := ⟨by norm_num,by linarith only [pi_gt_three]⟩
  have hr := root_of_equation (exp_pos (equation 2.21974)) ht (log_exp _).symm
  have hL : exp (-1) < (15:ℝ) := (exp_lt_one_iff.mpr (by norm_num)).trans (by norm_num)
  refine lt_trans ?_ (nu_strictAntiOn hL hr.supercritical cutoff_base)
  rw [nu_eq,ℓ,hr.canonical.unique hr]
  have he := ((Box.two.mul Box.pi).mul (Box.point ht.1)).div
    (cutoff_log.sq.add (Box.point ht.1).sq)
  exact lt_of_lt_of_le (by norm_num) he.lo

theorem fourier_exp_fifteen {a : ℝ} (ha : exp (1 / exp 1) < a) (hu : a ≤ exp 15) :
    FourierBound (log a) := by
  have h := root_log_supercritical ha
  have hL := (log_le_iff_le_exp ((exp_pos _).trans ha)).mpr hu
  exact fourier_of_index h (nu_fifteen_gt.le.trans
    (nu_strictAntiOn.antitoneOn h.supercritical (h.supercritical.trans_le hL) hL))

end TetrationEnergy.Single.Fixed
