import TetrationEnergy.Single.Welding.WeldMass
import TetrationEnergy.Single.Seams.SignWeldPair

/-! Bounds on the real component of the seam solution. The imaginary
part of the logarithm is estimated by integrating on a vertical line. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex Filter Topology Fixed MeasureTheory
open scoped Real ComplexConjugate

variable {L a A : ℝ} {u : Cb} {z : ℂ}

theorem Jprime_exact (h : Certificate L) : (∫ t, |Jprime L t|) = 2 * J L 0 := by
  have ht : Tendsto (J L) atTop (𝓝 0) := by
    simpa [Function.comp_def,J_even] using (decay_left h
      (tendsto_neg_atTop_atBot (G := ℝ))).1
  have hm := integral_Ioi_of_hasDerivAt_of_tendsto' (a := 0) (fun x _ => h.J_deriv x)
    h.Jprime_mass.1.integrableOn ht
  have he (t : ℝ) : |Jprime L t| = |Jprime L (|t|)| := by
    rcases le_total 0 t with hp|hp
    · rw [abs_of_nonneg hp]
    · rw [abs_of_nonpos hp,Jprime_odd,abs_neg]
  conv => lhs; arg 2; ext t; rw [he t]
  rw [integral_comp_abs (f := fun x => |Jprime L x|)]
  have hh : (∫ t in Ioi (0:ℝ), |Jprime L t|) = ∫ t in Ioi (0:ℝ), -Jprime L t := by
    exact setIntegral_congr_fun measurableSet_Ioi
      fun _ hx => abs_of_nonpos (h.Jprime_nonpos (le_of_lt hx))
  rw [hh,integral_neg,hm,zero_sub,neg_neg]

theorem K_im_bound (hz : 0 < z.re) (hm : |z.im| ≤ A*z.re) :
    |(K z).im| ≤ A := by
  have hh : (K (z.re:ℂ)).im = 0 := by
    have h0 := K_conj (z := (z.re:ℂ)) (by simpa using hz)
    rw [conj_ofReal] at h0
    have eq := congrArg Complex.im h0
    rw [conj_im] at eq
    linarith
  have hp : ‖z - (z.re:ℂ)‖ = |z.im| := by
    rw [show z - (z.re:ℂ) = (z.im:ℂ)*I by apply Complex.ext <;> simp]
    simp
  have hb := (abs_im_le_norm _).trans (K_lipschitz (z := z) (w := (z.re:ℂ)) hz le_rfl le_rfl)
  rw [sub_im,hh,sub_zero,hp,inv_mul_eq_div] at hb
  exact hb.trans ((div_le_iff₀ hz).mpr hm)

def Slant (A : ℝ) (u : Cb) := ∀ t, |(exp (u t)).im| ≤ A*(exp (u t)).re

def Steep (a : ℝ) (u : Cb) := ∀ t, a ≤ (exp (u t)).re

theorem integr_re (u : Cb) {x t : ℝ} (h : x ≤ t) :
    (path u t - path u x).re = ∫ r in Icc x t, (exp (u r)).re := by
  rw [path_sub,intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
  exact (integral_re (𝕜 := ℂ) (f := fun r => exp (u r)) (μ := volume.restrict (Icc x t))
    u.continuous.cexp.integrableOn_Icc).symm

theorem Steep.inc (ha : Steep a u) {x t : ℝ} (h : x ≤ t) :
    a * (t-x) ≤ (path u t-path u x).re := by
  rw [integr_re u h]
  have hi : IntegrableOn (fun r => (exp (u r)).re) (Icc x t) :=
    (continuous_re.comp u.continuous.cexp).integrableOn_Icc
  have hh := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne)
    hi measurableSet_Icc (fun r _ => ha r)
  simpa [Real.volume_real_Icc_of_le h,mul_comm] using hh

theorem Steep.floor (ha : Steep a u) (x y r : ℝ) : a*|r| ≤ (jump u x y r).re := by
  unfold jump flip
  split
  next hr =>
    simpa [abs_of_nonneg hr] using ha.inc (show x ≤ x+r by linarith)
  next hr =>
    have hh := ha.inc (show x+r ≤ x by linarith)
    simp only [sub_re] at hh
    simp [abs_of_neg (lt_of_not_ge hr)]
    linarith

theorem Slant.inc (ha : Slant A u) {x t : ℝ} (h : x ≤ t) :
    |(path u t-path u x).im| ≤ A * (path u t-path u x).re := by
  rw [integr_re u h,path_sub,intervalIntegral.integral_of_le h,← integral_Icc_eq_integral_Ioc]
  have hi : IntegrableOn (fun r => exp (u r)) (Icc x t) := u.continuous.cexp.integrableOn_Icc
  have hh : (∫ r in Icc x t, (exp (u r)).im) =
      (∫ r in Icc x t, exp (u r)).im := integral_im hi
  rw [← hh,← Real.norm_eq_abs,← integral_const_mul]
  exact norm_integral_le_of_norm_le (hi.re.const_mul A) (ae_of_all _ fun r => by
    rw [Real.norm_eq_abs]
    exact ha r)

theorem Slant.jump_le (ha : Slant A u) (x r : ℝ) :
    |(jump u x 0 r).im| ≤ A*(jump u x 0 r).re := by
  unfold jump flip
  split
  next hr => simpa using ha.inc (show x ≤ x+r by linarith)
  next hr =>
    simp only [ofReal_zero,zero_mul,add_zero,neg_sub]
    exact ha.inc (show x+r ≤ x by linarith)

theorem logPart_im (h : Certificate L) (hu : mapsBox outer u)
    (ha : Slant A u) (x : ℝ) : |(logPart L u x 0).im| ≤ 2*J L 0 * A := by
  have hi : (∫ r, (logTerm L u x 0 r).im) = (logPart L u x 0).im :=
    integral_im (log_int h hu x 0)
  rw [← hi,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le ((h.Jprime_mass.1.abs.comp_add_left x).mul_const A) ?_).trans ?_
  · filter_upwards [ae_diff 0] with r hr
    rw [logTerm,mul_im,ofReal_re,ofReal_im,zero_mul,add_zero,Real.norm_eq_abs,abs_mul]
    have hh := (mul_pos outer.pos (abs_pos.mpr hr)).trans_le (jump_re hu x 0 r)
    exact mul_le_mul_of_nonneg_left (K_im_bound hh (ha.jump_le _ _)) (abs_nonneg _)
  · rw [integral_mul_const,integral_add_left_eq_self (fun t => |Jprime L t|),Jprime_exact h]

theorem lin_im_refined (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (ha : Slant A u) (x : ℝ) : |(lin L u x).im| ≤ A * (4*π*(β L).arg) := by
  have hi : (∫ r, (linearTerm L u x r).im) = (lin L u x).im := integral_im (linear_int h hu.1 x)
  rw [← hi,← Real.norm_eq_abs,← real_mass h hu,← integral_const_mul]
  apply norm_integral_le_of_norm_le ((realWeight_int h hu.1).const_mul A)
  apply ae_of_all
  intro t
  have hh := mul_le_mul_of_nonneg_left (ha t) (h.J_pos t).le
  rw [mul_left_comm (J L t)] at hh
  unfold linearTerm flip realWeight
  split <;> simpa [Real.norm_eq_abs,abs_of_pos (h.J_pos t),abs_mul] using hh

theorem exp_im_nonneg (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    {x : ℝ} (hx : 0 ≤ x) : 0 ≤ (exp (u x)).im := by
  rw [exp_im]
  apply mul_nonneg (Real.exp_pos _).le
  apply Real.sin_nonneg_of_nonneg_of_le_pi
  · rcases hx.eq_or_lt with rfl|hh
    · have ht := congrArg Complex.im (hu.symmetric h abs_one (outer_bounds h) 0)
      rw [neg_zero,conj_im] at ht
      linarith
    · have ht := hu.H_pos h hh 0
      rw [← step,hu.2] at ht
      exact ht.le
  · have ht := (hu.1 x).2.2
    change |(u x).im| ≤ 0.132 at ht
    linarith [(abs_le.mp ht).2,Real.pi_gt_three]

theorem lin_im_nonneg (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (x : ℝ) : 0 ≤ (lin L u x).im := by
  have hi : (∫ r, (linearTerm L u x r).im) = (lin L u x).im := integral_im (linear_int h hu.1 x)
  have hm (t : ℝ) (ht : 0 ≤ t) :
      0 ≤ (linearTerm L u x t).im + (linearTerm L u x (-t)).im := by
    have hp := mul_nonneg (h.J_pos (L := L) t).le (exp_im_nonneg h hu ht)
    have hle : 0 ≤ -t-x → 0 ≤ t-x := fun hh => by linarith
    unfold linearTerm flip
    rw [J_even,hu.symmetric h abs_one (outer_bounds h),exp_conj]
    split_ifs <;> simp only [neg_im,mul_im,ofReal_im,zero_mul,add_zero,ofReal_re,conj_im,mul_neg]
      <;> linarith
  have hh : ∀ t, 0 ≤ (linearTerm L u x t).im + (linearTerm L u x (-t)).im := by
    intro t
    rcases le_total 0 t with ht|ht
    · exact hm t ht
    · simpa [add_comm] using hm (-t) (neg_nonneg.mpr ht)
  have hint : Integrable (fun t => (linearTerm L u x t).im) := (linear_int h hu.1 x).im
  have hf := integral_nonneg (μ := volume)
    (f := fun t => (linearTerm L u x t).im + (linearTerm L u x (-t)).im) hh
  rw [integral_add hint hint.comp_neg,integral_neg_eq_self (fun t => (linearTerm L u x t).im),hi] at hf
  linarith

theorem scale_re_one (z : ℂ) : (scale 1 z).re = z.im/(2*π) := by
  have hh : scale 1 z = (z*(-I)) * (((2*π)⁻¹:ℝ):ℂ) := by
    rw [scale,ofReal_inv,ofReal_mul,ofReal_ofNat,ofReal_one,one_mul,div_eq_mul_inv]
  rw [hh,mul_re,ofReal_re,ofReal_im]
  simp [div_eq_mul_inv]

theorem seam_formula (hu : Solves outer L (h₀ L) 1 u) (x : ℝ) :
    (u x).re = h₀ L - J L x / 2 +
      ((lin L u x).im/2 - (logPart L u x 0).im)/(2*π) := by
  rw [← hu.2 x,step,H,add_re,ofReal_re,scale_re_one,sub_im,Complex.div_ofNat_im,center]
  ring

theorem seam_bounds (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (ha : Slant A u) (x : ℝ) :
    h₀ L - J L x / 2 - A*J L 0/π ≤ (u x).re ∧
    (u x).re ≤ h₀ L - J L x / 2 + A * ((β L).arg + J L 0/π) := by
  have hr := abs_le.mp (logPart_im h hu.1 ha x)
  have hi := (abs_le.mp (lin_im_refined h hu ha x)).2
  rw [seam_formula hu x]
  constructor
  · rw [sub_eq_add_neg,add_le_add_iff_left]
    field_simp
    linarith only [lin_im_nonneg h hu x,hr.2]
  · rw [add_le_add_iff_left]
    field_simp
    linarith only [hi,hr.1]

end TetrationEnergy.Single.Weld
