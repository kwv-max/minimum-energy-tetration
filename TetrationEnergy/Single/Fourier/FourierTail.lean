import TetrationEnergy.Single.Fourier.FourierDamping

/-!
Uniform control of the right end in the physical shift errors. Only the
undamped boundary mass is used. In particular no decay constant needs
to be uniform in the order of the approximating polynomial.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Filter MeasureTheory Real Set Welding
open Complex (I normSq)

variable {F G : ℂ → ℂ} {x y u δ R : ℝ}

private def comparison (u δ : ℝ) (F G : ℂ → ℂ) (x : ℝ) :=
  normSq (trace G 0 x) + normSq (trace F δ (x + u)) +
  (normSq (trace F π x) + normSq (trace G (π - δ) (x + -u)))

private theorem comparison_integral (hF : Regular F) (hG : Regular G)
    (hd : δ ∈ Icc 0 π) (u : ℝ) :
    Integrable (comparison u δ F G) ∧
    (∫ x, comparison u δ F G x) ≤ 2 * (∫ x, physicalSize F G x) := by
  have hz := left_mem_Icc.mpr pi_pos.le
  have ht := right_mem_Icc.mpr pi_pos.le
  have hd' : π - δ ∈ Icc 0 π := ⟨sub_nonneg.mpr hd.2, sub_le_self _ hd.1⟩
  have hl := (hF.trace_inL12 hz).normSq.physical
  have hb := (hG.trace_inL12 hz).normSq.physical
  have hc := (hF.trace_inL12 ht).normSq.physical
  have hr := (hG.trace_inL12 ht).normSq.physical
  have hf := ((hF.trace_inL12 hd).normSq.physical).comp_add_right u
  have hg := ((hG.trace_inL12 hd').normSq.physical).comp_add_right (-u)
  refine ⟨(hb.fun_add hf).fun_add (hc.fun_add hg), ?_⟩
  unfold comparison physicalSize sizeAt traceMass
  rw [integral_add (hb.fun_add hf) (hc.fun_add hg), integral_add hb hf, integral_add hc hg,
    integral_add ((hl.fun_add hb).fun_add hc) hr, integral_add (hl.fun_add hb) hc, integral_add hl hb,
    integral_add_right_eq_self (fun x => normSq (trace F δ x)),
    integral_add_right_eq_self (fun x => normSq (trace G (π - δ) x))]
  have hn (H : ℂ → ℂ) (t : ℝ) : 0 ≤ ∫ x, normSq (trace H t x) :=
    integral_nonneg (fun _ => Complex.normSq_nonneg _)
  linarith only [hF.trace_normSq_le hd, hG.trace_normSq_le hd', hn F 0, hn G π]

private theorem sq_sub {a b z w : ℂ} {A : ℝ}
    (ha : ‖a‖ ≤ A * ‖z‖) (hb : ‖b‖ ≤ A * ‖w‖) :
    normSq (a - b) ≤ 2 * A^2 * (normSq z + normSq w) := by
  simp only [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (A * ‖z‖ + A * ‖w‖)^2 := by
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans (add_le_add ha hb)) 2
    _ ≤ _ := by nlinarith only [sq_nonneg (A * ‖z‖ - A * ‖w‖)]

private theorem damp_bound (F : ℂ → ℂ) (hy : y ∈ Icc 0 π) (x : ℝ) :
    ‖trace (damp F) y x‖ ≤ Real.exp (-x) * ‖trace F y x‖ := by
  rw [trace, damp, norm_mul]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  simpa using norm_eta_le_exp (ofReal_add_mul_I_mem x hy)

private theorem shifted_bound (F : ℂ → ℂ) (hyδ : y + δ ∈ Icc 0 π) (u x : ℝ) :
    ‖shifted (damp F) y u δ x‖ ≤
      Real.exp (-2 * u - x) * ‖trace F (y + δ) (x + u)‖ := by
  rw [shifted_eq, norm_mul, Complex.norm_exp]
  have hr : (-delta u δ).re = -u := by simp [delta]
  rw [hr, show -2 * u - x = -u + -(x + u) by ring, Real.exp_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left (damp_bound F hyδ _) (Real.exp_pos _).le

private theorem error_right_le (F G : ℂ → ℂ) (hu : 0 ≤ u) (hd : δ ∈ Icc 0 π)
    (hx : R ≤ x) :
    physicalError u δ (damp F) (damp G) x ≤
      2 * Real.exp (2 * u - R)^2 * comparison u δ F G x := by
  have hz := left_mem_Icc.mpr pi_pos.le
  have ht := right_mem_Icc.mpr pi_pos.le
  have hd' : π + -δ ∈ Icc 0 π := ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hb := shifted_bound F (y := 0) (δ := δ) (by simpa using hd) u x
  have hc := shifted_bound G hd' (-u) x
  rw [zero_add] at hb
  rw [← sub_eq_add_neg π δ] at hc
  unfold physicalError comparison
  rw [leftError_eq, rightError_eq, mul_add]
  apply add_le_add
  · exact sq_sub ((damp_bound G hz x).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)))
      (hb.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)))
  · exact sq_sub ((damp_bound F ht x).trans (mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)))
      (hc.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) (norm_nonneg _)))

/-- The right-end estimate is uniform for families with bounded undamped mass. -/
theorem right_tail (hF : Regular F) (hG : Regular G) (hu : 0 ≤ u) (hd : δ ∈ Icc 0 π)
    (R : ℝ) :
    (∫ x in Ioi R, physicalError u δ (damp F) (damp G) x) ≤
      4 * Real.exp (2 * u - R)^2 * (∫ x, physicalSize F G x) := by
  obtain ⟨hi, hb⟩ := comparison_integral hF hG hd u
  have he := (parseval_error hF.damp hG.damp hd u).physical
  have hg := hi.const_mul (2 * Real.exp (2 * u - R)^2)
  refine (setIntegral_mono_on he.integrableOn hg.integrableOn measurableSet_Ioi
    (fun x hx => error_right_le F G hu hd hx.le)).trans ?_
  have hn : ∀ᵐ x : ℝ, 0 ≤ 2 * Real.exp (2 * u - R)^2 * comparison u δ F G x := by
    filter_upwards with x
    apply mul_nonneg (by positivity)
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
  refine (setIntegral_le_integral hg hn).trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * Real.exp (2*u-R)^2 by positivity)).trans_eq
    (by ring)

private theorem cutoff_bound (hU : u ≤ 0.52) :
    8 * Real.exp (2 * u - 14)^2 ≤ 1 / 288016 := by
  have h1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have h2 : (2:ℝ)^12 ≤ Real.exp 12 := by
    convert! pow_le_pow_left₀ (by norm_num) h1 12 using 1
    rw [← Real.exp_nat_mul]
    norm_num
  have h3 : Real.exp (2*u - 14) ≤ ((2:ℝ)^12)⁻¹ := by
    exact (Real.exp_le_exp.mpr (show 2*u - 14 ≤ -(12:ℝ) by linarith)).trans
      (by rw [Real.exp_neg]; exact inv_anti₀ (by norm_num) h2)
  exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le h3 2)
    (show 0 ≤ (8:ℝ) by norm_num)).trans (by norm_num)

/-- With boundary mass normalized to 2mN², the error estimate need only
be supplied on x ≤ 14. The same cutoff works for every admissible shift. -/
theorem modeBounds_of_cutoff {m C N S M : ℝ}
    (hF : Regular F) (hG : Regular G) (rF : Reflects F) (rG : Reflects G)
    (hu : 0 ≤ u) (hU : u ≤ 0.52) (hd : δ ∈ Icc 0 π)
    (hm : (∫ x, physicalSize F G x) = 2 * m * N^2)
    (he : (∫ x, physicalForm F G x) ≤ 2 * C * N * S)
    (hε : (∫ x in Iic 14, physicalError u δ (damp F) (damp G) x) ≤
      m / 288016 * N^2 + C * (S + M)^2) : ModeBounds u δ m C N S M := by
  refine modeBounds_damped hF hG rF rG hd hm.ge he ?_
  have hi := (parseval_error hF.damp hG.damp hd u).physical
  rw [← integral_add_compl (s := Iic (14:ℝ)) measurableSet_Iic hi, compl_Iic]
  have hn : 0 ≤ m * N^2 := by
    have hmass : 0 ≤ ∫ x, physicalSize F G x := integral_nonneg (fun _ =>
      add_nonneg (add_nonneg (add_nonneg (Complex.normSq_nonneg _)
        (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _)) (Complex.normSq_nonneg _))
    linarith
  have hr := right_tail hF hG hu hd 14
  rw [hm] at hr
  linarith only [hr, hε, mul_le_mul_of_nonneg_right (cutoff_bound hU) hn]

end TetrationEnergy.Single.Strip
