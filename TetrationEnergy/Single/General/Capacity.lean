import TetrationEnergy.Single.General.Monotone
import TetrationEnergy.Single.General.Phase
import TetrationEnergy.Single.General.Trig

/-!
# Capacity on the principal branch

The strip enters only through its height `T` and axial derivative `d₀`.
The sinc comparison is valid up to π, even when the strip crosses π/2.
The quadratic gap for every real centre in [0,1] is proved up to θ = 7/5.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set

variable {L T d₀ κ p : ℝ}

/-- Leading coefficient of the exterior map, in terms of the strip data. -/
def axisCapacity (L T d₀ : ℝ) : ℝ := Y L * d₀ / sin T

/-- The coefficient cₚ in the single-arc criterion. -/
def capacityGap (L κ p : ℝ) : ℝ :=
  (κ ^ 2 - ‖P L - (p : ℂ)‖ ^ 2) / (2 * Y L * ‖P L - (p : ℂ)‖)

/-- The largest distance from the fixed point to the unit interval. -/
def endpointRadius (L : ℝ) : ℝ := max ‖P L‖ ‖P L - 1‖

private theorem sinc_gap_nonneg {x : ℝ} (hx : x ∈ Icc 0 π) :
    0 ≤ sin x - x * cos x - x ^ 2 / 3 * sin x := by
  let g (t : ℝ) := sin t - t * cos t
  have hg (t : ℝ) : HasDerivAt g (t * sin t) t :=
    ((hasDerivAt_sin t).fun_sub ((hasDerivAt_id' t).fun_mul (hasDerivAt_cos t))).congr_deriv
      (by ring)
  have hm : MonotoneOn g (Icc 0 π) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hg t).continuousAt.continuousWithinAt)
      (fun t _ => (hg t).hasDerivWithinAt) (by
        intro t ht
        have h := interior_subset ht
        exact mul_nonneg h.1 (sin_nonneg_of_nonneg_of_le_pi h.1 h.2))
  let f (t : ℝ) := g t - t ^ 2 / 3 * sin t
  have hf (t : ℝ) : HasDerivAt f (t / 3 * g t) t := by
    refine ((hg t).fun_sub ((((hasDerivAt_id' t).pow 2).div_const 3).fun_mul
      (hasDerivAt_sin t))).congr_deriv ?_
    simp only [g,Pi.pow_apply]
    ring
  have hn : MonotoneOn f (Icc 0 π) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun t _ => (hf t).continuousAt.continuousWithinAt)
      (fun t _ => (hf t).hasDerivWithinAt) (by
        intro t ht
        have h := interior_subset ht
        have hh : 0 ≤ g t := by simpa [g] using hm (left_mem_Icc.mpr pi_pos.le) h h.1
        exact mul_nonneg (div_nonneg h.1 (by norm_num)) hh)
  simpa [f,g] using hn (left_mem_Icc.mpr pi_pos.le) hx hx.1

/-- Integrate 1/t − cot t ≥ t/3 between two positive angles. -/
theorem log_sinc_difference {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y < π) :
    (y ^ 2 - x ^ 2) / 6 ≤ log (y / sin y) - log (x / sin x) := by
  let f (t : ℝ) := log (t / sin t) - t ^ 2 / 6
  have hd (t : ℝ) (ht : t ∈ Ioo 0 π) :
      HasDerivAt f ((sin t - t * cos t - t ^ 2 / 3 * sin t) / (t * sin t)) t := by
    have hs := sin_pos_of_mem_Ioo ht
    have hp := ht.1
    have hl := ((hasDerivAt_id' t).fun_div (hasDerivAt_sin t) hs.ne').log (div_pos hp hs).ne'
    refine (hl.fun_sub (((hasDerivAt_id' t).pow 2).div_const 6)).congr_deriv ?_
    field_simp
    ring
  have hm : MonotoneOn f (Ioo 0 π) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ioo _ _)
      (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
    intro t ht
    have h := interior_subset ht
    rw [(hd _ h).deriv]
    exact div_nonneg (sinc_gap_nonneg (Ioo_subset_Icc_self h))
      (mul_pos h.1 (sin_pos_of_mem_Ioo h)).le
  have hc := hm ⟨hx,hxy.trans_lt hy⟩ ⟨hx.trans_le hxy,hy⟩ hxy
  unfold f at hc
  linarith only [hc]

theorem Root.norm_exp (h : Root L (θ L)) :
    ‖P L‖ = exp (θ L * cos (θ L) / sin (θ L)) := by
  have he := congrArg norm h.fixed
  rw [Complex.norm_exp] at he
  simpa [P,Complex.mul_re,h.m_eq] using he.symm

theorem Root.Y_norm_sin (h : Root L (θ L)) : Y L = ‖P L‖ * sin (θ L) := by
  rw [h.norm_exp,h.Y_exp]

theorem Root.norm_pos (h : Root L (θ L)) : 0 < ‖P L‖ := by
  rw [h.norm_exp]
  exact exp_pos _

/-- The gain from the angle change and the gain from the derivative are additive. -/
theorem Root.log_capacity_span (h : Root L (θ L)) (hl : θ L ≤ T) (hu : T < π)
    (hd : T ≤ θ L * d₀) :
    log (θ L * d₀ / T) + (T ^ 2 - θ L ^ 2) / 6 ≤ log (axisCapacity L T d₀ / ‖P L‖) := by
  have hT := h.angle.1.trans_le hl
  have hsin := sin_pos_of_pos_of_lt_pi hT hu
  have h₁ := div_pos (hT.trans_le hd) hT
  have h₂ := div_pos hT hsin
  have h₃ := div_pos h.angle.1 h.sine
  have he : axisCapacity L T d₀ / ‖P L‖ = θ L * d₀ / T * ((T / sin T) / (θ L / sin (θ L))) := by
    rw [axisCapacity,h.Y_norm_sin]
    field_simp [h.norm_pos.ne',h.sine.ne',h.angle.1.ne']
  rw [he,log_mul h₁.ne' (div_pos h₂ h₃).ne',log_div h₂.ne' h₃.ne']
  exact add_le_add le_rfl (log_sinc_difference h.angle.1 hl hu)

/-- Strict expansion already follows from θ < T, without a bound on β. -/
theorem Root.capacity_gt_norm (h : Root L (θ L)) (hl : θ L < T) (hu : T < π)
    (hd : T ≤ θ L * d₀) : ‖P L‖ < axisCapacity L T d₀ := by
  have hT := h.angle.1.trans hl
  have hp : 0 < axisCapacity L T d₀ := div_pos
    (mul_pos (div_pos h.angle.1 h.Lpos) (pos_of_mul_pos_right (hT.trans_le hd) h.angle.1.le))
    (sin_pos_of_pos_of_lt_pi hT hu)
  have ha := log_nonneg ((one_le_div hT).mpr hd)
  have hb := sub_pos.mpr (pow_lt_pow_left₀ hl h.angle.1.le (by decide : (2 : ℕ) ≠ 0))
  have hc := (add_pos_of_nonneg_of_pos ha (div_pos hb (by norm_num : (0 : ℝ) < 6))).trans_le
    (h.log_capacity_span hl.le hu hd)
  exact (one_lt_div h.norm_pos).mp ((log_pos_iff (div_pos hp h.norm_pos).le).mp hc)

/-- Only the analytic inequality ℓ ≤ θ²/4 enters the estimate of β. -/
theorem Root.beta_sq_bound (h : Root L (θ L)) (ht : θ L ≤ π/2) :
    Complex.normSq (β L) ≤ 1 - θ L / π + (1 + θ L ^ 2 / 16) * (θ L / π) ^ 2 / 4 := by
  obtain ⟨ha,hb⟩ := ell_quadratic h.angle.1 ht
  change 0 < ℓ L at ha
  change ℓ L ≤ θ L ^ 2 / 4 at hb
  rw [Complex.normSq_apply,beta_re,beta_im]
  field_simp
  linarith only [pow_le_pow_left₀ ha.le hb 2]

theorem Root.height_sq (h : Root L (θ L)) :
    exp (h₀ L) ^ 2 = 1 / Complex.normSq (β L) := by
  rw [h₀,exp_neg,exp_log (norm_pos_iff.mpr (Complex.normSq_pos.mp (phase_norm_pos h))),
    inv_pow,Complex.sq_norm,one_div]

private theorem beta_coarse (h : Root L (θ L)) (ht : θ L ≤ π/2) :
    Complex.normSq (β L) ≤ 1 - θ L / π + 5/16 * (θ L / π) ^ 2 := by
  have h₁ : θ L ^ 2 ≤ 5/2 := (pow_le_pow_left₀ h.angle.1.le
    (show θ L ≤ 3.15/2 by linarith only [ht,pi_lt_d2]) 2).trans (by norm_num)
  refine (h.beta_sq_bound ht).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₁ (sq_nonneg (θ L / π)),sq_nonneg (θ L / π)]

/-- In particular the minimum permitted axial derivative is strictly greater than one. -/
theorem Root.height_sq_lower (h : Root L (θ L)) (ht : θ L ≤ π/2) :
    1 + θ L / π ≤ exp (h₀ L) ^ 2 := by
  have ha := div_pos h.angle.1 pi_pos
  have hb : θ L / π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith)
  rw [h.height_sq,le_div_iff₀ (phase_norm_pos h)]
  linarith only [mul_le_mul_of_nonneg_left (beta_coarse h ht)
      (show 0 ≤ 1 + θ L / π by positivity),
    mul_le_mul_of_nonneg_right hb (sq_nonneg (θ L / π)),sq_nonneg (θ L / π)]

private theorem height_large (h : Root L (θ L)) (ht : θ L ≤ π/2) (hh : 2 ≤ θ L ^ 2) :
    8/5 ≤ exp (h₀ L) ^ 2 := by
  have ha := div_pos h.angle.1 pi_pos
  have hb : θ L / π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith)
  have hc : 4/9 ≤ θ L / π := by
    rw [le_div_iff₀ pi_pos]
    have hq : 1.4 ≤ θ L := by nlinarith only [h.angle.1,hh]
    linarith only [hq,pi_lt_d2]
  rw [h.height_sq,le_div_iff₀ (phase_norm_pos h)]
  linarith only [beta_coarse h ht,hc,mul_le_mul_of_nonneg_right hb ha.le]

/- Compare log(x/T) with the missing quadratic term. The tangent point
is a when a ≤ 3 and is 3 in the second lemma. -/
private theorem span_log_small {a x : ℝ} (hp : 0 < T) (hx : T ≤ x)
    (ha : a ≤ 3) (hs : a ≤ x ^ 2) : (a - T ^ 2) / 6 ≤ log (x / T) := by
  rcases le_total a (T ^ 2) with h | h
  · exact (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) (by norm_num)).trans
      (log_nonneg ((one_le_div hp).mpr hx))
  have h₁ := (pow_pos hp 2).trans_le h
  have h₂ := one_sub_inv_le_log_of_pos (pow_pos (div_pos (hp.trans_le hx) hp) 2)
  rw [log_pow,Nat.cast_ofNat,div_pow,inv_div] at h₂
  have h₃ : T ^ 2 / x ^ 2 ≤ T ^ 2 / a := by gcongr
  have h₄ : (a - T ^ 2) / 3 ≤ (a - T ^ 2) / a :=
    div_le_div_of_nonneg_left (sub_nonneg.mpr h) h₁ ha
  rw [sub_div,sub_div,div_self h₁.ne'] at h₄
  linarith only [h₂,h₃,h₄]

private theorem span_log_large {a x : ℝ} (hp : 0 < T) (hx : 0 < x)
    (hs : 9 ≤ (6 - a) * x ^ 2) : (a - T ^ 2) / 6 ≤ log (x / T) := by
  have h₁ := one_sub_inv_le_log_of_pos (show 0 < x ^ 2 / 3 by positivity)
  have h₂ := one_sub_inv_le_log_of_pos (show 0 < 3 / T ^ 2 by positivity)
  rw [inv_div,log_div (by positivity) (by norm_num),log_pow,Nat.cast_ofNat] at h₁
  rw [inv_div,log_div (by norm_num) (by positivity),log_pow,Nat.cast_ofNat] at h₂
  have h₃ := (div_le_iff₀ (pow_pos hx 2)).mpr hs
  rw [show 9 / x ^ 2 = 3 * (3 / x ^ 2) by ring] at h₃
  rw [log_div hx.ne' hp.ne']
  linarith only [h₁,h₂,h₃]

private theorem span_margin (h : Root L (θ L)) (ht : θ L ≤ π/2)
    (hd : exp (h₀ L) ≤ d₀) (hh : 2 ≤ θ L ^ 2) :
    9 ≤ (6 - θ L ^ 2 * (1 + θ L / π)) * (θ L * d₀) ^ 2 := by
  have hm : θ L ^ 2 ≤ 5/2 := (pow_le_pow_left₀ h.angle.1.le
    (show θ L ≤ 3.15/2 by linarith only [ht,pi_lt_d2]) 2).trans (by norm_num)
  have hb : θ L / π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith)
  have hp : 0 ≤ 6 - θ L ^ 2 * (1 + θ L / π) := by
    linarith only [hm,mul_le_mul_of_nonneg_left hb (sq_nonneg (θ L))]
  have hq : 45/8 ≤ (6 - θ L ^ 2 * (1 + θ L / π)) * θ L ^ 2 := by
    linarith only [mul_le_mul_of_nonneg_left hb (sq_nonneg (θ L ^ 2)),
      mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ θ L ^ 2 - 1.5 by linarith only [hh])]
  have hr := (height_large h ht hh).trans (pow_le_pow_left₀ (exp_pos _).le hd 2)
  rw [mul_pow]
  linarith only [hq,mul_le_mul_of_nonneg_left hr (mul_nonneg hp (sq_nonneg (θ L)))]

/-- Cubic gain over the radius for the full principal sector 0 < θ ≤ π/2.
No upper bound on θ exp(h₀) is needed. -/
theorem Root.log_capacity_lower (h : Root L (θ L)) (ht : θ L ≤ π/2)
    (hd : exp (h₀ L) ≤ d₀) (hl : θ L ≤ T) (hu : T < π) (hs : T ≤ θ L * d₀) :
    θ L ^ 3 / (6 * π) ≤ log (axisCapacity L T d₀ / ‖P L‖) := by
  have hT := h.angle.1.trans_le hl
  have hm : (θ L ^ 2 * (1 + θ L / π) - T ^ 2) / 6 ≤ log (θ L * d₀ / T) := by
    rcases le_total (θ L ^ 2) 2 with hh | hh
    · apply span_log_small hT hs
      · have hb : θ L / π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith)
        linarith only [hh,mul_le_mul_of_nonneg_left hb (sq_nonneg (θ L))]
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left ((h.height_sq_lower ht).trans
        (pow_le_pow_left₀ (exp_pos _).le hd 2)) (sq_nonneg _)
    exact span_log_large hT (hT.trans_le hs) (span_margin h ht hd hh)
  refine le_trans ?_ (h.log_capacity_span hl hu hs)
  rw [show θ L ^ 3 / (6 * π) = (θ L ^ 2 * (1 + θ L / π) - T ^ 2) / 6 +
    (T ^ 2 - θ L ^ 2) / 6 by ring]
  exact add_le_add hm le_rfl

private theorem norm_sub_real_sq (L p : ℝ) :
    ‖P L - (p : ℂ)‖ ^ 2 = (m L - p) ^ 2 + Y L ^ 2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  simp [P,pow_two]

private theorem norm_point_sq (L : ℝ) : ‖P L‖ ^ 2 = m L ^ 2 + Y L ^ 2 := by
  simpa using norm_sub_real_sq L 0

private theorem norm_sub_one_sq (L : ℝ) : ‖P L - 1‖ ^ 2 = (m L - 1) ^ 2 + Y L ^ 2 := by
  simpa using norm_sub_real_sq L 1

theorem Root.norm_sub_pos (h : Root L (θ L)) (p : ℝ) : 0 < ‖P L - (p : ℂ)‖ := by
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  exact hy.trans_le (by simpa [P,abs_of_pos hy] using Complex.abs_im_le_norm (P L - (p : ℂ)))

theorem endpointRadius_of_half_le (hm : 1/2 ≤ m L) : endpointRadius L = ‖P L‖ := by
  apply max_eq_left
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_one_sq,norm_point_sq]
  linarith only [hm]

theorem endpointRadius_of_le_half (hm : m L ≤ 1/2) : endpointRadius L = ‖P L - 1‖ := by
  apply max_eq_right
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),norm_sub_one_sq,norm_point_sq]
  linarith only [hm]

theorem norm_sub_le_endpointRadius (L : ℝ) (hp : p ∈ Icc 0 1) :
    ‖P L - (p : ℂ)‖ ≤ endpointRadius L := by
  rcases le_total (1/2) (m L) with hm | hm
  · rw [endpointRadius_of_half_le hm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
      norm_sub_real_sq,norm_point_sq]
    linarith only [mul_nonneg hp.1 (show 0 ≤ 2*m L - p by linarith only [hm,hp.2])]
  rw [endpointRadius_of_le_half hm,← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    norm_sub_real_sq,norm_sub_one_sq]
  linarith only [mul_nonneg (sub_nonneg.mpr hp.2)
    (show 0 ≤ 1 + p - 2*m L by linarith only [hm,hp.1])]

theorem Root.capacity_pos (h : Root L (θ L)) (hT : T ∈ Ioo 0 π)
    (hd : 0 < d₀) : 0 < axisCapacity L T d₀ :=
  div_pos (mul_pos (div_pos h.angle.1 h.Lpos) hd) (sin_pos_of_mem_Ioo hT)

/-- A check at the farther endpoint gives the gap for all centres. -/
theorem Root.capacityGap_of_sq {a : ℝ} (h : Root L (θ L)) (hp : p ∈ Icc 0 1)
    (ha : 0 ≤ a)
    (hk : endpointRadius L ^ 2 + 2 * Y L * endpointRadius L * a < κ ^ 2) :
    a < capacityGap L κ p := by
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  have hr := h.norm_sub_pos p
  have hm := norm_sub_le_endpointRadius L hp
  rw [capacityGap,lt_div_iff₀ (by positivity)]
  linarith only [hk,pow_le_pow_left₀ hr.le hm 2,
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (mul_pos two_pos hy).le) ha]

/-- The coefficient θ²/(6π) holds at the centre p = 0 up to π/2. -/
theorem Root.capacity_sq_origin (h : Root L (θ L)) (ht : θ L ≤ π/2)
    (hd : exp (h₀ L) ≤ d₀) (hl : θ L ≤ T) (hu : T < π) (hs : T ≤ θ L * d₀) :
    ‖P L‖ ^ 2 + 2 * Y L * ‖P L‖ * (θ L ^ 2 / (6 * π)) < axisCapacity L T d₀ ^ 2 := by
  have hp := h.angle.1
  have ha : sin (θ L) * (θ L ^ 2 / (6 * π)) < θ L ^ 3 / (6 * π) := by
    calc
      _ < θ L * (θ L ^ 2 / (6 * π)) := mul_lt_mul_of_pos_right (sin_lt hp) (by positivity)
      _ = θ L ^ 3 / (6 * π) := by ring
  have hk := h.capacity_pos ⟨hp.trans_le hl,hu⟩ ((exp_pos _).trans_le hd)
  have hb := log_le_sub_one_of_pos (pow_pos (div_pos hk h.norm_pos) 2)
  rw [log_pow,Nat.cast_ofNat] at hb
  have hc : 1 + 2 * sin (θ L) * (θ L ^ 2 / (6 * π)) < (axisCapacity L T d₀ / ‖P L‖) ^ 2 := by
    linarith only [ha,hb,h.log_capacity_lower ht hd hl hu hs]
  rw [div_pow,lt_div_iff₀ (pow_pos h.norm_pos _)] at hc
  rw [h.Y_norm_sin]
  linarith only [hc]

/-- The small-angle argument applies whenever the origin is the farther endpoint. -/
theorem Root.capacityGap_of_half_le (h : Root L (θ L)) (ht : θ L ≤ π/2)
    (hm : 1/2 ≤ m L) (hd : exp (h₀ L) ≤ d₀) (hl : θ L ≤ T) (hu : T < π)
    (hs : T ≤ θ L * d₀) (hp : p ∈ Icc 0 1) :
    θ L ^ 2 / (6 * π) < capacityGap L (axisCapacity L T d₀) p := by
  apply h.capacityGap_of_sq hp (by positivity)
  rw [endpointRadius_of_half_le hm]
  exact h.capacity_sq_origin ht hd hl hu hs

theorem Root.capacity_sq_of_half_le (h : Root L (θ L)) (ht : θ L ≤ π/2)
    (hm : 1/2 ≤ m L) (hd : exp (h₀ L) ≤ d₀) (hl : θ L ≤ T) (hu : T < π)
    (hs : T ≤ θ L * d₀) :
    endpointRadius L ^ 2 + 2 * Y L * endpointRadius L * (θ L ^ 2 / 20) <
      axisCapacity L T d₀ ^ 2 := by
  rw [endpointRadius_of_half_le hm]
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  refine lt_of_le_of_lt ?_ (h.capacity_sq_origin ht hd hl hu hs)
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by linarith only [pi_lt_d2]))
    (by positivity))

/- The second argument estimates the normalized horizontal distance
(1-m)/Y by θ − 0.77. It only needs the value at 7/5, since both
Y and θ + cot θ decrease on [6/5,7/5]. -/
private theorem cot_add_anti : AntitoneOn (fun t => cos t / sin t + t) (Ioo 0 π) := by
  have hd (t : ℝ) (ht : t ∈ Ioo 0 π) :
      HasDerivAt (fun x => cos x / sin x + x) (-(cos t / sin t) ^ 2) t := by
    have hs := sin_pos_of_mem_Ioo ht
    refine (((hasDerivAt_cos t).fun_div (hasDerivAt_sin t) hs.ne').fun_add
      (hasDerivAt_id' t)).congr_deriv ?_
    field_simp
    ring
  apply antitoneOn_of_deriv_nonpos (convex_Ioo _ _)
    (fun t ht => (hd t ht).continuousAt.continuousWithinAt)
    (fun t ht => (hd t (interior_subset ht)).differentiableAt.differentiableWithinAt)
  intro t ht
  rw [(hd _ (interior_subset ht)).deriv]
  exact neg_nonpos.mpr (sq_nonneg _)

private theorem at_six_fifths : 0.36 ≤ cos 1.2 ∧ 0.92 ≤ sin 1.2 := by
  have ha : 0.37 ≤ π / 2 - 1.2 := by linarith only [pi_gt_d4]
  have hb : π / 2 - 1.2 ≤ 0.38 := by linarith only [pi_lt_d4]
  have hc : 0 ≤ π / 2 - 1.2 := by linarith only [ha]
  rw [← sin_pi_div_two_sub,← cos_pi_div_two_sub (1.2 : ℝ)]
  constructor
  · refine le_trans ?_ (sin_ge_sub_cube hc)
    linarith only [ha,pow_le_pow_left₀ hc hb 3]
  refine le_trans ?_ one_sub_sq_div_two_le_cos
  linarith only [pow_le_pow_left₀ hc hb 2]

theorem Root.half_lt_m_of_small (h : Root L (θ L)) (ht : θ L ≤ 1.2) : 1/2 < m L := by
  obtain ⟨hc,hs⟩ := at_six_fifths
  have he : 1.432 ≤ exp (1.2 * cos 1.2 / sin 1.2) := by
    refine le_trans ?_ (add_one_le_exp _)
    have ha : 0.432 ≤ 1.2 * cos 1.2 / sin 1.2 := by
      rw [le_div_iff₀ (by linarith only [hs] : 0 < sin 1.2)]
      linarith only [hc,sin_le_one 1.2]
    linarith only [ha]
  rw [h.m_exp]
  exact lt_of_lt_of_le (lt_of_lt_of_le (by norm_num)
    (mul_le_mul he hc (by norm_num) (exp_pos _).le))
    (m_anti h.angle.1 ht (by linarith only [pi_gt_three]))

/-- The angle test in §1 also holds without estimating the logarithm ℓ. -/
theorem Root.small_height (h : Root L (θ L)) (ht : θ L ≤ 1.2) :
    θ L * exp (h₀ L) < π/2 := by
  have hb : 0.8 < (β L).re := by
    rw [beta_re,lt_sub_comm,div_lt_iff₀ two_pi_pos]
    linarith only [ht,pi_gt_three]
  have hc := hb.trans_le ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hp : 0 < ‖β L‖ := norm_pos_iff.mpr (Complex.normSq_pos.mp (phase_norm_pos h))
  rw [h₀,exp_neg,exp_log hp,← div_eq_mul_inv,div_lt_iff₀ hp]
  linarith only [ht,mul_lt_mul_of_pos_left hc pi_pos,pi_gt_three]

private theorem at_seven_fifths :
    1 ≤ exp (1.4 * cos 1.4 / sin 1.4) * sin 1.4 * (cos 1.4 / sin 1.4 + 0.63) := by
  have ha : 0.17079 ≤ π / 2 - 1.4 := by linarith only [pi_gt_d6]
  have hb : π / 2 - 1.4 ≤ 0.1708 := by linarith only [pi_lt_d4]
  have hp : 0 ≤ π / 2 - 1.4 := by linarith only [ha]
  have hc : 0.1699 ≤ cos 1.4 := by
    rw [← sin_pi_div_two_sub]
    refine le_trans ?_ (sin_ge_sub_cube hp)
    linarith only [ha,pow_le_pow_left₀ hp hb 3]
  have hs : 0.985 ≤ sin 1.4 := by
    rw [← cos_pi_div_two_sub]
    refine le_trans ?_ one_sub_sq_div_two_le_cos
    linarith only [pow_le_pow_left₀ hp hb 2]
  have hsp : 0 < sin 1.4 := by linarith only [hs]
  have he : 1.266 ≤ exp (1.4 * cos 1.4 / sin 1.4) := by
    refine le_trans (b := exp 0.23786)
      (le_trans (by norm_num) (quadratic_le_exp_of_nonneg (by norm_num))) (exp_le_exp.mpr ?_)
    rw [le_div_iff₀ hsp]
    linarith only [hc,sin_le_one 1.4]
  rw [mul_assoc,mul_add,mul_div_cancel₀ _ hsp.ne']
  have hx : 0.79045 ≤ cos 1.4 + sin 1.4 * 0.63 := by linarith only [hc,hs]
  exact le_trans (by norm_num) (mul_le_mul he hx (by norm_num) (exp_pos _).le)

/-- The normalized horizontal distance to the right endpoint grows at least
as fast as the angle. The upper bound at 7/5 thus controls the whole sector. -/
theorem Root.right_endpoint (h : Root L (θ L)) (ht : θ L ∈ Icc 1.2 1.4) :
    1 - m L ≤ Y L * (θ L - 0.77) := by
  have ha := Y_anti (x := θ L) (by linarith only [ht.1]) ht.2
    (by linarith only [pi_gt_three])
  rw [← h.Y_exp] at ha
  have hb : 1.4 ∈ Ioo (0 : ℝ) π := ⟨by norm_num,by linarith only [pi_gt_three]⟩
  have hc := cot_add_anti h.angle hb ht.2
  have hd : 0 ≤ cos 1.4 / sin 1.4 + 0.63 := by
    have hs := sin_pos_of_mem_Ioo hb
    have hcos : 0 ≤ cos 1.4 := cos_nonneg_of_mem_Icc
      ⟨by linarith only [pi_pos],by linarith only [pi_gt_three]⟩
    positivity
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  have hm := at_seven_fifths.trans (mul_le_mul_of_nonneg_right ha hd)
  rw [m,mul_div_assoc]
  linarith only [hm,mul_le_mul_of_nonneg_left hc hy.le]

private theorem radius_sq_bound {r : ℝ} (h : Root L (θ L)) (ht : θ L ∈ Icc 1.2 (π/2))
    (hr : 0.43 ≤ r) (hmr : 1 - m L ≤ Y L * r) :
    endpointRadius L ^ 2 ≤ Y L ^ 2 * (1 + r ^ 2) := by
  rcases le_total (1/2) (m L) with hm | hm
  · have hs := at_six_fifths.2.trans (sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [pi_pos]) ht.2 ht.1)
    have hy : ‖P L‖ * 0.92 ≤ Y L := by
      rw [h.Y_norm_sin]
      exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)
    have hq : 1 / 0.92 ^ 2 ≤ 1 + r ^ 2 := by
      linarith only [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.43) hr 2]
    rw [endpointRadius_of_half_le hm]
    linarith only [pow_le_pow_left₀ (by positivity) hy 2,
      mul_le_mul_of_nonneg_left hq (sq_nonneg (Y L))]
  rw [endpointRadius_of_le_half hm,norm_sub_one_sq]
  linarith only [pow_le_pow_left₀ (by linarith only [hm]) hmr 2]

/-- Direct bound on the farther endpoint, without a subdivision in θ. -/
theorem Root.endpointRadius_sq_bound (h : Root L (θ L)) (ht : θ L ∈ Icc 1.2 1.4) :
    endpointRadius L ^ 2 ≤ Y L ^ 2 * (1 + (θ L - 0.77) ^ 2) :=
  radius_sq_bound h ⟨ht.1,by linarith only [ht.2,pi_gt_three]⟩
    (by linarith only [ht.1]) (h.right_endpoint ht)

/-- On this sector the reciprocal squared norm is bounded below by 7θ/6.
The polynomial majorant for θ‖β‖² attains its maximum at the right endpoint. -/
theorem Root.height_sq_sector (h : Root L (θ L)) (ht : θ L ≤ 1.4) :
    7 / 6 * θ L < exp (h₀ L) ^ 2 := by
  have hp := h.angle.1
  have hh : θ L ≤ π/2 := by linarith only [pi_gt_three,ht]
  have ha : 7 * θ L / 22 ≤ θ L / π := by
    rw [le_div_iff₀ pi_pos]
    linarith only [mul_le_mul_of_nonneg_right (show π ≤ 22/7 by linarith only [pi_lt_d4]) hp.le]
  have hb : θ L / π ≤ 1/2 := (div_le_iff₀ pi_pos).mpr (by linarith)
  have hc : Complex.normSq (β L) ≤ 1 - 7 * θ L / 22 + 9/32 * (7 * θ L / 22) ^ 2 := by
    refine (h.beta_sq_bound hh).trans ?_
    have he : 1 + θ L ^ 2 / 16 ≤ 9 / 8 := by
      linarith only [pow_le_pow_left₀ hp.le ht 2]
    have hf : 0 ≤ 1 - 9/32 * (θ L / π + 7 * θ L / 22) := by linarith only [ha,hb]
    linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg (θ L / π)),
      mul_nonneg (sub_nonneg.mpr ha) hf]
  rw [h.height_sq,lt_div_iff₀ (phase_norm_pos h)]
  have hd : 0 ≤ 1 - 7/22 * (1.4 + θ L) := by linarith only [ht]
  linarith only [mul_le_mul_of_nonneg_left hc hp.le, mul_nonneg (sub_nonneg.mpr ht) hd,
    pow_le_pow_left₀ hp.le ht 3]

/-- The large-angle scalar test in §1, using only the endpoint estimates. -/
theorem Root.endpointRadius_height (h : Root L (θ L)) (ht : θ L ∈ Icc 1.2 1.4) :
    endpointRadius L ^ 2 + 2 * Y L * endpointRadius L * (θ L ^ 2 / 20) <
      Y L ^ 2 * exp (h₀ L) ^ 2 := by
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  have hu := h.endpointRadius_sq_bound ht
  have he : 1 + (θ L - 0.77) ^ 2 ≤ 1.184 ^ 2 := by
    have ha : 0 ≤ θ L - 0.77 := by linarith only [ht.1]
    have hb : θ L - 0.77 ≤ 0.63 := by linarith only [ht.2]
    linarith only [pow_le_pow_left₀ ha hb 2]
  have hr : endpointRadius L ≤ Y L * 1.184 := by
    have hrp : 0 ≤ endpointRadius L := h.norm_pos.le.trans (le_max_left _ _)
    rw [← sq_le_sq₀ hrp (by positivity),mul_pow]
    exact hu.trans (mul_le_mul_of_nonneg_left he (sq_nonneg _))
  have ha : 1 + (θ L - 0.77) ^ 2 + 1.184 * θ L ^ 2 / 10 ≤ 7 / 6 * θ L := by
    linarith only [mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2),ht.2]
  refine lt_of_le_of_lt ?_ (mul_lt_mul_of_pos_left (ha.trans_lt (h.height_sq_sector ht.2))
    (pow_pos hy 2))
  linarith only [hu,mul_le_mul_of_nonneg_left hr (show 0 ≤ Y L * θ L ^ 2 by positivity)]

/-- A lower bound for d₀ alone can be used on the large-angle sector. -/
theorem Root.capacity_sq_of_height {a : ℝ} (h : Root L (θ L)) (hT : T ∈ Ioo 0 π)
    (hd : exp (h₀ L) ≤ d₀)
    (hcheck : endpointRadius L ^ 2 + 2 * Y L * endpointRadius L * a <
      Y L ^ 2 * exp (h₀ L) ^ 2) :
    endpointRadius L ^ 2 + 2 * Y L * endpointRadius L * a < axisCapacity L T d₀ ^ 2 := by
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  have ha : Y L * exp (h₀ L) ≤ axisCapacity L T d₀ := by
    rw [axisCapacity,le_div_iff₀ (sin_pos_of_mem_Ioo hT)]
    exact (mul_le_of_le_one_right (by positivity) (sin_le_one T)).trans
      (mul_le_mul_of_nonneg_left hd hy.le)
  rw [← mul_pow] at hcheck
  exact hcheck.trans_le (pow_le_pow_left₀ (by positivity) ha _)

/-- Common estimate on the full range 0 < θ ≤ 7/5. -/
theorem Root.capacity_sq_sector (h : Root L (θ L)) (ht : θ L ≤ 7/5)
    (hd : exp (h₀ L) ≤ d₀) (hl : θ L ≤ T) (hu : T < π) (hs : T ≤ θ L * d₀) :
    endpointRadius L ^ 2 + 2 * Y L * endpointRadius L * (θ L ^ 2 / 20) <
      axisCapacity L T d₀ ^ 2 := by
  rcases le_total (θ L) 1.2 with hm | hm
  · exact h.capacity_sq_of_half_le (by linarith only [hm,pi_gt_three])
      (h.half_lt_m_of_small hm).le hd hl hu hs
  exact h.capacity_sq_of_height ⟨h.angle.1.trans_le hl,hu⟩ hd
    (h.endpointRadius_height ⟨hm,by linarith only [ht]⟩)

/-- The uniform gap in (6) of the sector argument. -/
theorem Root.capacityGap_sector (h : Root L (θ L)) (ht : θ L ≤ 7/5)
    (hd : exp (h₀ L) ≤ d₀) (hl : θ L ≤ T) (hu : T < π) (hs : T ≤ θ L * d₀)
    (hp : p ∈ Icc 0 1) :
    θ L ^ 2 / 20 < capacityGap L (axisCapacity L T d₀) p :=
  h.capacityGap_of_sq hp (by positivity) (h.capacity_sq_sector ht hd hl hu hs)

theorem Root.one_le_norm (h : Root L (θ L)) (ht : θ L ≤ π/2) : 1 ≤ ‖P L‖ := by
  have hc := cos_nonneg_of_mem_Icc ⟨(neg_nonpos.mpr pi_div_two_pos.le).trans h.angle.1.le,ht⟩
  rw [h.norm_exp,one_le_exp_iff]
  exact div_nonneg (mul_nonneg h.angle.1.le hc) h.sine.le

theorem Root.Y_le_radius (h : Root L (θ L)) : Y L ≤ endpointRadius L := by
  rw [h.Y_norm_sin]
  exact (mul_le_of_le_one_right (norm_nonneg _) (sin_le_one _)).trans (le_max_left _ _)

/-- Explicit margin for the tails of the two arcs in §4. -/
theorem Root.capacity_tail (h : Root L (θ L)) (ht : θ L ≤ 7/5)
    (hd : exp (h₀ L) ≤ d₀) (hl : θ L ≤ T) (hu : T < π) (hs : T ≤ θ L * d₀) :
    endpointRadius L + 0.047 * θ L ^ 2 * Y L < axisCapacity L T d₀ := by
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  have hk := h.capacity_pos ⟨h.angle.1.trans_le hl,hu⟩ ((exp_pos _).trans_le hd)
  have hr := hy.trans_le h.Y_le_radius
  have ht' := pow_le_pow_left₀ h.angle.1.le ht 2
  rw [← sq_lt_sq₀ (by positivity) hk.le]
  refine lt_of_le_of_lt ?_ (h.capacity_sq_sector ht hd hl hu hs)
  linarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ θ L ^ 2 * Y L ^ 2 by positivity),
    mul_le_mul_of_nonneg_left h.Y_le_radius (show 0 ≤ θ L ^ 2 * Y L by positivity),
    mul_nonneg (sq_nonneg (θ L)) (sq_nonneg (Y L))]

theorem Root.capacity_gt_one (h : Root L (θ L)) (ht : θ L ≤ π/2)
    (hd : exp (h₀ L) ≤ d₀) (hl : θ L ≤ T) (hu : T < π) (hs : T ≤ θ L * d₀) :
    1 < axisCapacity L T d₀ := by
  have hp := h.angle.1
  have hk := h.capacity_pos ⟨hp.trans_le hl,hu⟩ ((exp_pos _).trans_le hd)
  have hh := (show 0 < θ L ^ 3 / (6 * π) by positivity).trans_le
    (h.log_capacity_lower ht hd hl hu hs)
  exact (h.one_le_norm ht).trans_lt ((one_lt_div h.norm_pos).mp
    ((log_pos_iff (div_pos hk h.norm_pos).le).mp hh))

/- Near π/2, the lower bound for d₀ alone no longer suffices for the
whole unit interval. Here the displacement of T from π/2 contributes
a second gain. We use x = π/2 − θ. -/
private theorem axis_right_endpoint {x : ℝ} (h : Root L (θ L)) (ht : θ L ∈ Icc 1.4 (π/2))
    (hx : x ∈ Icc 0 0.171) (he : x = π/2 - θ L) :
    1 - m L ≤ Y L * (1 - 2.125 * x) := by
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  have hc : x ≤ cos (θ L) / sin (θ L) := by
    have ha := cot_add_anti h.angle ⟨pi_div_two_pos,half_lt_self pi_pos⟩ ht.2
    simp only [cos_pi_div_two,zero_div,zero_add] at ha
    linarith only [he,ha]
  have hr : 1 + 1.4*x + (1.4*x) ^ 2 / 2 ≤ exp (θ L * cos (θ L) / sin (θ L)) := by
    rw [mul_div_assoc]
    exact (quadratic_le_exp_of_nonneg (mul_nonneg (by norm_num) hx.1)).trans
      (exp_le_exp.mpr (mul_le_mul ht.1 hc hx.1 h.angle.1.le))
  have hs : 1 - x ^ 2 / 2 ≤ sin (θ L) := by
    simpa only [he,cos_pi_div_two_sub] using (one_sub_sq_div_two_le_cos (x := x))
  have hs' : 0 ≤ 1 - x ^ 2 / 2 := by linarith only [pow_le_pow_left₀ hx.1 hx.2 2]
  have hY : 1 + 1.4*x ≤ Y L := by
    rw [h.Y_exp]
    refine le_trans ?_ (mul_le_mul hr hs hs' (exp_pos _).le)
    have hg : 0 ≤ 0.48 - 0.7*x - 0.49*x^2 := by
      linarith only [hx.2,pow_le_pow_left₀ hx.1 hx.2 2]
    linarith only [mul_nonneg (sq_nonneg x) hg]
  have hu : 1 ≤ Y L * (1 - 1.125*x) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hY (by linarith only [hx.2]))
    linarith only [mul_nonneg hx.1 (show 0 ≤ 0.275 - 1.575*x by linarith only [hx.2])]
  rw [m,mul_div_assoc]
  linarith only [hu,mul_le_mul_of_nonneg_left hc hy.le]

private theorem axis_sin_sq {x : ℝ} (hx : x ∈ Icc 0 0.171)
    (hl : π/2 + 0.426 - 1.6*x ≤ T) (hu : T < π) :
    sin T ^ 2 ≤ 1 - 0.939 * (0.426 - 1.6*x) ^ 2 := by
  let w := 0.426 - 1.6*x
  have hw : 0 ≤ w := by unfold w; linarith only [hx.2]
  have hw' : w ≤ 0.426 := by unfold w; linarith only [hx.1]
  have ha : 0.9695 * w ≤ sin (T - π/2) := by
    refine le_trans ?_ (sin_le_sin_of_le_of_le_pi_div_two
      (show -(π/2) ≤ w by linarith only [pi_pos,hw]) (by linarith only [hu])
      (by unfold w; linarith only [hl]))
    refine le_trans ?_ (sin_ge_sub_cube hw)
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw hw' 2) hw,hw]
  have hb := pow_le_pow_left₀ (mul_nonneg (by norm_num) hw) ha 2
  rw [sin_sub,cos_pi_div_two,sin_pi_div_two,mul_zero,mul_one,zero_sub,neg_sq] at hb
  change sin T ^ 2 ≤ 1 - 0.939 * w ^ 2
  linarith only [hb,sq_nonneg w,sin_sq_add_cos_sq T]

private theorem axis_polynomial {x : ℝ} (hx : x ∈ Icc 0 0.171) :
    (1 + (1 - 2.125*x) ^ 2 + 0.16 * (1.415 - x)) *
      (1 - 0.939 * (0.426 - 1.6*x) ^ 2) < (1.36 - 0.36*x) ^ 2 := by
  linarith only [hx.1,sq_nonneg x,sq_nonneg (x - 0.02),
    mul_nonneg (sq_nonneg x) (sub_nonneg.mpr hx.2),sq_nonneg (x ^ 2)]

/-- A sufficient condition above 7/5, using affine lower bounds for
the axial derivative and strip height. At π/2 this only requires
d₀ ≥ 1.36 and T ≥ π/2 + 0.426. -/
theorem Root.capacityGap_right (h : Root L (θ L)) (ht : θ L ∈ Icc 1.4 (π/2))
    (hd : 1.36 - 0.36 * (π/2 - θ L) ≤ d₀)
    (hl : π/2 + 0.426 - 1.6 * (π/2 - θ L) ≤ T)
    (hu : T < π) (hp : p ∈ Icc 0 1) :
    0.08 < capacityGap L (axisCapacity L T d₀) p := by
  let x := π/2 - θ L
  change 1.36 - 0.36 * x ≤ d₀ at hd
  change π/2 + 0.426 - 1.6 * x ≤ T at hl
  have hx : x ∈ Icc 0 0.171 := ⟨sub_nonneg.mpr ht.2,by
    unfold x; linarith only [pi_lt_d4,ht.1]⟩
  have hy : 0 < Y L := div_pos h.angle.1 h.Lpos
  have hT : 0 < T := by linarith only [hl,pi_pos,hx.2]
  have ha := radius_sq_bound h ⟨by linarith only [ht.1],ht.2⟩
    (by linarith only [hx.2]) (axis_right_endpoint h ht hx rfl)
  have hb : 1 + (1 - 2.125*x) ^ 2 ≤ (1.415 - x) ^ 2 := by
    linarith only [hx.1,mul_nonneg hx.1 (sub_nonneg.mpr hx.2)]
  have hr : endpointRadius L ≤ Y L * (1.415 - x) := by
    have hrp := hy.le.trans h.Y_le_radius
    rw [← sq_le_sq₀ hrp (mul_nonneg hy.le (by linarith only [hx.2])),mul_pow]
    exact ha.trans (mul_le_mul_of_nonneg_left hb (sq_nonneg _))
  let Q := 1 + (1 - 2.125*x) ^ 2 + 0.16 * (1.415 - x)
  have hq : 0 ≤ Q := by unfold Q; linarith only [sq_nonneg (1 - 2.125*x),hx.2]
  have hs : Q * sin T ^ 2 < d₀ ^ 2 :=
    (mul_le_mul_of_nonneg_left (axis_sin_sq hx hl hu) hq).trans_lt
      ((axis_polynomial hx).trans_le (pow_le_pow_left₀ (by linarith only [hx.2]) hd 2))
  have hc : endpointRadius L ^ 2 + 2 * Y L * endpointRadius L * 0.08 ≤ Y L ^ 2 * Q := by
    unfold Q
    linarith only [ha,mul_le_mul_of_nonneg_left hr hy.le]
  apply h.capacityGap_of_sq hp (by norm_num)
  rw [axisCapacity,div_pow,lt_div_iff₀ (pow_pos (sin_pos_of_pos_of_lt_pi hT hu) 2),mul_pow]
  exact (mul_le_mul_of_nonneg_right hc (sq_nonneg _)).trans_lt
    (by rw [mul_assoc]; exact mul_lt_mul_of_pos_left hs (pow_pos hy 2))

end TetrationEnergy.Single.Fixed
