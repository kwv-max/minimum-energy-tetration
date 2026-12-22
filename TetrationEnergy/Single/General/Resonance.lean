import TetrationEnergy.Single.General.Symbol
import TetrationEnergy.Single.General.Phase
import TetrationEnergy.Single.General.Index

/-!
# Resonances of the real Fourier symbol

For radial index `1 + 1/n` the amplitude equals one and the phase is a
full number of turns at the same real frequency. Here the multiplier
vanishes with negative derivative. This rules out a uniform positive
lower bound for this symbol alone. The first full turn also gives a
negative mode for every index below two. Together with continuity this
extends the obstruction to a range strictly above two.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set Filter Topology TetrationEnergy.Welding

variable {L : ℝ} {n : ℕ}

private theorem resonance_delta_pos (h : Root L (θ L)) (hn : 0 < n)
    (hv : ν L = 1 + 1/(n:ℝ)) : 0 < δ L := by
  apply (phase_vertical_pos_iff h).mpr
  rw [hv]
  exact lt_add_of_pos_right _ (by positivity)

theorem resonance_phase (h : Root L (θ L)) (hn : 0 < n)
    (hv : ν L = 1 + 1/(n:ℝ)) :
    u L * (-u L / δ L) - δ L = -((n:ℝ)*(2*π)) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have hd := resonance_delta_pos h hn hv
  have he := phase_resonance h
  rw [hv,add_sub_cancel_left,one_div,inv_mul_eq_div,div_eq_iff hn'.ne'] at he
  rw [← mul_div_assoc,div_sub' hd.ne',div_eq_iff hd.ne']
  linarith only [he]

private theorem resonance_amplitude (hd : 0 < δ L) :
    exp (-u L-δ L*(-u L / δ L)) = 1 := by
  rw [mul_div_cancel₀ _ hd.ne',sub_self,exp_zero]

theorem resonance_energy_zero (h : Root L (θ L)) (hn : 0 < n)
    (hv : ν L = 1 + 1/(n:ℝ)) :
    energy (exp (-2*π*(-u L / δ L))) (exp (-u L-δ L*(-u L / δ L)))
      (cos (u L*(-u L / δ L)-δ L)) = 0 := by
  rw [resonance_amplitude (resonance_delta_pos h hn hv),resonance_phase h hn hv,
    cos_neg,cos_nat_mul_two_pi]
  unfold energy
  ring

theorem resonance_no_fourier_lower (h : Root L (θ L)) (hn : 0 < n)
    (hv : ν L = 1 + 1/(n:ℝ)) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, mass (exp (-2*π*s)) (exp (-u L-δ L*s)) ≤
      C * energy (exp (-2*π*s)) (exp (-u L-δ L*s)) (cos (u L*s-δ L)) := by
  rintro ⟨C,_,hC⟩
  have he := hC (-u L / δ L)
  rw [resonance_energy_zero h hn hv,mul_zero] at he
  exact he.not_gt (by unfold mass; positivity)

theorem resonance_energy_deriv (h : Root L (θ L)) (hn : 0 < n)
    (hv : ν L = 1 + 1/(n:ℝ)) :
    HasDerivAt (fun s => energy (exp (-2*π*s)) (exp (-u L-δ L*s)) (cos (u L*s-δ L)))
      (δ L*(1-exp (-2*π*(-u L / δ L)))) (-u L / δ L) := by
  let x := -u L / δ L
  have hb := ((hasDerivAt_id' x).const_mul (-2*π)).exp
  have hq := (((hasDerivAt_id' x).const_mul (δ L)).const_sub (-u L)).exp
  have hc := (((hasDerivAt_id' x).const_mul (u L)).sub_const (δ L)).cos
  unfold energy
  apply (((hb.fun_mul (hq.pow 2)).const_add 1).sub
    (((hb.const_add 1).fun_mul hq).fun_mul hc)).congr_deriv
  dsimp only [x,Pi.pow_apply]
  rw [resonance_amplitude (resonance_delta_pos h hn hv),resonance_phase h hn hv,
    cos_neg,cos_nat_mul_two_pi,show sin (-((n:ℝ)*(2*π))) = 0 from
      by simpa only [zero_sub,sin_zero] using sin_sub_nat_mul_two_pi 0 n]
  ring

/-- The multiplier is strictly negative just to the right of the resonance. -/
theorem resonance_energy_negative (h : Root L (θ L)) (hn : 0 < n)
    (hv : ν L = 1 + 1/(n:ℝ)) :
    ∀ᶠ s in 𝓝[>] (-u L / δ L),
      energy (exp (-2*π*s)) (exp (-u L-δ L*s)) (cos (u L*s-δ L)) < 0 := by
  have hd := resonance_delta_pos h hn hv
  have hu := phase_horizontal_pos h
  have hs := div_neg_of_neg_of_pos (neg_neg_of_pos hu) hd
  have hb := one_lt_exp_iff.mpr (mul_pos_of_neg_of_neg
    (show -2*π < 0 by linarith [pi_pos]) hs)
  have ht := (hasDerivAt_iff_tendsto_slope_left_right.mp (resonance_energy_deriv h hn hv)).2
  filter_upwards [self_mem_nhdsWithin,ht.eventually (gt_mem_nhds
    (mul_neg_of_pos_of_neg hd (sub_neg.mpr hb)))] with s hs' he
  rw [slope_def_field,resonance_energy_zero h hn hv,sub_zero,
    div_lt_iff₀ (sub_pos.mpr hs'),zero_mul] at he
  exact he

theorem phase_continuousAt (h : Root L (θ L)) : ContinuousAt u L ∧ ContinuousAt δ L := by
  have ht : ContinuousAt θ L := theta_continuousOn.continuousAt (isOpen_Ioi.mem_nhds h.supercritical)
  have hl : ContinuousAt ℓ L :=
    (ht.div (continuous_sin.continuousAt.comp ht) h.sine.ne').log (div_pos h.angle.1 h.sine).ne'
  have ha : ContinuousAt Λ L := by
    change ContinuousAt (fun x => Complex.mk (ℓ x) (θ x)) L
    simp only [Complex.mk_eq_add_mul_I]
    fun_prop
  have hb : ContinuousAt β L := continuousAt_const.sub (ha.div_const _)
  have hc := ha.div hb (Complex.normSq_pos.mp (phase_norm_pos h))
  exact ⟨Complex.continuous_re.continuousAt.comp hc,Complex.continuous_im.continuousAt.comp hc⟩

/-- A single frequency works for all logarithmic bases in a neighborhood. -/
theorem resonance_bad_frequency (h : Root L (θ L)) (hn : 0 < n)
    (hv : ν L = 1 + 1/(n:ℝ)) :
    ∃ s : ℝ, ∀ᶠ x in 𝓝 L,
      energy (exp (-2*π*s)) (exp (-u x-δ x*s)) (cos (u x*s-δ x)) < 0 := by
  obtain ⟨s,hs⟩ := (resonance_energy_negative h hn hv).exists
  obtain ⟨hu,hd⟩ := phase_continuousAt h
  have hc : ContinuousAt
      (fun x => energy (exp (-2*π*s)) (exp (-u x-δ x*s)) (cos (u x*s-δ x))) L := by
    unfold energy
    fun_prop
  exact ⟨s,hc.eventually (gt_mem_nhds hs)⟩

private theorem negative_mode_no_fourier_lower {x s : ℝ}
    (hx : energy (exp (-2*π*s)) (exp (-u x-δ x*s)) (cos (u x*s-δ x)) < 0) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, mass (exp (-2*π*t)) (exp (-u x-δ x*t)) ≤
      C * energy (exp (-2*π*t)) (exp (-u x-δ x*t)) (cos (u x*t-δ x)) := by
  rintro ⟨C,hp,hC⟩
  exact ((hC s).trans_lt (mul_neg_of_pos_of_neg hp hx)).not_ge (by unfold mass; positivity)

theorem resonance_nearby_no_fourier_lower (h : Root L (θ L)) (hn : 0 < n)
    (hv : ν L = 1 + 1/(n:ℝ)) :
    ∀ᶠ x in 𝓝 L, ¬ ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, mass (exp (-2*π*s)) (exp (-u x-δ x*s)) ≤
      C * energy (exp (-2*π*s)) (exp (-u x-δ x*s)) (cos (u x*s-δ x)) := by
  obtain ⟨s,hs⟩ := resonance_bad_frequency h hn hv
  exact hs.mono fun _ hx => negative_mode_no_fourier_lower hx

theorem resonance_existsUnique (hn : 0 < n) :
    ∃! L : ℝ, exp (-1) < L ∧ ν L = 1 + 1/(n:ℝ) := by
  obtain ⟨L,hL,he⟩ := nu_bijective.surjOn
    (show 1 + 1/(n:ℝ) ∈ Ioi 0 by rw [mem_Ioi]; positivity)
  exact ⟨L,⟨hL,he⟩,fun x hx => nu_bijective.injOn hx.1 hL (hx.2.trans he.symm)⟩

theorem resonance_base_existsUnique (hn : 0 < n) :
    ∃! a : ℝ, exp (1 / exp 1) < a ∧ ν (log a) = 1 + 1/(n:ℝ) := by
  obtain ⟨L,⟨hL,he⟩,huniq⟩ := resonance_existsUnique hn
  refine ⟨exp L,⟨?_,by rwa [log_exp]⟩,?_⟩
  · rw [exp_lt_exp,one_div,← exp_neg]
    exact hL
  rintro a ⟨ha,hν⟩
  have hl := (root_log_supercritical ha).supercritical
  rw [← huniq (log a) ⟨hl,hν⟩,exp_log ((exp_pos _).trans ha)]

/-- The principal angle lies strictly below π, so the phase vector
has length strictly below a full turn. -/
theorem phase_sq_lt_two_pi_sq (h : Root L (θ L)) : δ L ^ 2 + u L ^ 2 < (2*π)^2 := by
  have hid : (2*π)^2 * Complex.normSq (β L) = (2*π - θ L)^2 + ℓ L^2 := by
    rw [Complex.normSq_apply,beta_re,beta_im]
    field_simp
  rw [phase_norm h,div_lt_iff₀ (phase_norm_pos h),hid]
  linarith only [mul_pos pi_pos (sub_pos.mpr h.angle.2)]

/-- At the frequency with phase `−2π`, the energy factors as
`(1-q)(1-bq)`. For every index below two these factors have opposite signs. -/
theorem energy_negative_of_nu_lt_two (h : Root L (θ L)) (hv : ν L < 2) :
    energy (exp (-2*π*((δ L-2*π)/u L))) (exp (-u L-δ L*((δ L-2*π)/u L)))
      (cos (u L*((δ L-2*π)/u L)-δ L)) < 0 := by
  let s := (δ L-2*π)/u L
  have hu := phase_horizontal_pos h
  have hs : u L*s = δ L-2*π := mul_div_cancel₀ _ hu.ne'
  have hq : exp (-u L-δ L*s) < 1 := by
    rw [exp_lt_one_iff]
    apply (mul_lt_mul_iff_right₀ hu).mp
    rw [mul_zero]
    linarith only [congrArg (fun x => δ L*x) hs,phase_resonance h,
      mul_neg_of_neg_of_pos (sub_neg.mpr hv) (phase_length_pos h)]
  have hbq : 1 < exp (-2*π*s) * exp (-u L-δ L*s) := by
    rw [← exp_add,one_lt_exp_iff]
    apply (mul_pos_iff_of_pos_left hu).mp
    linarith only [congrArg (fun x => (2*π+δ L)*x) hs,phase_sq_lt_two_pi_sq h]
  change energy (exp (-2*π*s)) (exp (-u L-δ L*s)) (cos (u L*s-δ L)) < 0
  rw [show u L*s-δ L = -(2*π) by linarith only [hs],cos_neg,cos_two_pi]
  unfold energy
  linarith only [mul_neg_of_pos_of_neg (sub_pos.mpr hq) (sub_neg.mpr hbq)]

theorem exists_negative_mode_of_nu_le_two (h : Root L (θ L)) (hv : ν L ≤ 2) :
    ∃ s : ℝ, energy (exp (-2*π*s)) (exp (-u L-δ L*s)) (cos (u L*s-δ L)) < 0 := by
  rcases hv.lt_or_eq with hlt | he
  · exact ⟨_,energy_negative_of_nu_lt_two h hlt⟩
  exact (resonance_energy_negative h (n := 1) (by decide) (by norm_num [he])).exists

theorem no_fourier_lower_of_nu_le_two (h : Root L (θ L)) (hv : ν L ≤ 2) :
    ¬ ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, mass (exp (-2*π*s)) (exp (-u L-δ L*s)) ≤
      C * energy (exp (-2*π*s)) (exp (-u L-δ L*s)) (cos (u L*s-δ L)) := by
  obtain ⟨_,hs⟩ := exists_negative_mode_of_nu_le_two h hv
  exact negative_mode_no_fourier_lower hs

/-- The obstruction persists for a full interval of indices above two. -/
theorem exists_negative_mode_threshold :
    ∃ r : ℝ, 2 < r ∧ ∀ L : ℝ, Root L (θ L) → ν L ≤ r →
      ∃ s : ℝ, energy (exp (-2*π*s)) (exp (-u L-δ L*s)) (cos (u L*s-δ L)) < 0 := by
  obtain ⟨L,⟨hL,hν⟩,_⟩ := resonance_existsUnique (n := 1) (by decide)
  obtain ⟨s,hs⟩ := resonance_bad_frequency (root_supercritical hL) (by decide) hν
  have he : ν L = 2 := by norm_num at hν; exact hν
  obtain ⟨r,hr,hsr⟩ := Metric.eventually_nhds_iff.mp hs
  obtain ⟨x,hx,hxl⟩ := exists_between (max_lt hL (sub_lt_self L hr))
  obtain ⟨hx₀,hx₁⟩ := max_lt_iff.mp hx
  refine ⟨ν x,he ▸ nu_strictAntiOn hx₀ hL hxl,?_⟩
  intro y hy hv
  rcases le_or_gt (ν y) 2 with hle | hgt
  · exact exists_negative_mode_of_nu_le_two hy hle
  have hxy := (nu_strictAntiOn.le_iff_ge hy.supercritical hx₀).mp hv
  have hyl := (nu_strictAntiOn.lt_iff_gt hL hy.supercritical).mp (he.trans_lt hgt)
  refine ⟨s,hsr ?_⟩
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hyl.le)]
  linarith only [hx₁,hxy]

theorem exists_no_fourier_lower_threshold :
    ∃ r : ℝ, 2 < r ∧ ∀ L : ℝ, Root L (θ L) → ν L ≤ r →
      ¬ ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, mass (exp (-2*π*s)) (exp (-u L-δ L*s)) ≤
        C * energy (exp (-2*π*s)) (exp (-u L-δ L*s)) (cos (u L*s-δ L)) := by
  obtain ⟨r,hr,he⟩ := exists_negative_mode_threshold
  refine ⟨r,hr,?_⟩
  intro L h hv
  obtain ⟨_,hs⟩ := he L h hv
  exact negative_mode_no_fourier_lower hs

end TetrationEnergy.Single.Fixed
