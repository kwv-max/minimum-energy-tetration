import TetrationEnergy.WeldingSymbol

/-! A coercivity constant for the Fourier symbol depending on the two shifts.
The two unbounded tails admit direct algebraic bounds. On the remaining
compact interval the phase condition rules out zeros of the energy. -/
set_option autoImplicit false
namespace TetrationEnergy.Welding
open Real Set

private theorem energy_square {b q c : ℝ} (hb : 0 ≤ b) (hq : 0 ≤ q) (hc : c ≤ 1)
    (hs : 0 ≤ (1-b) * (1-q^2)) :
    (1+b)*(1-q)^2 ≤ 2 * energy b q c := by
  have he := mul_nonneg (show 0 ≤ 1+b by positivity)
    (mul_nonneg (show 0 ≤ 2*q by positivity) (sub_nonneg.mpr hc))
  linarith only [energy_identity b q c,hs,he]

private theorem small_q_gap {b q c r : ℝ} (hb : 0 ≤ b) (hB : b ≤ 1)
    (hq : 0 ≤ q) (hr : q ≤ r) (hr' : r < 1) (hc : c ≤ 1) :
    mass b q ≤ 4 / (1-r)^2 * energy b q c := by
  have hq' := pow_le_pow_left₀ hq (hr.trans hr'.le) 2
  rw [one_pow] at hq'
  have he := energy_square hb hq hc (mul_nonneg (sub_nonneg.mpr hB) (sub_nonneg.mpr hq'))
  rw [div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos (sub_pos.mpr hr'))]
  unfold mass
  calc
    _ ≤ (1+b)*(1+q^2)*(1-q)^2 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (sub_nonneg.mpr hr'.le) (sub_le_sub_left hr _) 2) (by positivity)
    _ = (1+q^2)*((1+b)*(1-q)^2) := by ring
    _ ≤ 2*(2 * energy b q c) := mul_le_mul (by linarith) he (by positivity) (by norm_num)
    _ = _ := by ring

private theorem energy_pos_of_nonpos {u δ s : ℝ} (hu : 0 < u) (hd : 0 < δ)
    (hph : δ^2 + u^2 ≤ 3*π/2*δ) (hcos : cos δ < exp (-u)) (hs : s ≤ 0) :
    0 < energy (exp (-2*π*s)) (exp (-u-δ*s)) (cos (u*s-δ)) := by
  have hb : 1 ≤ exp (-2*π*s) := one_le_exp_iff.mpr
    (mul_nonneg_of_nonpos_of_nonpos (by linarith [pi_pos]) hs)
  have hb' := (exp_pos (-2*π*s)).le
  have hq := exp_pos (-u-δ*s)
  rcases le_or_gt (exp (-u-δ*s)) 1 with hq' | hq'
  · have hδs : δ - u*s ≤ 3*π/2 := by
      apply (mul_le_mul_iff_right₀ hd).mp
      linarith only [hph,mul_nonpos_of_nonneg_of_nonpos hu.le (exp_le_one_iff.mp hq')]
    have hc : cos (u*s-δ) < exp (-u-δ*s) := by
      rw [← cos_neg,neg_sub]
      by_cases hπ : δ - u*s ≤ π
      · have hle := mul_nonpos_of_nonneg_of_nonpos hd.le hs
        exact (cos_le_cos_of_nonneg_of_le_pi hd.le hπ
          (by linarith only [mul_nonpos_of_nonneg_of_nonpos hu.le hs])).trans_lt
          (hcos.trans_le (exp_le_exp.mpr (by linarith only [hle])))
      exact (cos_nonpos_of_pi_div_two_le_of_le (by linarith [pi_pos]) (by linarith)).trans_lt hq
    -- For q ≤ 1, energy = 1 - q² + (1+b) q (q-c).
    have hq2 := pow_le_pow_left₀ hq.le hq' 2
    have hpos := mul_pos (mul_pos (show 0 < 1 + exp (-2*π*s) by positivity) hq)
      (sub_pos.mpr hc)
    unfold energy
    linarith only [hpos,hq2]
  have hq2 : 1 ≤ exp (-u-δ*s)^2 := by nlinarith only [hq']
  have he := energy_square hb' hq.le (cos_le_one (u*s-δ))
    (mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr hb) (sub_nonpos.mpr hq2))
  have hpos := mul_pos (show 0 < 1 + exp (-2*π*s) by positivity)
    (sq_pos_of_ne_zero (sub_ne_zero.mpr hq'.ne))
  linarith only [hpos,he]

private theorem increase_factor {m e k K : ℝ} (hm : 0 < m) (hk : 0 < k)
    (he : m ≤ k*e) (hK : k ≤ K) : m ≤ K*e :=
  he.trans (mul_le_mul_of_nonneg_right hK (pos_of_mul_pos_right (hm.trans_le he) hk.le).le)

/-- While `s ≤ 0` and `q ≤ 1`, the phase `δ - u*s` may reach `3π/2`.
Beyond `π`, cosine remains nonpositive throughout this range. -/
theorem continuous_fourier_lower_extended {u δ : ℝ} (hu : 0 < u) (hd : 0 < δ)
    (hph : δ^2 + u^2 ≤ 3*π/2*δ) (hcos : cos δ < exp (-u)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, mass (exp (-2*π*s)) (exp (-u-δ*s)) ≤
      C * energy (exp (-2*π*s)) (exp (-u-δ*s)) (cos (u*s-δ)) := by
  let M (s : ℝ) := mass (exp (-2*π*s)) (exp (-u-δ*s))
  let E (s : ℝ) := energy (exp (-2*π*s)) (exp (-u-δ*s)) (cos (u*s-δ))
  let a := -(u+1)/δ
  have ha : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hd.le
  have hp (s : ℝ) (hs : s ∈ Icc a 0) : 0 < E s :=
    energy_pos_of_nonpos hu hd hph hcos hs.2
  have hM : Continuous M := by unfold M mass; fun_prop
  have hE : Continuous E := by unfold E energy; fun_prop
  have hC : ContinuousOn (fun s => M s / E s) (Icc a 0) :=
    hM.continuousOn.div hE.continuousOn (fun s hs => (hp s hs).ne')
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr ha) hC
  have hr := exp_lt_one_iff.mpr (neg_lt_zero.mpr hu)
  let k := 4 / (1-exp (-u))^2
  have hk : 0 < k := div_pos (by norm_num) (sq_pos_of_pos (sub_pos.mpr hr))
  refine ⟨max 50 (max k (M x / E x)),lt_of_lt_of_le (by norm_num) (le_max_left _ _),?_⟩
  intro s
  have hm : 0 < M s := by unfold M mass; positivity
  have hc := cos_le_one (u*s-δ)
  by_cases hs : 0 ≤ s
  · have hb := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (show -2*π ≤ 0 by linarith [pi_pos]) hs)
    have hq := exp_le_exp.mpr (sub_le_self (-u) (mul_nonneg hd.le hs))
    exact increase_factor hm hk
      (small_q_gap (exp_pos _).le hb (exp_pos _).le hq hr hc)
      ((le_max_left _ _).trans (le_max_right _ _))
  have hs' := le_of_not_ge hs
  by_cases hi : a ≤ s
  · have hmem : s ∈ Icc a 0 := ⟨hi,hs'⟩
    exact (div_le_iff₀ (hp s hmem)).mp
      ((hx hmem).trans ((le_max_right _ _).trans (le_max_right _ _)))
  have hb := one_le_exp_iff.mpr (mul_nonneg_of_nonpos_of_nonpos
    (show -2*π ≤ 0 by linarith [pi_pos]) hs')
  have hq : 2 ≤ exp (-u-δ*s) :=
    (show 2 ≤ -u-δ*s + 1 by
      linarith only [(le_div_iff₀ hd).mp (le_of_not_ge hi)]).trans (add_one_le_exp _)
  exact increase_factor hm (by norm_num) (large_q hb hq hc) (le_max_left _ _)

/-- The mass is bounded by one constant times the energy at all real frequencies. -/
theorem continuous_fourier_lower {u δ : ℝ} (hu : 0 < u) (hd : 0 < δ)
    (hph : δ^2 + u^2 ≤ π*δ) (hcos : cos δ < exp (-u)) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℝ, mass (exp (-2*π*s)) (exp (-u-δ*s)) ≤
      C * energy (exp (-2*π*s)) (exp (-u-δ*s)) (cos (u*s-δ)) :=
  continuous_fourier_lower_extended hu hd (hph.trans
    (mul_le_mul_of_nonneg_right (by linarith [pi_pos]) hd.le)) hcos

end TetrationEnergy.Welding
