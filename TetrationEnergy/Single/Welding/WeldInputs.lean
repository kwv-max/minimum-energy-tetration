import TetrationEnergy.Single.Welding.WeldSharp

/-! Base-specific bounds used to refine the strip estimates. -/
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Set Real

structure Inputs (L lo hi α j d : ℝ) : Prop where
  cert : Certificate L
  height : h₀ L ∈ Icc lo hi
  angle : (β L).arg ≤ α
  jump : J L 0 ≤ j
  slope : ∀ r, |Jprime L r| ≤ d

variable {L lo hi m M : ℝ}

private theorem h_bounds (h : Certificate L) (hb : Box (Complex.normSq (β L)) m M)
    (hl : exp (2*lo) ≤ 1/M) (hu : 1/m ≤ exp (2*hi)) : h₀ L ∈ Icc lo hi := by
  have he : exp (2*h₀ L) = 1/Complex.normSq (β L) := by
    rw [h₀,mul_neg,exp_neg,two_mul,exp_add,← sq,exp_log (norm_pos_iff.mpr h.beta_ne),
      Complex.sq_norm,one_div]
  have ht := (exp_le_exp.mp ((hl.trans (one_div_le_one_div_of_le hb.positive hb.hi)).trans_eq
    he.symm))
  have hs := exp_le_exp.mp (he.le.trans ((one_div_le_one_div_of_le hb.pos hb.lo).trans hu))
  exact ⟨by linarith only [ht],by linarith only [hs]⟩

private theorem jump_upper (h : Certificate L) (hm : 0 < m) (hl : m ≤ gmin L)
    (ht : 1/m ≤ exp hi) : J L 0 ≤ hi := by
  rw [h.J_eq,h.g_deriv_zero,← exp_le_exp,exp_neg,exp_log (hm.trans_le hl),← one_div]
  exact (one_div_le_one_div_of_le hm hl).trans ht

private theorem angle_upper {z : ℂ} (hr : 0 < z.re) (hi : 0 < z.im) :
    z.arg ≤ z.im/z.re := by
  have ht := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr)
  have hp := Complex.arg_nonneg_iff.mpr hi.le
  rw [← Complex.tan_arg]
  exact Real.le_tan hp ht

theorem inputs_two : Inputs (log 2) 0.189069 0.189072 0.0395 0.1058 0.043 := by
  refine ⟨two,h_bounds two two_norm ?_ ?_,?_,?_,fun x => (Jprime_two_sharp x).le⟩
  · apply exp_upper <;> norm_num [ePoly]
  · apply exp_lower <;> norm_num [ePoly]
  · refine (angle_upper two_beta_re.positive two_beta_im.positive).trans ?_
    rw [div_le_iff₀ two_beta_re.positive]
    linarith only [two_beta_re.lo,two_beta_im.hi]
  · refine jump_upper two (m := 0.89961) (by norm_num) ?_ ?_
    · rw [gmin_eq two.root]
      refine le_trans ?_
        (((two_bracket.theta.div Box.two).mul (Box.one.add two_bracket.cosine)).div
          two_bracket.sine).lo
      norm_num
    · apply exp_lower <;> norm_num [ePoly]

theorem inputs_e : Inputs 1 0.23724 0.23725 0.0644 0.1669 0.07145 := by
  refine ⟨e,h_bounds e e_norm ?_ ?_,?_,?_,fun x => (Jprime_e_sharp x).le⟩
  · apply exp_upper <;> norm_num [ePoly]
  · apply exp_lower <;> norm_num [ePoly]
  · refine (angle_upper e_beta_re.positive e_beta_im.positive).trans ?_
    rw [div_le_iff₀ e_beta_re.positive]
    linarith only [e_beta_re.lo,e_beta_im.hi]
  · refine jump_upper e (m := 0.8463) (by norm_num) ?_ ?_
    · rw [gmin_eq e.root]
      refine le_trans ?_
        (((e_bracket.theta.div Box.two).mul (Box.one.add e_bracket.cosine)).div
          e_bracket.sine).lo
      norm_num
    · apply exp_lower <;> norm_num [ePoly]

end TetrationEnergy.Single.Fixed
