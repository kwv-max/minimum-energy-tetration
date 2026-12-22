import TetrationEnergy.Single.Fixed.FixedPolynomial

/-! Calibration at +1 and validated coefficient budgets for the two
degree-31 approximants in the welding geometry. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real
open Complex (I)
open scoped ComplexConjugate

def C₀ (L : ℝ) (l : Pairs) : ℝ := h₀ L - (Pairs.realSum l : ℝ)/10^11

def C₁ (L : ℝ) (l : Pairs) : ℝ := (β L).arg - (Pairs.imagSum l : ℝ)/10^11

def S (L : ℝ) (l : Pairs) : ℝ := C₁ L l + (Pairs.mass l : ℝ)/10^11

def M (L : ℝ) (l : Pairs) : ℝ := C₁ L l + (Pairs.weight l : ℝ)/10^11

def B (L : ℝ) (l : Pairs) (z : ℂ) : ℂ :=
  (C₀ L l : ℂ) + (C₁ L l : ℂ)*I*z + Pairs.poly l z / 10^11

theorem Certificate.B_one {L : ℝ} (h : Certificate L) (l : Pairs) :
    B L l 1 = -Complex.log (conj (β L)) := by
  have ha : (β L).arg < π := Complex.arg_lt_pi_iff.mpr (Or.inl
    (le_trans (by norm_num) h.d.1.le))
  have he : -Complex.log (conj (β L)) = (h₀ L : ℂ) + ((β L).arg : ℂ)*I := by
    apply Complex.ext
    · simp [Complex.log_re,h₀]
    · simp [Complex.log_im,Complex.arg_conj,ha.ne]
  rw [he,B,C₀,C₁,Pairs.at_one]
  push_cast
  ring

private theorem arg_bounds {z : ℂ} (hr : 0 < z.re) (hi : 0 < z.im) :
    z.im / ‖z‖ ≤ z.arg ∧ z.arg < z.im / z.re := by
  have ha := Complex.arg_nonneg_iff.mpr hi.le
  have hb := Complex.arg_lt_pi_div_two_iff.mpr (Or.inl hr)
  have hc : 0 < z.arg := by
    refine lt_of_le_of_ne ha ?_
    intro he
    have ht := Complex.norm_mul_sin_arg z
    rw [← he,sin_zero,mul_zero] at ht
    exact hi.ne ht
  rw [← Complex.sin_arg, ← Complex.tan_arg]
  exact ⟨sin_le ha,lt_tan hc hb⟩

private theorem two_arg : 0.039 < (β (log 2)).arg ∧ (β (log 2)).arg < 0.0395 := by
  have ha := arg_bounds two_beta_re.positive two_beta_im.positive
  have hn : ‖β (log 2)‖ < 0.83 := by
    apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [Complex.sq_norm]
    exact two_norm.hi.trans_lt (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ ha.1,ha.2.trans ?_⟩
  · rw [lt_div_iff₀ (norm_pos_iff.mpr two.beta_ne)]
    linarith only [two_beta_im.lo,hn]
  · rw [div_lt_iff₀ two_beta_re.positive]
    linarith only [two_beta_im.hi,two_beta_re.lo]

private theorem e_norm_upper : ‖β 1‖ < 0.79 := by
  apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
  rw [Complex.sq_norm]
  exact e_norm.hi.trans_lt (by norm_num)

private theorem e_arg : 0.064 < (β 1).arg ∧ (β 1).arg < 0.0644 := by
  have ha := arg_bounds e_beta_re.positive e_beta_im.positive
  refine ⟨lt_of_lt_of_le ?_ ha.1,ha.2.trans ?_⟩
  · rw [lt_div_iff₀ (norm_pos_iff.mpr e.beta_ne)]
    linarith only [e_beta_im.lo,e_norm_upper]
  · rw [div_lt_iff₀ e_beta_re.positive]
    linarith only [e_beta_im.hi,e_beta_re.lo]

private theorem e_h₀ : 0.23 < h₀ 1 := by
  have he : exp 0.23 ≤ 1.26 := exp_upper (by norm_num) (by norm_num) (by norm_num [ePoly])
  rw [h₀,lt_neg,log_lt_iff_lt_exp (norm_pos_iff.mpr e.beta_ne),exp_neg,← one_div,
    lt_div_iff₀ (exp_pos _)]
  exact (mul_le_mul e_norm_upper.le he (exp_pos _).le (by norm_num)).trans_lt (by norm_num)

structure Fit (L : ℝ) (l : Pairs) (r A : ℝ) : Prop where
  certificate : Certificate L
  pos : 0 < C₁ L l
  derivative : M L l < 0.16
  dominant : M L l < 2*C₁ L l
  margin : 0.007 < C₁ L l/2 - (Pairs.mass l : ℝ)/10^11
  spread : S L l + 0.002 < r
  lower : 0.119 < C₀ L l - r
  upper : C₀ L l + r < 0.34
  angle : r ≤ 0.095
  slope : r < A * 0.995
  slope_pos : 0 < A

theorem fitTwo : Fit (log 2) dataTwo 0.061 0.062 := by
  obtain ⟨_,hr,hi,hs,hm⟩ := dataTwo_totals
  refine ⟨two,?_,?_,?_,?_,?_,?_,?_,by norm_num,by norm_num,by norm_num⟩
  all_goals
    norm_num [M,S,C₀,C₁,hr,hi,hs,hm]
    linarith only [two_arg.1,two_arg.2,two.height_constant.1,two.height_constant.2]

theorem fitE : Fit 1 dataE 0.095 0.097 := by
  obtain ⟨_,hr,hi,hs,hm⟩ := dataE_totals
  refine ⟨e,?_,?_,?_,?_,?_,?_,?_,by norm_num,by norm_num,by norm_num⟩
  all_goals
    norm_num [M,S,C₀,C₁,hr,hi,hs,hm]
    linarith only [e_arg.1,e_arg.2,e_h₀,e.height_constant.2]

end TetrationEnergy.Single.Fixed
