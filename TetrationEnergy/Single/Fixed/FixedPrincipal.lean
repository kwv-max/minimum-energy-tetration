import TetrationEnergy.Single.Fixed.FixedBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! Existence and uniqueness of the upper principal fixed point.
The admissible argument is in (0, π).  We prove strict increase on that
whole interval before using the endpoint certificates. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real Set
open Complex (I)

def equation (t : ℝ) : ℝ := log (t / sin t) - t * cos t / sin t

theorem equation_deriv {t : ℝ} (h : t ∈ Ioo 0 π) :
    HasDerivAt equation (((1 - t*cos t/sin t)^2 + t^2)/t) t := by
  have ht := h.1
  have hs := sin_pos_of_pos_of_lt_pi ht h.2
  have hd := (((hasDerivAt_id' t).fun_div (hasDerivAt_sin t) hs.ne').log
    (div_pos ht hs).ne').fun_sub
    (((hasDerivAt_id' t).fun_mul (hasDerivAt_cos t)).fun_div (hasDerivAt_sin t) hs.ne')
  refine hd.congr_deriv ?_
  field_simp
  ring

theorem equation_strict : StrictMonoOn equation (Ioo 0 π) := by
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
  · exact fun t ht => (equation_deriv ht).continuousAt.continuousWithinAt
  · intro t ht
    have h := interior_subset ht
    rw [(equation_deriv h).deriv]
    exact div_pos (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos h.1 2)) h.1

structure Root (L t : ℝ) : Prop where
  Lpos : 0 < L
  angle : t ∈ Ioo 0 π
  zero : residual L t = 0

namespace Root
variable {L t x : ℝ}

theorem sine (r : Root L t) : 0 < sin t := sin_pos_of_pos_of_lt_pi r.angle.1 r.angle.2

theorem eq_log (r : Root L t) : equation t = log L := by
  have he : t / sin t = L * exp (t * cos t / sin t) :=
    (div_eq_iff r.sine.ne').mpr (sub_eq_zero.mp r.zero).symm
  rw [equation, he, log_mul r.Lpos.ne' (exp_pos _).ne', log_exp, add_sub_cancel_right]

theorem unique (r : Root L t) (s : Root L x) : t = x :=
  equation_strict.injOn r.angle s.angle (r.eq_log.trans s.eq_log.symm)

end Root

/-- The canonical argument. Its specification applies whenever a root exists. -/
def θ (L : ℝ) : ℝ := Classical.epsilon (Root L)

theorem Root.canonical {L t : ℝ} (r : Root L t) : Root L (θ L) :=
  Classical.epsilon_spec (show ∃ x, Root L x from ⟨t,r⟩)

def Y (L : ℝ) : ℝ := θ L / L

def m (L : ℝ) : ℝ := Y L * cos (θ L) / sin (θ L)

def P (L : ℝ) : ℂ := ⟨m L, Y L⟩

def ℓ (L : ℝ) : ℝ := log (θ L / sin (θ L))

def Λ (L : ℝ) : ℂ := ⟨ℓ L, θ L⟩

def D (L : ℝ) : ℝ := 2*π - θ L

def β (L : ℝ) : ℂ := 1 - Λ L / ((2*π : ℂ)*I)

def u (L : ℝ) : ℝ := (Λ L / β L).re

def δ (L : ℝ) : ℝ := (Λ L / β L).im

def ν (L : ℝ) : ℝ := 2*π*θ L / Complex.normSq (Λ L)

structure Bracket (L a b sl sh cl ch : ℝ) : Prop where
  root : Root L (θ L)
  theta : Box (θ L) a b
  sine : Box (sin (θ L)) sl sh
  cosine : Box (cos (θ L)) cl ch

theorem bracket {L a b sl sa sb sh cl ca cb ch : ℝ}
    (left : End a sl sa ca ch) (right : End b sb sh cl cb)
    (hL : 0 < L) (hab : a ≤ b)
    (signs : 0 < residual L a ∧ residual L b < 0) :
    Bracket L a b sl sh cl ch := by
  have hπ : b < π/2 := by linarith only [right.top, pi_gt_three]
  have ha : 0 < a := left.pos
  have hp : ∀ x ∈ Icc a b, 0 < sin x := by
    intro x hx
    exact sin_pos_of_pos_of_lt_pi (ha.trans_le hx.1) (by linarith [hx.2, pi_pos])
  have hc : ContinuousOn (residual L) (Icc a b) := by
    unfold residual
    fun_prop (disch := exact fun x hx => (hp x hx).ne')
  obtain ⟨t,ht,hz⟩ := intermediate_value_Icc' hab hc
    (show (0:ℝ) ∈ Icc (residual L b) (residual L a) from ⟨signs.2.le, signs.1.le⟩)
  have r : Root L t := ⟨hL, ⟨ha.trans_le ht.1, by linarith [ht.2, pi_pos]⟩,hz⟩
  rw [r.unique r.canonical] at ht
  have ht' := ha.trans_le ht.1
  have hh := ht.2.trans hπ.le
  refine ⟨r.canonical, ⟨ha,ht.1,ht.2⟩,
    ⟨left.sine.pos, left.sine.lo.trans ?_, le_trans ?_ right.sine.hi⟩,
    ⟨right.cosine.pos, right.cosine.lo.trans ?_, le_trans ?_ left.cosine.hi⟩⟩
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hh ht.1
  · exact sin_le_sin_of_le_of_le_pi_div_two (by linarith [pi_pos]) hπ.le ht.2
  · exact cos_le_cos_of_nonneg_of_le_pi ht'.le (by linarith [pi_pos]) ht.2
  · exact cos_le_cos_of_nonneg_of_le_pi ha.le (by linarith [pi_pos]) ht.1

theorem two_bracket : Bracket (log 2) 1.086461156 1.086461159 0.88498470247
    0.88498470394 0.46562009603 0.46562009875 :=
  bracket two_left two_right Box.logTwo.positive (by norm_num) two_signs

theorem e_bracket : Bracket 1 1.337235700 1.337235703 0.97284848171
    0.97284848248 0.23144293076 0.23144293374 :=
  bracket e_left e_right zero_lt_one (by norm_num) e_signs

namespace Root
variable {L : ℝ}

theorem theta_eq (r : Root L (θ L)) : L * Y L = θ L :=
  mul_div_cancel₀ _ r.Lpos.ne'

theorem m_eq (r : Root L (θ L)) : L * m L = θ L * cos (θ L) / sin (θ L) := by
  rw [m, ← mul_div_assoc, ← mul_assoc, r.theta_eq]

theorem ell_eq (r : Root L (θ L)) : ℓ L = log L + L*m L := by
  rw [ℓ, r.m_eq]
  exact sub_eq_iff_eq_add.mp r.eq_log

theorem m_formula (r : Root L (θ L)) : m L = (ℓ L - log L) / L := by
  rw [r.ell_eq, add_sub_cancel_left, mul_div_cancel_left₀ _ r.Lpos.ne']

theorem fixed (r : Root L (θ L)) : Complex.exp ((L : ℂ) * P L) = P L := by
  have him : exp (L*m L) * sin (θ L) = Y L := by
    apply mul_left_cancel₀ r.Lpos.ne'
    rw [r.m_eq, r.theta_eq, ← mul_assoc]
    exact sub_eq_zero.mp r.zero
  have hre : exp (L*m L) * cos (θ L) = m L := by
    conv => rhs; rw [m, ← him]
    field_simp [r.sine.ne']
  apply Complex.ext
  · simpa [Complex.exp_re, P, Complex.mul_re, Complex.mul_im, r.theta_eq] using hre
  · simpa [Complex.exp_im, P, Complex.mul_re, Complex.mul_im, r.theta_eq] using him

/-- No other upper fixed point has argument in the principal strip. -/
theorem principal_unique (r : Root L (θ L)) {z : ℂ}
    (hf : Complex.exp ((L : ℂ)*z) = z) (hy : 0 < z.im) (ht : L*z.im < π) :
    z = P L := by
  have hre := congrArg Complex.re hf
  have him := congrArg Complex.im hf
  simp [Complex.exp_re, Complex.exp_im, Complex.mul_re, Complex.mul_im] at hre him
  have hp := mul_pos r.Lpos hy
  have hs := sin_pos_of_pos_of_lt_pi hp ht
  have hq : L*z.im*cos (L*z.im)/sin (L*z.im) = L*z.re := by
    rw [div_eq_iff hs.ne']
    calc
      _ = L*(exp (L*z.re)*sin (L*z.im))*cos (L*z.im) := by rw [him]
      _ = L*(exp (L*z.re)*cos (L*z.im))*sin (L*z.im) := by ring
      _ = _ := by rw [hre]
  have hz : Root L (L*z.im) := by
    refine ⟨r.Lpos, ⟨hp,ht⟩, ?_⟩
    rw [residual, hq, mul_assoc, him, sub_self]
  have hθ := hz.unique r
  apply Complex.ext
  · change z.re = m L
    apply mul_left_cancel₀ r.Lpos.ne'
    rw [r.m_eq, ← hθ, hq]
  · change z.im = Y L
    apply mul_left_cancel₀ r.Lpos.ne'
    rw [r.theta_eq, hθ]

theorem log_point (r : Root L (θ L)) : Complex.log (P L) = (L : ℂ)*P L := by
  have h : ((L : ℂ)*P L).im = θ L := by simp [P, Complex.mul_im, r.theta_eq]
  exact (congrArg Complex.log r.fixed).symm.trans
    (Complex.log_exp (by rw [h]; linarith [r.angle.1, pi_pos]) (h.le.trans r.angle.2.le))

theorem exp_lambda (r : Root L (θ L)) : Complex.exp (Λ L) = (L : ℂ)*P L := by
  have h : Λ L = (log L : ℂ) + (L : ℂ)*P L := by
    apply Complex.ext <;> simp [Λ, P, Complex.mul_re, Complex.mul_im, r.theta_eq, r.ell_eq]
  rw [h, Complex.exp_add, ← Complex.ofReal_exp, exp_log r.Lpos, r.fixed]

theorem log_multiplier (r : Root L (θ L)) : Complex.log ((L : ℂ)*P L) = Λ L := by
  rw [← r.exp_lambda]
  exact Complex.log_exp (show -π < θ L by linarith [r.angle.1, pi_pos]) r.angle.2.le

theorem period (r : Root L (θ L)) :
    Complex.exp ((2*π : ℂ)*I*β L) * ((L : ℂ)*P L) = 1 := by
  have hp : (2*π : ℂ)*I ≠ 0 := by
    exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr pi_pos.ne'))
      Complex.I_ne_zero
  rw [← r.exp_lambda, ← Complex.exp_add, β, mul_sub, mul_one,
    mul_div_cancel₀ _ hp, sub_add_cancel, Complex.exp_two_pi_mul_I]

end Root
end TetrationEnergy.Single.Fixed
