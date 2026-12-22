import TetrationEnergy.Single.Fixed.FixedSeam

/-! The logarithmic coordinate of the upper fixed point and its conjugate.
The seam identity uses paired complex exponentials, so it needs only the
real sine ratio and no complex logarithm branch. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Real
open Complex (I)
open scoped ComplexConjugate

def J₀ (L : ℝ) (σ : ℂ) : ℂ :=
  (m L : ℂ) - I * (Y L : ℂ) * Complex.tanh (σ/2)

theorem P_eq (L : ℝ) : P L = (m L : ℂ) + I * (Y L : ℂ) := by
  apply Complex.ext <;> simp [P]

theorem conjP_eq (L : ℝ) : conj (P L) = (m L : ℂ) - I * (Y L : ℂ) := by
  simp [P_eq, sub_eq_add_neg]

private theorem tanh_half (σ : ℂ) :
    Complex.tanh (σ/2) = (Complex.exp σ-1) / (1+Complex.exp σ) := by
  rw [Complex.tanh_eq_sinh_div_cosh, Complex.sinh, Complex.cosh,
    div_div_div_cancel_right₀ two_ne_zero,
    ← mul_div_mul_left _ _ (Complex.exp_ne_zero (σ/2)), mul_sub, mul_add,
    ← Complex.exp_add, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero,
    add_halves, add_comm (Complex.exp σ)]

theorem coordinate_eq (L : ℝ) {σ : ℂ} (hs : 1 + Complex.exp σ ≠ 0) :
    J₀ L σ = (P L + conj (P L)*Complex.exp σ) / (1 + Complex.exp σ) := by
  rw [J₀, tanh_half, conjP_eq, P_eq]
  field_simp
  ring

theorem coordinate_real (L x : ℝ) :
    J₀ L x = (m L : ℂ) + I * (Y L : ℂ) * (1-2*(p x : ℂ)) := by
  rw [J₀,tanh_half,p,← Complex.ofReal_exp]
  rw [Complex.ofReal_div,Complex.ofReal_add,Complex.ofReal_one]
  have h : (1:ℂ) + (exp x : ℂ) ≠ 0 := by
    exact_mod_cast (show (1:ℝ) + exp x ≠ 0 by positivity)
  field_simp
  ring

private def phase (x : ℝ) : ℂ := Complex.exp ((x : ℂ)*I)

private theorem phase_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  rw [phase,phase,phase,Complex.ofReal_add, add_mul, Complex.exp_add]

private theorem phase_diff (s t : ℝ) :
    phase (s+t) - phase (s-t) = 2*I*phase s*(sin t : ℂ) := by
  rw [sub_eq_add_neg s t,phase_add,phase_add,← mul_sub]
  have he : phase t - phase (-t) = 2*I*(sin t : ℂ) := by
    rw [phase,phase,Complex.exp_ofReal_mul_I t,Complex.exp_ofReal_mul_I (-t),
      sin_neg, cos_neg, Complex.ofReal_neg]
    ring
  rw [he]
  ring

namespace Certificate
variable {L : ℝ}

theorem cross_ratio (h : Certificate L) {σ : ℂ} (hs : 1 + Complex.exp σ ≠ 0) :
    (P L - J₀ L σ)/(J₀ L σ - conj (P L)) = Complex.exp σ := by
  have hd : P L - conj (P L) ≠ 0 := by
    intro he
    have hi := congrArg Complex.im he
    simp [P] at hi
    linarith [h.Y_range.1]
  have he : J₀ L σ - conj (P L) = (P L - conj (P L))/(1 + Complex.exp σ) := by
    rw [coordinate_eq _ hs]
    field_simp
    ring
  rw [div_eq_iff (he.symm ▸ div_ne_zero hd hs : J₀ L σ - conj (P L) ≠ 0),
    coordinate_eq _ hs]
  field_simp
  ring

private theorem polar (h : Certificate L) :
    P L = (exp (L*m L) : ℂ) * phase (θ L) := by
  have he : (L : ℂ)*P L = (↑(L*m L) : ℂ) + (θ L : ℂ)*I := by
    rw [P_eq,← h.root.theta_eq]
    push_cast
    ring
  exact h.root.fixed.symm.trans (by rw [he,Complex.exp_add,← Complex.ofReal_exp]; rfl)

private theorem polar_conj (h : Certificate L) :
    conj (P L) = (exp (L*m L) : ℂ) * phase (-θ L) := by
  rw [h.polar, map_mul,Complex.conj_ofReal,phase,phase,← Complex.exp_conj]
  simp

theorem maps_zero (h : Certificate L) : J₀ L ((↑(π + 2*θ L) : ℂ)*I) = 0 := by
  have hp : phase π = -1 := Complex.exp_pi_mul_I
  have he : Complex.exp ((↑(π + 2*θ L) : ℂ)*I) = -phase (2*θ L) := by
    change phase (π + 2*θ L) = _
    rw [phase_add,hp,neg_one_mul]
  have hn : 1+Complex.exp ((↑(π + 2*θ L) : ℂ)*I) ≠ 0 := by
    rw [he,← sub_eq_add_neg, sub_ne_zero]
    intro hh
    have hi := congrArg Complex.im hh
    simp only [phase,Complex.one_im,Complex.exp_ofReal_mul_I_im] at hi
    exact (sin_pos_of_pos_of_lt_pi (by linarith [h.theta_mem.1])
      (by linarith [h.theta_mem.2]) : 0 < sin (2*θ L)).ne hi
  rw [coordinate_eq _ hn,he,h.polar_conj,h.polar,mul_neg, mul_assoc,
    ← phase_add,show -θ L + 2*θ L = θ L by ring, add_neg_cancel,zero_div]

private theorem arc (h : Certificate L) (x : ℝ) :
    Complex.exp ((L : ℂ)*J₀ L x) = (exp (L*m L) : ℂ)*phase (b L x - a L x) := by
  rw [phase,Complex.ofReal_exp,← Complex.exp_add,coordinate_real]
  congr 1
  unfold a b
  rw [← h.root.theta_eq]
  push_cast
  ring

/-- The vertical line segment in the straight coordinate maps to the
line of height θ. This identity is valid for every real abscissa. -/
theorem seam_identity (h : Certificate L) (x : ℝ) :
    Complex.exp ((L : ℂ)*J₀ L x) = J₀ L ((g L x : ℂ) + (θ L : ℂ)*I) := by
  have ha := h.a_sin x
  have hb := h.b_sin x
  have he : Complex.exp ((g L x : ℂ) + (θ L : ℂ)*I) =
      ((sin (a L x) : ℂ) / (sin (b L x) : ℂ))*phase (θ L) := by
    rw [Complex.exp_add,← Complex.ofReal_exp,g,exp_log (div_pos ha hb),Complex.ofReal_div]
    rfl
  have hn : 1+Complex.exp ((g L x : ℂ) + (θ L : ℂ)*I) ≠ 0 := by
    intro hz
    have hi := congrArg Complex.im hz
    simp [Complex.exp_im] at hi
    exact h.root.sine.ne' hi
  have hl : phase (θ L) - phase (b L x - a L x) =
      2*I*phase (b L x)*(sin (a L x) : ℂ) := by
    rw [← phase_diff, add_comm (b L x),a_add_b]
  have hr : phase (b L x - a L x) - phase (-θ L) =
      2*I*phase (-a L x)*(sin (b L x) : ℂ) := by
    rw [← phase_diff,← a_add_b L x]
    ring_nf
  have hh : phase (-a L x)*phase (θ L) = phase (b L x) := by
    rw [← phase_add,← a_add_b L x,neg_add_cancel_left]
  rw [coordinate_eq _ hn, eq_div_iff hn,h.arc,he,h.polar_conj,h.polar]
  have hk : (sin (b L x) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hb.ne'
  have hid : (phase (b L x - a L x) - phase (-θ L)) *
      ((sin (a L x) : ℂ)/(sin (b L x) : ℂ)*phase (θ L)) =
      phase (θ L) - phase (b L x - a L x) := by
    rw [hr,hl,← hh]
    field_simp
  linear_combination (exp (L*m L) : ℂ) * hid

end Certificate
end TetrationEnergy.Single.Fixed
