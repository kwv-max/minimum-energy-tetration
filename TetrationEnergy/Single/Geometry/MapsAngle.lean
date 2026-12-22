import TetrationEnergy.Single.Geometry.MapsSector

/-!
# An angle estimate on the lower side of the first chart

Write w = L J₀(z) and a = Lm − Re w. On −2.43 ≤ Im z ≤ 0 the
radius decreases, a ≥ 0, and the change of argument above θ is at
most 1.25a. Both statements follow from the rational formula for J₀.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Real Fixed
open Complex (I)
open scoped ComplexConjugate
variable {L s : ℝ} {z : ℂ}

private theorem angle_trig (hs : s ∈ Icc (-2.43) 0) :
    sin s ≤ 0 ∧ 1.25*sin s ≤ cos s := by
  have hπ := Box.pi.lo
  have hn : -s ∈ Icc 0 π := ⟨by linarith [hs.2],by linarith [hs.1]⟩
  have h := sin_nonneg_of_mem_Icc hn
  rw [sin_neg] at h
  refine ⟨by linarith, ?_⟩
  by_cases hp : -s ≤ π/2
  · have hc := cos_nonneg_of_mem_Icc (show s ∈ Icc (-(π/2)) (π/2) from
      ⟨by linarith,by linarith [hs.2]⟩)
    linarith
  have h₁ : sin 0.70 ≤ sin (π - (-s)) :=
    sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith [hs.1])
  rw [sin_pi_sub, sin_neg] at h₁
  have h₂ : 0.64 ≤ -sin s := by
    linarith [sin_ge_sub_cube (show (0:ℝ) ≤ 0.70 by norm_num)]
  have h₃ := pow_le_pow_left₀ (show (0:ℝ) ≤ 0.64 by norm_num) h₂ 2
  nlinarith only [sin_sq_add_cos_sq s,h₂,h₃,sq_nonneg (cos s+0.8)]

private theorem phase_re (hc : Certificate L) (hn : 1 + Complex.exp z ≠ 0) :
    Complex.normSq (1 + Complex.exp z) * ((L:ℂ)*J₀ L z).re =
      Complex.normSq (1 + Complex.exp z) * (L*m L) + 2*θ L*(Complex.exp z).im := by
  have h := (Complex.normSq_pos.mpr hn).ne'
  rw [coordinate_eq L hn, ← hc.root.theta_eq]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.div_re]
  field_simp
  simp only [Complex.normSq_apply,P, Complex.add_re, Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

private theorem phase_im (hc : Certificate L) (hn : 1 + Complex.exp z ≠ 0) :
    Complex.normSq (1 + Complex.exp z) * ((L:ℂ)*J₀ L z).im =
      θ L * (1 - Complex.normSq (Complex.exp z)) := by
  have h := (Complex.normSq_pos.mpr hn).ne'
  rw [coordinate_eq L hn, ← hc.root.theta_eq]
  simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
    Complex.div_im]
  field_simp
  simp only [Complex.normSq_apply,P, Complex.add_re, Complex.add_im,
    Complex.one_re,Complex.one_im,Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
  ring

theorem phase_bound (hc : Certificate L) (hs : z.im ∈ Icc (-2.43) 0)
    (hn : 1 + Complex.exp z ≠ 0) :
    0 ≤ L*m L - ((L:ℂ)*J₀ L z).re ∧
    |((L:ℂ)*J₀ L z).im| ≤ θ L + 1.25*(L*m L - ((L:ℂ)*J₀ L z).re) := by
  have hv : 0 < Complex.normSq (1 + Complex.exp z) := Complex.normSq_pos.mpr hn
  have hr := phase_re hc hn
  have hi := phase_im hc hn
  obtain ⟨h₁,h₂⟩ := angle_trig hs
  have hb : (Complex.exp z).im ≤ 0 := by
    rw [Complex.exp_im]
    exact mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le h₁
  have ht : 1.25 * (Complex.exp z).im ≤ (Complex.exp z).re := by
    rw [Complex.exp_re, Complex.exp_im, mul_left_comm]
    exact mul_le_mul_of_nonneg_left h₂ (exp_pos _).le
  have hD : 1 + Complex.normSq (Complex.exp z) + 2 * (1.25 * (Complex.exp z).im) ≤
      Complex.normSq (1 + Complex.exp z) := by
    rw [Complex.normSq_add, map_one, one_mul, Complex.conj_re]
    linarith only [ht]
  have hθ := hc.root.angle.1.le
  constructor
  · apply nonneg_of_mul_nonneg_right _ hv
    linarith only [hr, mul_nonpos_of_nonneg_of_nonpos hθ hb]
  rw [abs_le]
  have h := mul_le_mul_of_nonneg_left hD hθ
  constructor <;> apply le_of_mul_le_mul_left _ hv <;>
    linarith only [hr, hi, h, hθ, mul_nonneg hθ (Complex.normSq_nonneg (Complex.exp z))]

end TetrationEnergy.Single.Maps
