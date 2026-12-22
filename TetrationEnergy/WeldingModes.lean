import TetrationEnergy.WeldingSymbol

/-! A quantitative four-component inequality, including both shift errors. -/
set_option autoImplicit false
namespace TetrationEnergy.Welding

open Complex (normSq)
open Real

def cross (x y : ℂ) : ℝ := x.re * y.re + x.im * y.im

def traceMass (l b c r : ℂ) : ℝ := normSq l + normSq b + normSq c + normSq r

def traceEnergy (l b c r : ℂ) : ℝ := normSq l + normSq r - cross l b - cross r c

private theorem real_pair (x y a b : ℝ) :
    100 * (x^2-x*y) ≤ 100 * (a^2-a*b) + x^2 + y^2 +
       18000 * ((a-x)^2 + (b-y)^2) := by
  linarith only [
    sq_nonneg (x+100*(a-x)-50*(b-y)), sq_nonneg (y-50*(a-x)),
    sq_nonneg ((a-x)+(b-y)), sq_nonneg (a-x), sq_nonneg (b-y)]

private theorem pair (x y a b : ℂ) :
    100 * (normSq x - cross x y) ≤ 100 * (normSq a - cross a b) +
      normSq x + normSq y + 18000 * (normSq (a-x) + normSq (b-y)) := by
  simp only [cross, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith only [real_pair x.re y.re a.re b.re, real_pair x.im y.im a.im b.im]

private theorem sq_add (x y : ℂ) :
    normSq x ≤ 2 * normSq y + 2 * normSq (x-y) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  linarith only [sq_nonneg (x.re-2*y.re),sq_nonneg (x.im-2*y.im)]

theorem perturb {L B C R : ℂ}
    (good : traceMass L B C R ≤ 50 * traceEnergy L B C R) (l b c r : ℂ) :
    traceMass l b c r ≤ 200 * traceEnergy l b c r +
      36002 * traceMass (l-L) (b-B) (c-C) (r-R) := by
  unfold traceMass traceEnergy at *
  linarith only [good, pair L B l b, pair R C r c, sq_add l L, sq_add b B, sq_add c C, sq_add r R]

noncomputable def shift (u δ s : ℝ) : ℂ :=
  ⟨exp (-u-δ*s) * cos (u*s-δ), exp (-u-δ*s) * sin (u*s-δ)⟩

private theorem shift_sq (u δ s : ℝ) :
    normSq (shift u δ s) = exp (-u-δ*s)^2 := by
  simp only [Complex.normSq_apply,shift]
  linarith only [congrArg (fun a : ℝ => exp (-u-δ*s)^2*a) (sin_sq_add_cos_sq (u*s-δ))]

private theorem cross_mul (Q z : ℂ) :
    cross z (Q*z) = Q.re * normSq z := by
  simp only [cross, Complex.normSq_apply,Complex.mul_re,Complex.mul_im]
  ring

private theorem cross_rev (t : ℝ) (Q z : ℂ) :
    cross (t*(Q*z)) (t*z) = t^2 * (Q.re * normSq z) := by
  simp only [cross,Complex.normSq_apply,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  ring

theorem exact_mode {u δ : ℝ} (hu : 0.295 ≤ u) (hU : u ≤ 0.52)
    (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68) (s : ℝ) (z : ℂ) :
    let Q := shift u δ s
    let t : ℂ := exp (-π*s)
    traceMass z (Q*z) (t*z) (t*(Q*z)) ≤ 50 * traceEnergy z (Q*z) (t*z) (t*(Q*z)) := by
  dsimp only
  have he := fourier_lower hu hU hd hD s
  rw [show exp (-2*π*s) = exp (-π*s)^2 by rw [pow_two,← exp_add]; congr 1; ring] at he
  unfold mass energy at he
  simp only [traceMass,traceEnergy,Complex.normSq_mul,Complex.normSq_ofReal,
    shift_sq,cross_mul,cross_rev]
  change _ ≤ 50 * (_ - exp (-u-δ*s)*cos (u*s-δ)*normSq z -
      exp (-π*s)^2 * (exp (-u-δ*s)*cos (u*s-δ)*normSq z))
  linarith only [mul_le_mul_of_nonneg_right he (Complex.normSq_nonneg z)]

private theorem mul_sq_small {t : ℝ} (ht : t*t ≤ 1) (x : ℂ) :
    normSq ((t:ℂ)*x) ≤ normSq x := by
  rw [Complex.normSq_mul,Complex.normSq_ofReal]
  exact mul_le_of_le_one_left (Complex.normSq_nonneg _) ht

private theorem mul_sq_large {t : ℝ} (ht : 1 ≤ t*t) (x : ℂ) :
    normSq x ≤ normSq ((t:ℂ)*x) := by
  rw [Complex.normSq_mul,Complex.normSq_ofReal]
  exact le_mul_of_one_le_left (Complex.normSq_nonneg _) ht

theorem split_estimate (Q : ℂ) (t : ℝ) (hQ : Q ≠ 0)
    (good : ∀ z : ℂ, traceMass z (Q*z) (t*z) (t*(Q*z)) ≤
      50 * traceEnergy z (Q*z) (t*z) (t*(Q*z))) (l b : ℂ) :
    traceMass l b (t*l) (t*b) ≤ 200 * traceEnergy l b (t*l) (t*b)
      + 72004 * (normSq (b-Q*l) + normSq (t*l-Q⁻¹*(t*b))) := by
  by_cases hv : t*t ≤ 1
  · have hp := perturb (good l) l b (t*l) (t*b)
    rw [sub_self, sub_self, ← mul_sub (t:ℂ)] at hp
    unfold traceMass at *
    rw [map_zero] at hp
    linarith only [hp, mul_sq_small hv (b-Q*l), Complex.normSq_nonneg (t*l-Q⁻¹*(t*b))]
  · let z := Q⁻¹ * b
    have hz : Q * z = b := mul_inv_cancel_left₀ hQ b
    have hp := perturb (good z) l b (t*l) (t*b)
    rw [hz, sub_self, sub_self, ← mul_sub (t:ℂ)] at hp
    have he : (t:ℂ)*l-Q⁻¹*(t*b) = t*(l-z) := by
      dsimp [z]
      ring
    rw [he]
    unfold traceMass at *
    rw [map_zero] at hp
    linarith only [hp, mul_sq_large (le_of_not_ge hv) (l-z), Complex.normSq_nonneg (b-Q*l)]

theorem approx_mode {u δ : ℝ} (hu : 0.295 ≤ u) (hU : u ≤ 0.52)
    (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68) (s : ℝ) (l b c r : ℂ)
    (hc : c = exp (-π*s) * l) (hr : r = exp (-π*s) * b) :
    let Q := shift u δ s
    traceMass l b c r ≤ 200 * traceEnergy l b c r +
      72004 * (normSq (b-Q*l) + normSq (c-Q⁻¹*r)) := by
  have hn : shift u δ s ≠ 0 := by
    apply Complex.normSq_pos.mp
    rw [shift_sq]
    positivity
  subst c r
  exact split_estimate _ _ hn (exact_mode hu hU hd hD s) l b

end TetrationEnergy.Welding
