import TetrationEnergy.Single.Certificates.CertPoint

/-! Three derivatives with explicit witnesses. Mesh interpolation only
uses a bound for the third derivative, so no fourth derivative is needed. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

noncomputable section

structure Third {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] (f : K → E) where
  d : K → E
  e : K → E
  t : K → E
  first : ∀ x, HasDerivAt f (d x) x
  second : ∀ x, HasDerivAt d (e x) x
  third : ∀ x, HasDerivAt e (t x) x

namespace Third

section
variable {K E : Type} [NontriviallyNormedField K] [NormedAddCommGroup E]
    [NormedSpace K E] {f : K → E}

structure Bound (A : Third f) (x : K) (u v w : ℝ) : Prop where
  first : ‖A.d x‖ ≤ u
  second : ‖A.e x‖ ≤ v
  third : ‖A.t x‖ ≤ w

theorem first_eq (A : Third f) : deriv f = A.d := funext fun x => (A.first x).deriv
theorem second_eq (A : Third f) : deriv A.d = A.e := funext fun x => (A.second x).deriv

end

def outer {f : ℂ → ℂ} {g : ℝ → ℂ} (A : Third f) (B : Third g) :
    Third (fun x => f (g x)) where
  d := fun x => A.d (g x) * B.d x
  e := fun x => A.e (g x) * B.d x ^ 2 + A.d (g x) * B.e x
  t := fun x => A.t (g x) * B.d x ^ 3 + 3*A.e (g x)*B.d x*B.e x + A.d (g x)*B.t x
  first x := by
    refine ((A.first (g x)).scomp x (B.first x)).congr_deriv ?_
    rw [smul_eq_mul,mul_comm]
  second x := by
    refine (((A.second (g x)).scomp x (B.first x)).fun_mul (B.second x)).congr_deriv ?_
    rw [smul_eq_mul,Function.comp_apply]
    ring
  third x := by
    have hf := ((A.third (g x)).scomp x (B.first x)).fun_mul ((B.second x).pow 2)
    have hg := ((A.second (g x)).scomp x (B.first x)).fun_mul (B.third x)
    refine (hf.fun_add hg).congr_deriv ?_
    simp only [smul_eq_mul,Function.comp_apply,Pi.pow_apply]
    ring

def inner {f : ℝ → ℂ} {g : ℝ → ℝ} (A : Third f) (B : Third g) :
    Third (fun x => f (g x)) where
  d := fun x => A.d (g x) * (B.d x : ℂ)
  e := fun x => A.e (g x) * (B.d x : ℂ) ^ 2 + A.d (g x) * (B.e x : ℂ)
  t := fun x => A.t (g x) * (B.d x : ℂ) ^ 3 +
    3*A.e (g x)*(B.d x : ℂ)*(B.e x : ℂ) + A.d (g x)*(B.t x : ℂ)
  first x := by
    refine ((A.first (g x)).scomp x (B.first x)).congr_deriv ?_
    rw [Complex.real_smul,mul_comm]
  second x := by
    refine (((A.second (g x)).scomp x (B.first x)).fun_mul
      (B.second x).ofReal_comp).congr_deriv ?_
    rw [Complex.real_smul,Function.comp_apply]
    ring
  third x := by
    have hf := ((A.third (g x)).scomp x (B.first x)).fun_mul ((B.second x).ofReal_comp.pow 2)
    have hg := ((A.second (g x)).scomp x (B.first x)).fun_mul (B.third x).ofReal_comp
    refine (hf.fun_add hg).congr_deriv ?_
    simp only [Complex.real_smul,Function.comp_apply,Pi.pow_apply]
    ring

def jump {f g : ℝ → ℂ} {j : ℝ → ℝ} (A : Third f) (B : Third g) (C : Third j) :
    Third (fun x => f x - g x + j x) where
  d := fun x => A.d x - B.d x + C.d x
  e := fun x => A.e x - B.e x + C.e x
  t := fun x => A.t x - B.t x + C.t x
  first x := ((A.first x).fun_sub (B.first x)).fun_add (C.first x).ofReal_comp
  second x := ((A.second x).fun_sub (B.second x)).fun_add (C.second x).ofReal_comp
  third x := ((A.third x).fun_sub (B.third x)).fun_add (C.third x).ofReal_comp

private theorem comp_bounds {a b c d e f : ℂ} {u v w p q r : ℝ}
    (ha : ‖a‖ ≤ u) (hb : ‖b‖ ≤ v) (hc : ‖c‖ ≤ w)
    (hd : ‖d‖ ≤ p) (he : ‖e‖ ≤ q) (hf : ‖f‖ ≤ r) :
    ‖a*d‖ ≤ u*p ∧ ‖b*d^2+a*e‖ ≤ v*p^2+u*q ∧
      ‖c*d^3 + 3*b*d*e + a*f‖ ≤ w*p^3+3*v*p*q+u*r := by
  have hu := (norm_nonneg _).trans ha
  have hv := (norm_nonneg _).trans hb
  have hw := (norm_nonneg _).trans hc
  have hp := (norm_nonneg _).trans hd
  constructor
  · rw [norm_mul]
    exact mul_le_mul ha hd (norm_nonneg _) hu
  constructor
  · apply (norm_add_le _ _).trans
    simp only [norm_mul,norm_pow]
    gcongr
  · refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans ?_) ?_)
    · simp only [norm_mul,norm_pow,Complex.norm_ofNat]
      gcongr
    · rw [norm_mul]
      exact mul_le_mul ha hf (norm_nonneg _) hu

theorem Bound.outer {f : ℂ → ℂ} {g : ℝ → ℂ} {A : Third f} {B : Third g}
    {x u v w p q r : ℝ} (ha : A.Bound (g x) u v w) (hb : B.Bound x p q r) :
    (A.outer B).Bound x (u*p) (v*p^2+u*q) (w*p^3+3*v*p*q+u*r) := by
  obtain ⟨h₁,h₂,h₃⟩ := comp_bounds ha.first ha.second ha.third hb.first hb.second hb.third
  exact ⟨h₁,h₂,h₃⟩

theorem Bound.inner {f : ℝ → ℂ} {g : ℝ → ℝ} {A : Third f} {B : Third g}
    {x u v w p q r : ℝ} (ha : A.Bound (g x) u v w) (hb : B.Bound x p q r) :
    (A.inner B).Bound x (u*p) (v*p^2+u*q) (w*p^3+3*v*p*q+u*r) := by
  have h₁ : ‖(B.d x : ℂ)‖ ≤ p := by simpa using hb.first
  have h₂ : ‖(B.e x : ℂ)‖ ≤ q := by simpa using hb.second
  have h₃ : ‖(B.t x : ℂ)‖ ≤ r := by simpa using hb.third
  obtain ⟨h₄,h₅,h₆⟩ := comp_bounds ha.first ha.second ha.third h₁ h₂ h₃
  exact ⟨h₄,h₅,h₆⟩

end Third

end

end TetrationEnergy.Single.Fixed.Cert

