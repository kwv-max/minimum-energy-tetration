import TetrationEnergy.Single.Fixed.Branch.FixedGBranch

/-! The analytic gluing equation, on both strips and at both ends. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing
open scoped ComplexConjugate

variable {L : ℝ} {z : ℂ}

theorem J₀_chart (L : ℝ) (hc : Chart z) :
    J₀ L z = (m L : ℂ) + I * (Y L : ℂ) * (Qq z - Pq z) := by
  rw [coordinate_eq _ hc.ne,conjP_eq,P_eq,Qq,Pq]
  field_simp [hc.ne]
  ring

private theorem sine_phase {x y t : ℂ} (he : x+y = t) :
    sin y + sin x * exp (t*I) = sin t * exp (x*I) := by
  have hy : y = t-x := by linear_combination he
  rw [hy,sin_sub,exp_mul_I,exp_mul_I]
  ring

namespace Certificate

theorem G_seam_ne (h : Certificate L) (hc : Chart z) :
    1+exp (G L z + (θ L : ℂ)*I) ≠ 0 := by
  have hs : sin (θ L : ℂ) ≠ 0 := by rw [← ofReal_sin]; exact ofReal_ne_zero.mpr h.root.sine.ne'
  rw [exp_add,h.exp_G hc,div_mul_eq_mul_div,one_add_div (h.Yc_sine hc),
    sine_phase (XY_sum hc L)]
  exact div_ne_zero (mul_ne_zero hs (exp_ne_zero _)) (h.Yc_sine hc)

private theorem complex_arc (h : Certificate L) (hc : Chart z) :
    exp ((L : ℂ)*J₀ L z) =
      exp (↑(L*m L) : ℂ)*exp ((Yc L z-X L z)*I) := by
  rw [← exp_add,J₀_chart _ hc,Yc,X,← h.root.theta_eq]
  push_cast
  congr 1
  ring

private theorem polar_P (h : Certificate L) :
    P L = exp (↑(L*m L) : ℂ)*exp ((θ L : ℂ)*I) := by
  rw [← exp_add,← h.root.fixed,P_eq,← h.root.theta_eq]
  push_cast
  congr 1
  ring

private theorem polar_P_conj (h : Certificate L) :
    conj (P L) * exp ((θ L : ℂ)*I) = exp (↑(L*m L) : ℂ) := by
  rw [h.polar_P,map_mul,← exp_conj,← exp_conj,mul_assoc,← exp_add]
  simp

theorem G_seam (h : Certificate L) (hc : Chart z) :
    exp ((L : ℂ)*J₀ L z) = J₀ L (G L z + (θ L : ℂ)*I) := by
  have hn := h.G_seam_ne hc
  have hs := h.Yc_sine hc
  have hc' := XY_sum hc L
  have hd : 1 + exp (G L z + (θ L : ℂ)*I) =
      sin (θ L : ℂ) * exp (X L z * I) / sin (Yc L z) := by
    rw [exp_add,h.exp_G hc,div_mul_eq_mul_div,one_add_div hs,sine_phase hc']
  have hp : P L + conj (P L) * exp (G L z + (θ L : ℂ)*I) =
      exp (↑(L*m L) : ℂ) * (sin (θ L : ℂ) * exp (Yc L z * I)) / sin (Yc L z) := by
    rw [exp_add,h.exp_G hc,mul_comm (sin (X L z) / sin (Yc L z)),← mul_assoc,
      h.polar_P_conj,h.polar_P,← sine_phase (show Yc L z + X L z = (θ L : ℂ) by
        rw [add_comm,hc'])]
    field_simp
    ring
  rw [coordinate_eq _ hn,eq_div_iff hn,hp,hd,h.complex_arc hc]
  have he : exp ((Yc L z-X L z)*I) * exp (X L z*I) = exp (Yc L z*I) := by
    rw [← exp_add,← add_mul,sub_add_cancel]
  linear_combination (exp (↑(L*m L) : ℂ) * sin (θ L : ℂ) / sin (Yc L z)) * he

end Certificate
end TetrationEnergy.Single.Fixed
