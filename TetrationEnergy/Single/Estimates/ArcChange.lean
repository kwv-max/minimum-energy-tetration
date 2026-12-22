import TetrationEnergy.Single.Estimates.ArcCoordinates
import TetrationEnergy.Single.Fourier.FourierChart

/-! Exact changes of variables from the two lines to the two clockwise arcs.
The single-corner endpoints have measure zero. Integrability is transferred
in both directions by the one-dimensional Jacobian formula. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Arc
open MeasureTheory Real Set Strip
open Complex (I)
variable {T t a b : ℝ}

private theorem chord (d e : ℝ) :
    circleMap 0 1 (d+e) - circleMap 0 1 (d + -e) =
      circleMap 0 1 d * ((2*sin e : ℝ) * I) := by
  rw [show circleMap 0 1 (d+e) = circleMap 0 1 d * circleMap 0 1 e by
        rw [circleMap_zero_mul,one_mul],
      show circleMap 0 1 (d + -e) = circleMap 0 1 d * circleMap 0 1 (-e) by
        rw [circleMap_zero_mul,one_mul],
      ← mul_sub, ← conj_circleMap_zero, Complex.sub_conj, circleMap_zero_im, one_mul]

private theorem chi_at {z : ℂ} (hT : T ∈ Ioo 0 π) (hz : z ∈ closedStrip)
    (h : sin ((T-t)/2) ≠ 0)
    (he : Complex.exp z = ↑(-(sin ((T+t)/2) / sin ((T-t)/2)))) :
    chi T z = circleMap 0 1 (-t) := by
  have hn := chord ((T-t)/2) ((T+t)/2)
  rw [show (T-t)/2 + (T+t)/2 = T by ring,
    show (T-t)/2 + -((T+t)/2) = -t by ring] at hn
  have hd : circleMap 0 1 T * circleMap 0 1 (-t) - 1 =
      circleMap 0 1 ((T-t)/2) * ((2*sin ((T-t)/2) : ℝ) * I) := by
    have hh := chord ((T-t)/2) ((T-t)/2)
    rw [show (T-t)/2 + (T-t)/2 = T + -t by ring, add_neg_cancel] at hh
    rw [circleMap_zero_mul,one_mul]
    rw [show circleMap 0 1 0 = 1 by simp [circleMap]] at hh
    exact hh
  have hq : circleMap 0 1 T - circleMap 0 1 (-t) =
      Complex.exp z * (1 - circleMap 0 1 T * circleMap 0 1 (-t)) := by
    rw [← neg_sub (circleMap 0 1 T * circleMap 0 1 (-t)) 1,hn,hd,he]
    simp only [Complex.ofReal_mul,Complex.ofReal_neg,Complex.ofReal_div]
    have hne : (sin ((T-t)/2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h
    field_simp
  rw [chi,div_eq_iff (chi_den_ne hT hz)]
  linear_combination hq

theorem chi_right (hT : T ∈ Ioo 0 π) (ht : t ∈ Ioo (-T) T) :
    chi T ((abscissa T t : ℂ) + π * I) = circleMap 0 1 (-t) := by
  apply chi_at hT (ofReal_add_mul_I_mem _ (right_mem_Icc.mpr pi_pos.le)) (signs_right hT ht).2.ne'
  rw [Complex.exp_add,Complex.exp_pi_mul_I,← Complex.ofReal_exp,exp_right hT ht]
  simp

theorem chi_left (hT : T ∈ Ioo 0 π) (ht : t ∈ Ioo T (2*π-T)) :
    chi T (abscissa T t) = circleMap 0 1 (-t) := by
  apply chi_at hT (by simp [closedStrip,pi_pos.le]) (signs_left hT ht).2.ne
  rw [← Complex.ofReal_exp,exp_left hT ht]

/-- The scalar angular density associated with a boundary observable. -/
def weighted (T : ℝ) (P : ℂ → ℝ) (t : ℝ) :=
  P (circleMap 0 1 (-t)) / ‖diskFactor T (circleMap 0 1 (-t))‖

/-- A scalar observable may be given directly as a function of the angle. -/
theorem change_of_variables (hT : T ∈ Ioo 0 π) (hab : a ≤ b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (abscissa T) (speed T t) t)
    (hinj : InjOn (abscissa T) (Ioo a b)) (himg : abscissa T '' Ioo a b = univ)
    (q p : ℝ → ℝ) (he : ∀ t ∈ Ioo a b, q (abscissa T t) = p t) :
    (Integrable q ↔ IntervalIntegrable
      (fun t => p t / ‖diskFactor T (circleMap 0 1 (-t))‖) volume a b) ∧
    (∫ x, q x) = 2 * sin T * ∫ t in a..b, p t / ‖diskFactor T (circleMap 0 1 (-t))‖ := by
  have hder (t : ℝ) (ht : t ∈ Ioo a b) := (hd t ht).hasDerivWithinAt (s := Ioo a b)
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  have h : EqOn (fun t => |speed T t| • q (abscissa T t))
      (fun t => 2 * sin T * (p t / ‖diskFactor T (circleMap 0 1 (-t))‖)) (Ioo a b) := by
    intro t ht
    dsimp only
    rw [he t ht,smul_eq_mul,speed_abs,abs_of_pos hs]
    ring
  constructor
  · have hi := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioo hder hinj q
    rw [himg,integrableOn_univ,integrableOn_congr_fun h measurableSet_Ioo] at hi
    rw [hi,intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
    exact integrable_const_mul_iff (isUnit_iff_ne_zero.mpr (by positivity : 2*sin T ≠ 0)) _
  · have hi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj q
    rw [himg,setIntegral_univ,setIntegral_congr_fun measurableSet_Ioo h, integral_const_mul] at hi
    rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
    exact hi

theorem left (hT : T ∈ Ioo 0 π) (P : ℂ → ℝ) :
    (Integrable (fun x : ℝ => P (chi T x)) ↔
      IntervalIntegrable (weighted T P) volume T (2*π-T)) ∧
    (∫ x : ℝ, P (chi T x)) = 2 * sin T * ∫ t in T..(2*π-T), weighted T P t :=
  change_of_variables hT (by linarith [hT.2]) (fun _ => deriv_left hT)
    (anti_left hT).injOn (image_left hT) (fun x : ℝ => P (chi T x))
    (fun t => P (circleMap 0 1 (-t))) (fun _ ht => congrArg P (chi_left hT ht))

theorem right (hT : T ∈ Ioo 0 π) (P : ℂ → ℝ) :
    (Integrable (fun x : ℝ => P (chi T ((x:ℂ) + π * I))) ↔
      IntervalIntegrable (weighted T P) volume (-T) T) ∧
    (∫ x : ℝ, P (chi T ((x:ℂ) + π * I))) = 2 * sin T * ∫ t in (-T)..T, weighted T P t :=
  change_of_variables hT (by linarith [hT.1]) (fun _ => deriv_right hT)
    (mono_right hT).injOn (image_right hT) (fun x : ℝ => P (chi T ((x:ℂ) + π * I)))
    (fun t => P (circleMap 0 1 (-t))) (fun _ ht => congrArg P (chi_right hT ht))

end TetrationEnergy.Single.Arc
