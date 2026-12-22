import TetrationEnergy.Single.Rate.Fourier.MomentMean

/-! Signed arc identities for the remainder. Reversing the abscissa conjugates
the boundary point of the disk. The two signs come from the disk factor. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory Metric Strip
open Complex (I)
open scoped ComplexConjugate
variable {T d ν a b y c K : ℝ} {S M E A : ℂ → ℂ}

private theorem arc_change (hT : T ∈ Ioo 0 π) (hab : a ≤ b)
    (hd : ∀ t ∈ Ioo a b, HasDerivAt (Arc.abscissa T) (Arc.speed T t) t)
    (hinj : InjOn (Arc.abscissa T) (Ioo a b)) (himg : Arc.abscissa T '' Ioo a b = univ)
    (q p : ℝ → ℂ) (he : ∀ t ∈ Ioo a b, q (-Arc.abscissa T t) *
      (‖diskFactor T (circleMap 0 1 (-t))‖ : ℂ)⁻¹ = p t) :
    (∫ x, q x) = (↑(2*sin T) : ℂ) * ∫ t in a..b, p t := by
  have hder (t : ℝ) (ht : t ∈ Ioo a b) := (hd t ht).hasDerivWithinAt (s := Ioo a b)
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  have h : EqOn (fun t => |Arc.speed T t| • q (-Arc.abscissa T t))
      (fun t => (↑(2*sin T) : ℂ) * p t) (Ioo a b) := by
    intro t ht
    dsimp only
    rw [← he t ht,Complex.real_smul,Arc.speed_abs,abs_of_pos hs,Complex.ofReal_div]
    ring
  have hi := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo hder hinj
    (fun x => q (-x))
  rw [himg,setIntegral_univ,integral_neg_eq_self,setIntegral_congr_fun measurableSet_Ioo h,
    integral_const_mul] at hi
  rw [intervalIntegral.integral_of_le hab,integral_Ioc_eq_integral_Ioo]
  exact hi

private theorem TailStrip.arc_identity {t : ℝ} (h : TailStrip T ν a b y S M E)
    (hT : T ∈ Ioo 0 π) (hy : y ∈ Icc 0 π)
    (ht : chi T ((Arc.abscissa T t : ℂ) + y * I) = circleMap 0 1 (-t))
    (n : ℕ) (A : ℂ → ℂ) :
    Strip.trace (stripMoment T E A n) y (-Arc.abscissa T t) *
      (circleMap 0 1 t / diskFactor T (circleMap 0 1 t)) = remainderMoment T S M A n t := by
  let z := ((-Arc.abscissa T t : ℝ) : ℂ) + y * I
  have hi : z.im = y := by simp [z]
  have hz : z ∈ closedStrip := ofReal_add_mul_I_mem _ hy
  have he : chi T z = circleMap 0 1 t := by
    have hx : z = -conj ((Arc.abscissa T t : ℂ) + y * I) := by
      simp [z]
      ring
    rw [hx,chi_reflect hT (ofReal_add_mul_I_mem _ hy),ht,conj_circleMap_zero,neg_neg]
  have ha := he ▸ chi_mem_away hT hz
  change stripMoment T E A n z * _ = _
  rw [stripMoment,h.trace z hi,he,← Contour.root_sq ha,remainderMoment,moment,holMoment]
  rw [pow_succ]
  field_simp [Contour.root_ne]
  ring

theorem TailStrip.arc_right (h : TailStrip T ν a b π S M E)
    (hT : T ∈ Ioo 0 π) (n : ℕ) (A : ℂ → ℂ) :
    (∫ x, Strip.trace (stripMoment T E A n) π x) =
      (↑(2*sin T) : ℂ) * ∫ t in (-T)..T, remainderMoment T S M A n t := by
  apply arc_change hT (by linarith [hT.1]) (fun _ => Arc.deriv_right hT)
    (Arc.mono_right hT).injOn (Arc.image_right hT)
  intro t ht
  rw [← Contour.sign_right hT ht]
  exact h.arc_identity hT (right_mem_Icc.mpr pi_pos.le) (Arc.chi_right hT ht) n A

theorem TailStrip.arc_left (h : TailStrip T ν a b 0 S M E)
    (hT : T ∈ Ioo 0 π) (n : ℕ) (A : ℂ → ℂ) :
    (∫ x, Strip.trace (stripMoment T E A n) 0 x) =
      (↑(2*sin T) : ℂ) * ∫ t in T..(2*π-T), -remainderMoment T S M A n t := by
  apply arc_change hT (by linarith [hT.2]) (fun _ => Arc.deriv_left hT)
    (Arc.anti_left hT).injOn (Arc.image_left hT)
  intro t ht
  have he := h.arc_identity hT (left_mem_Icc.mpr pi_pos.le)
    (t := t) (by simpa using Arc.chi_left hT ht) n A
  rw [Contour.sign_left hT ht,mul_neg] at he
  exact neg_eq_iff_eq_neg.mp he

/-- The scalar has the same value on both arcs, with opposite orientation. -/
theorem moment_eq_traces {a' b' : ℝ} {E₀ E₁ : ℂ → ℂ}
    (hT : T ∈ Ioo 0 π) (hd : 1/2 ≤ d) (hd' : d < 1)
    (hS : CornerControl T (1-d) S) (hM : DifferentiableOn ℂ M disk) (hm : CornerControl T 1 M)
    (h₀ : TailStrip T ν a b 0 S M E₀) (h₁ : TailStrip T ν a' b' π S M E₁)
    (hA : DifferentiableOn ℂ A disk) (ha : CornerControl T (1/2-d) A) (n : ℕ) :
    (↑(2*sin T) : ℂ) * (∫ t in (-T)..(2*π-T), moment T S A n t) =
      (∫ x, Strip.trace (stripMoment T E₁ A n) π x) -
        ∫ x, Strip.trace (stripMoment T E₀ A n) 0 x := by
  rw [moment_eq_remainders hT hd hd' hS hM hm hA ha,h₁.arc_right hT,h₀.arc_left hT,
    intervalIntegral.integral_neg,mul_neg,sub_neg_eq_add,mul_add]

end TetrationEnergy.Single.Rate

