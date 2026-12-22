import TetrationEnergy.Single.Contour.ContourReflection
import TetrationEnergy.Single.Estimates.ArcIntegrals

/-!
# Real signed boundary form

The sign of z/D(z) reverses at each corner. This produces precisely the
two real quadratic forms on the angular intervals, with their order
interchanged on the right. The exterior polynomial cancels on the full
circle, leaving one unnormalized right-arc pairing.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open MeasureTheory Real Set Filter Topology Metric
open scoped ComplexConjugate
variable {n : ℕ} {a b T t d L K κ : ℝ} {F G X U V A : ℂ → ℂ}

theorem form_re (F G : ℂ → ℂ) (w : ℂ) :
    Arc.form F G w = (F w * conj (F w - G w)).re := by
  rw [Arc.form,map_sub,mul_sub,Complex.sub_re,Complex.mul_conj', ← Complex.ofReal_pow,
    Complex.ofReal_re]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem weighted_pair (T : ℝ) (F G : ℂ → ℂ) (t : ℝ) :
    Arc.weighted T (Arc.form F G) t =
      let w := circleMap 0 1 (-t)
      ((‖diskFactor T w‖ : ℂ)⁻¹ * (F w * conj (F w - G w))).re := by
  dsimp only [Arc.weighted]
  rw [← Complex.ofReal_inv, Complex.re_ofReal_mul,form_re,div_eq_inv_mul]

theorem left_signed (hT : T ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo T (2*π-T)) (u : Data n)
    (hm : let z := circleMap 0 1 t
          U z/z = X (conj z) ∧ V z = deriv X (conj z) * root T z)
    (he : ∀ z : ℂ, z^(n+1) * A z =
      conj (pull u.A X (conj z) - pull u.B (image L X) (conj z)) / root T z) :
    Arc.weighted T (Arc.form (pull u.A X) (pull u.B (image L X))) t =
      -(polyPair U V u A (circleMap 0 1 t)).re := by
  rw [weighted_pair,polyPair_eq u U V A (circle_ne_zero t),
    chartTerm_pair u.A (left_away hT ht) hm.1 hm.2 (he _),sign_left hT ht,
    conj_circleMap_zero,neg_mul,Complex.neg_re,neg_neg]

theorem right_signed (hT : T ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo (-T) T) (u : Data n)
    (hm : let z := circleMap 0 1 t
          U z/z = image L X (conj z) ∧ V z = deriv (image L X) (conj z) * root T z)
    (he : ∀ z : ℂ, z^(n+1) * A z =
      conj (pull u.A X (conj z) - pull u.B (image L X) (conj z)) / root T z) :
    Arc.weighted T (Arc.form (pull u.B (image L X)) (pull u.A X)) t =
      -(polyPair U V u A (circleMap 0 1 t) +
        arcTrace U V u 0 t * A (circleMap 0 1 t)).re := by
  have hAdd := polyPair_add u U V A t
  dsimp only at hAdd
  rw [weighted_pair,hAdd,chartTerm_pair u.B (right_away hT ht) hm.1 hm.2 (he _),
    sign_right hT ht,conj_circleMap_zero]
  dsimp only
  rw [← neg_sub (pull u.A X _) (pull u.B (image L X) _), map_neg, mul_neg,mul_neg,Complex.neg_re]

theorem integral_neg_re {f : ℝ → ℂ} (hab : a ≤ b) (hf : IntervalIntegrable f volume a b) :
    (∫ t in a..b, -(f t).re) = -(∫ t in a..b, f t).re := by
  rw [intervalIntegral.integral_neg,intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_of_le hab]
  exact congrArg Neg.neg (integral_re ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).mp hf))

/-- Exact cancellation on the complete circle, including the signs of
the branch on both components. -/
theorem angularForm_eq (h : Geometry κ T U V) (hT : T ∈ Ioo (0:ℝ) π)
    (hd : 1/2 ≤ d) (hd' : d < 1)
    (hV : CornerControl T (1/2-d) (fun z => (V z)⁻¹))
    (hl : ∀ t ∈ Ioo T (2*π-T), let z := circleMap 0 1 t
      U z/z = X (conj z) ∧ V z = deriv X (conj z) * root T z)
    (hr : ∀ t ∈ Ioo (-T) T, let z := circleMap 0 1 t
      U z/z = image L X (conj z) ∧ V z = deriv (image L X) (conj z) * root T z)
    (u : Data n) (hA : Test T V A K) (hc : CornerControl T (1/2-d) A)
    (he : ∀ z : ℂ, z^(n+1) * A z =
      conj (pull u.A X (conj z) - pull u.B (image L X) (conj z)) / root T z) :
    Arc.angularForm T (pull u.A X) (pull u.B (image L X)) =
      -(arcPair T U V u A).re := by
  let P := fun t => polyPair U V u A (circleMap 0 1 t)
  let R := fun t => arcTrace U V u 0 t * A (circleMap 0 1 t)
  have hle : T ≤ 2*π-T := by linarith [hT.2]
  have hp := polyPair_control h.cont hV hc u
  have hpl : IntervalIntegrable P volume T (2*π-T) :=
    control_interval hp hT (by linarith) hle (fun t ht => left_away hT ht)
  have hpr : IntervalIntegrable P volume (-T) T :=
    control_interval hp hT (by linarith) h.arc.le (fun t ht => right_away hT ht)
  have hR : IntervalIntegrable R volume (-T) T := hA.pair_integrable h u
  have hleft : (∫ t in T..(2*π-T),
      Arc.weighted T (Arc.form (pull u.A X) (pull u.B (image L X))) t) =
      -(∫ t in T..(2*π-T), P t).re :=
    (intervalIntegral.integral_congr_Ioo_of_le hle
      (fun t ht => left_signed hT ht u (hl t ht) he)).trans (integral_neg_re hle hpl)
  have hright : (∫ t in (-T)..T,
      Arc.weighted T (Arc.form (pull u.B (image L X)) (pull u.A X)) t) =
      -(∫ t in (-T)..T, P t + R t).re :=
    (intervalIntegral.integral_congr_Ioo_of_le h.arc.le
      (fun t ht => right_signed hT ht u (hr t ht) he)).trans (integral_neg_re h.arc.le (hpr.add hR))
  have hz : (∫ t in (-T)..T, P t) + (∫ t in T..(2*π-T), P t) = 0 := by
    rw [intervalIntegral.integral_add_adjacent_intervals hpr hpl]
    exact polyPair_zero h hT hd hd' hV hc hA.diff u
  have hz' := congrArg Complex.re hz
  rw [Complex.add_re,Complex.zero_re] at hz'
  rw [Arc.angularForm,hleft,hright,intervalIntegral.integral_add hpr hR,Complex.add_re]
  change _ = -(∫ t in (-T)..T, R t).re
  linarith

end TetrationEnergy.Single.Contour
