import TetrationEnergy.Single.Contour.ContourMean
import TetrationEnergy.Single.Contour.ContourQuotient

/-!
# The exterior polynomial and the dehomogenized remainder

The polynomial contribution is a boundary value of a disk function
vanishing at the origin. It therefore pairs to zero on the full circle.
Only nonzero points are used to recover the original two polynomials.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open MeasureTheory Set Filter Topology Metric Real
open scoped ComplexConjugate
variable {n k : ℕ} {κ T d p K : ℝ} {U V A W : ℂ → ℂ} {z : ℂ}

theorem homRem_eq (u : Data n) (y : ℂ) (hz : z ≠ 0) :
    u.homRem y z = z^n * (u.B (y/z) - u.A (y/z)) := by
  rw [Data.homRem,Data.B,add_sub_cancel_left,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [div_pow,show z^n = z^(n-j.val)*z^j.val by rw [← pow_add]; congr 1; omega]
  field_simp

/-- The exterior part, prior to adding the right-arc remainder. -/
def polyPair (U V : ℂ → ℂ) (u : Data n) (A : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * reflected u U V z * A z

theorem reflected_control (hU : ContinuousOn U (closedBall 0 1))
    (hV : CornerControl T p (fun z => (V z)⁻¹)) (u : Data n) :
    CornerControl T p (reflected u U V) := by
  let N := fun z : ℂ => z^(n+1) +
    ∑ j : Fin (n+1), (u.coeff j : ℂ) * U z^(j.val+1) * z^(n-j.val)
  have hc : ContinuousOn N (closedBall 0 1) := by unfold N; fun_prop
  apply (hV.continuousOn_mul hc).congr
  intro z _
  exact div_eq_mul_inv _ _

theorem polyPair_control (hU : ContinuousOn U (closedBall 0 1))
    (hV : CornerControl T (1/2-d) (fun z => (V z)⁻¹))
    (hA : CornerControl T (1/2-d) A) (u : Data n) :
    CornerControl T (1-2*d) (polyPair U V u A) := by
  have hb := (reflected_control hU hV u).continuousOn_mul
    (show ContinuousOn (fun z : ℂ => z) (closedBall 0 1) from continuousOn_id)
  rw [show 1-2*d = 1/2-d+(1/2-d) by ring]
  exact control_mul hb hA

theorem polyPair_zero (h : Geometry κ T U V) (hT : T ∈ Ioo (0:ℝ) π)
    (hd : 1/2 ≤ d) (hd' : d < 1)
    (hV : CornerControl T (1/2-d) (fun z => (V z)⁻¹))
    (hA : CornerControl T (1/2-d) A) (ha : DifferentiableOn ℂ A (ball 0 1)) (u : Data n) :
    (∫ t in (-T)..(2*π-T), polyPair U V u A (circleMap 0 1 t)) = 0 := by
  refine control_mean_zero (polyPair_control h.cont hV hA u) hT
    (by linarith) (by linarith) ?_ (by simp [polyPair])
  exact (differentiableOn_id.mul (reflected_diff u h.diffU h.diffV h.den.ne)).mul ha

/-- The leading factor z arises from the change to the reciprocal variable. -/
def chartTerm (k : ℕ) (U V P : ℂ → ℂ) (z : ℂ) : ℂ :=
  z * (z^k * P (U z/z) / V z)

theorem polyPair_eq (u : Data n) (U V A : ℂ → ℂ) (hz : z ≠ 0) :
    polyPair U V u A z = chartTerm (n+1) U V u.A z * A z := by
  rw [polyPair,reflected_eq u U V hz,chartTerm]

theorem polyPair_add (u : Data n) (U V A : ℂ → ℂ) (t : ℝ) :
    let z := circleMap 0 1 t
    polyPair U V u A z + arcTrace U V u 0 t * A z =
      chartTerm (n+1) U V u.B z * A z := by
  dsimp only [arcTrace]
  rw [polyPair_eq u U V A (circle_ne_zero t),homRem_eq u _ (circle_ne_zero t),
    chartTerm,chartTerm,pow_succ _ n]
  ring

/-- Two identical square roots give the signed, unbranched factor. -/
theorem chartTerm_pair (P : ℂ → ℂ) (hz : z ∈ away T)
    (hu : U z/z = W (conj z)) (hv : V z = deriv W (conj z) * root T z)
    {r : ℂ} (he : z^k * A z = r / root T z) :
    chartTerm k U V P z * A z =
      z / diskFactor T z * (pull P W (conj z) * r) := by
  rw [chartTerm,hu,hv,pull, ← root_sq hz]
  calc
    _ = z * (P (W (conj z)) / (deriv W (conj z) * root T z)) * (z^k * A z) := by ring
    _ = _ := by
      rw [he]
      simp only [sq,div_eq_mul_inv,mul_inv_rev]
      ring

end TetrationEnergy.Single.Contour
