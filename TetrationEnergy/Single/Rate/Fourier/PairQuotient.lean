import TetrationEnergy.Single.Rate.Estimates.CompactFields

/-!
# A disk quotient after subtracting the common profile

The difference still vanishes to order at least `n + 1` at zero. Dividing
by this power preserves its absolute value on the circle. Estimating the
difference of the two subtracted fields there retains the small gauge,
even when the original fields have a large common part.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory
open scoped ComplexConjugate

variable {n : ℕ} {L T d : ℝ} {X S H V Q : ℂ → ℂ} {v : Data n}

theorem pair_difference (L : ℝ) (X S : ℂ → ℂ) (v : Data n) (z : ℂ) :
    first X S v z - second L X S v z = pull v.A X z - pull v.B (image L X) z :=
  sub_sub_sub_cancel_right _ _ _

private theorem pair_quotient_density
    (he : ∀ z : ℂ, z^(n+1) * Q z = first X S v z - second L X S v z) (t : ℝ) :
    let w := circleMap 0 1 (-t)
    ‖Q w‖^2 / ‖diskFactor T w‖ ≤ 2 * density L T X S v t := by
  let w := circleMap 0 1 (-t)
  let f := first X S v w
  let g := second L X S v w
  have hn : ‖Q w‖ = ‖f-g‖ := by
    have h := congrArg norm (he w)
    rw [norm_mul,norm_pow,show ‖w‖ = 1 by simp [w],one_pow,one_mul] at h
    exact h
  change ‖Q w‖^2 / ‖diskFactor T w‖ ≤ 2 * ((‖f‖^2 + ‖g‖^2)/‖diskFactor T w‖)
  rw [hn,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le f g) 2).trans
    (by nlinarith [sq_nonneg (‖f‖ - ‖g‖)])

private theorem pair_quotient_control (hx : DiskGeometry T d X) (hL : 0 < L)
    (hs : Profile L T d X H S) (hd : DifferentiableOn ℂ Q disk)
    (he : ∀ z : ℂ, z^(n+1) * Q z = first X S v z - second L X S v z) :
    CornerControl T (1-d) Q := by
  obtain ⟨hf,hg⟩ := controls hx hL hs v
  exact Contour.control_divide (control_sub hf hg) hd he

/-- The quotient obeys the same weighted disk estimate as the field difference. -/
theorem quotient_growth (hx : DiskGeometry T d X) (hL : 0 < L)
    (hs : Profile L T d X H S) (hd : DifferentiableOn ℂ Q disk)
    (he : ∀ z : ℂ, z^(n+1) * Q z = first X S v z - second L X S v z) :
    DiskGrowth T (Real.sqrt 2 * gauge L T X S n v) Q := by
  have hi := (density_integrable hx hL hs v).const_mul (2:ℝ)
  have hc := pair_quotient_control hx hL hs hd he
  have h := (hc.extension (sub_pos.mpr hx.exponent)).growth hd hi
    (Eventually.of_forall (pair_quotient_density (T := T) he))
  rw [intervalIntegral.integral_const_mul,mul_left_comm _ (2:ℝ),Real.sqrt_mul (by norm_num)] at h
  exact h

/-- The matching condition removes the pole for every order, including `n = 0`. -/
theorem exists_quotient (hx : DiskGeometry T d X) (hL : 0 < L) (hs : Profile L T d X H S)
    (v : Data n) (hg : v.Glued L) :
    ∃ Q : ℂ → ℂ, DifferentiableOn ℂ Q disk ∧ CornerControl T (1-d) Q ∧
      (∀ z : ℂ, z^(n+1) * Q z = first X S v z - second L X S v z) ∧
      DiskGrowth T (Real.sqrt 2 * gauge L T X S n v) Q := by
  obtain ⟨hf,hh⟩ := (hx.diskTrace hL).fields_differentiable hL v
  have ho : ↑(n+1:ℕ) ≤ analyticOrderAt (pull v.A X - pull v.B (image L X)) 0 := by
    simpa only [one_mul] using (hx.diskTrace hL).scaled_order hL v hg 1
  obtain ⟨Q,hQ,he⟩ := Contour.disk_quotient (hf.sub hh) ho
  have hq (z : ℂ) : z^(n+1) * Q z = first X S v z - second L X S v z := by
    rw [pair_difference]
    exact he z
  exact ⟨Q,hQ,pair_quotient_control hx hL hs hQ hq,hq,quotient_growth hx hL hs hQ hq⟩

/-- Pointwise decay of the difference, with its vanishing order kept explicit. -/
theorem difference_bound (hx : DiskGeometry T d X) (hL : 0 < L) (hs : Profile L T d X H S)
    (v : Data n) (hg : v.Glued L) {z : ℂ} (hz : z ∈ disk) :
    ‖first X S v z - second L X S v z‖ ≤
      ‖z‖^(n+1) * (Real.sqrt 2 * gauge L T X S n v * √(‖diskFactor T z‖ / (1 - ‖z‖^2))) := by
  obtain ⟨Q,_,_,he,hb⟩ := exists_quotient hx hL hs v hg
  rw [← he,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left (hb.norm_le (by unfold gauge; positivity) hz) (by positivity)

/-- A useful version when a curve in the disk has a known radial margin. -/
theorem difference_bound_exp (hx : DiskGeometry T d X) (hL : 0 < L)
    (hs : Profile L T d X H S) (v : Data n) (hg : v.Glued L) {z : ℂ} {r : ℝ}
    (hr : 0 < r) (hz : ‖z‖ ≤ 1-r) :
    ‖first X S v z - second L X S v z‖ ≤ Real.exp (-((n:ℝ)+1)*r) *
      (Real.sqrt 2 * gauge L T X S n v * √(‖diskFactor T z‖ / (1 - ‖z‖^2))) := by
  have hmem : z ∈ disk := mem_ball_zero_iff.mpr (by linarith)
  refine (difference_bound hx hL hs v hg hmem).trans (mul_le_mul_of_nonneg_right ?_
    (by unfold gauge; positivity))
  have hu : ‖z‖ ≤ exp (-r) := by linarith [Real.add_one_le_exp (-r)]
  rw [show -((n:ℝ)+1)*r = ((n+1:ℕ):ℝ)*(-r) by push_cast;ring,Real.exp_nat_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) hu _

/-- Reflection followed by division by the square root produces the Hardy probe. -/
theorem exists_pair_test (hx : DiskGeometry T d X) (hL : 0 < L) (hs : Profile L T d X H S)
    (hd : 1/2 ≤ d) (hv : CornerControl T (1/2-d) (fun z => (V z)⁻¹))
    (v : Data n) (hg : v.Glued L) :
    ∃ A : ℂ → ℂ, Contour.Test T V A (Real.sqrt 2 * gauge L T X S n v) ∧
      CornerControl T (1/2-d) A ∧
      ∀ z : ℂ, z^(n+1) * A z =
        conj (pull v.A X (conj z) - pull v.B (image L X) (conj z)) / Contour.root T z := by
  obtain ⟨Q,hQ,hc,he,hb⟩ := exists_quotient hx hL hs v hg
  have hq := Contour.testFunction_control hc
  have hdiff := Contour.testFunction_diff T hQ
  have hgrowth := Contour.testFunction_growth hb (by unfold gauge; positivity)
  refine ⟨Contour.testFunction T Q,Contour.test_of_control hx.angle hq hv
    (by linarith) (by linarith [hx.exponent]) hdiff hgrowth,hq,?_⟩
  exact Contour.testFunction_eq T (fun z => (he z).trans (pair_difference L X S v z))

end TetrationEnergy.Single.Rate
