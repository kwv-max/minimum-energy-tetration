import TetrationEnergy.Single.Rate.Estimates.LeadingMean
import TetrationEnergy.Single.Rate.Estimates.CompactFields

/-! Extract the leading coefficient of the polynomial competitor.
The complex boundary moment leaves exactly one of the two subtracted
fields on each arc, so the contribution of the remainder is at most
the root mean square in the definition of the gauge. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real MeasureTheory Metric
open scoped ComplexConjugate

variable {L κ T d u δ ν : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}

def boundaryError (L T : ℝ) (U S : ℂ → ℂ) (n : ℕ) :=
  reflected (polyData n L) U (exteriorDen T U) - principalMoment T S n

theorem error_on_arc (h : ExteriorMap L κ T d X U) (hx : DiskGeometry T d X)
    (n : ℕ) {z : ℂ} (hz : z ∈ sphere (0:ℂ) 1 \ corners T) :
    ‖boundaryError L T U S n z‖^2 =
      ‖pull (polyData n L).A (arcChart L T X z) (conj z) - S (conj z)‖^2 /
        ‖diskFactor T (conj z)‖ := by
  have hn := mem_sphere_zero_iff_norm.mp hz.1
  have hz' : z ∈ away T := ⟨sphere_subset_closedBall hz.1,hz.2⟩
  obtain ⟨hu,hv⟩ := h.boundary hx hz
  have he : boundaryError L T U S n z =
      z^(n+1)*(pull (polyData n L).A (arcChart L T X z) (conj z)-S (conj z)) /
        Contour.root T z := by
    rw [boundaryError,Pi.sub_apply,reflected_eq _ _ _ (norm_ne_zero_iff.mp
      (hn.trans_ne one_ne_zero)),hu,hv,principalMoment,pull]
    simp only [div_eq_mul_inv,mul_inv_rev]
    ring
  rw [he,norm_div,norm_mul,norm_pow,hn,one_pow,one_mul,div_pow,
    Contour.factor_norm_conj,← Contour.root_sq hz',norm_pow]

theorem error_dominated (h : ExteriorMap L κ T d X U) (hx : DiskGeometry T d X)
    (n : ℕ) :
    ∀ᵐ t : ℝ, ‖boundaryError L T U S n (circleMap 0 1 t)‖^2 ≤
      density L T X S (polyData n L) t := by
  filter_upwards [Contour.circle_away_ae T] with t ht
  rw [error_on_arc h hx n ⟨circleMap_mem_sphere 0 zero_le_one t,ht.2⟩,
    conj_circleMap_zero,density,Arc.weighted,Arc.mass]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  unfold arcChart
  split
  · exact le_add_of_nonneg_right (sq_nonneg _)
  rw [← polyData_B_eq_A]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem error_mean (h : ExteriorMap L κ T d X U) (hx : DiskGeometry T d X)
    (hL : 0 < L) (hs : Profile L T d X H S) (n : ℕ) :
    (2*π)⁻¹ * ‖∫ t in (0:ℝ)..2*π, boundaryError L T U S n (circleMap 0 1 t)‖ ≤
      gauge L T X S n (polyData n L) := by
  have hc : CornerControl T (1/2-d) (boundaryError L T U S n) :=
    control_sub (Contour.reflected_control h.continuous h.reciprocal _) (principal_control hs n)
  have hi := hc.boundary_integrable hx.angle (by linarith only [hx.exponent])
  refine le_trans (mul_le_mul_of_nonneg_left
    (intervalIntegral.norm_integral_le_integral_norm Real.two_pi_pos.le) (by positivity)) ?_
  exact mean_le_rms Real.two_pi_pos hi (density_integrable hx hL hs _) (error_dominated h hx n)

theorem coefficient_mean (h : Atlas L κ T d u δ X U W D) (n : ℕ) :
    κ^n * |lead n L| =
      (2*π)⁻¹ * ‖∫ t in (0:ℝ)..2*π,
        reflected (polyData n L) U (exteriorDen T U) (circleMap 0 1 t)‖ := by
  have hh := h.outside
  have hk := zero_lt_one.trans h.radius
  have hc := Contour.reflected_control hh.continuous hh.reciprocal (polyData n L)
  have hd := reflected_diff (polyData n L) hh.diffU hh.diffV
    (fun _ hz => hh.den_ne (ball_subset_away T hz))
  rw [← boundary_mean hc h.inside.angle (by linarith only [h.inside.exponent])
    (sub_nonpos.mpr hh.exponent.le) hd,reflected_zero _ hk hh.center hh.den_zero,
    norm_mul,norm_pow,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_eq_abs,abs_of_pos hk,mul_comm]
  rfl

theorem coefficient_split (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (n : ℕ) :
    κ^n * |lead n L| ≤ gauge L T X S n (polyData n L) +
      (2*π)⁻¹ * ‖∫ t in (0:ℝ)..2*π, principalMoment T S n (circleMap 0 1 t)‖ := by
  let F := reflected (polyData n L) U (exteriorDen T U)
  let J := principalMoment T S n
  have hp : -1 < 1/2-d := by linarith only [h.inside.exponent]
  have hf := circle_integrable
    (Contour.reflected_control h.outside.continuous h.outside.reciprocal (polyData n L))
      h.inside.angle hp
  have hj := circle_integrable (principal_control hs n) h.inside.angle hp
  have he := error_mean h.outside h.inside hL hs n
  simp only [boundaryError,Pi.sub_apply] at he
  rw [intervalIntegral.integral_sub hf hj] at he
  have hi := norm_le_norm_sub_add (∫ t in (0:ℝ)..2*π, F (circleMap 0 1 t))
    (∫ t in (0:ℝ)..2*π, J (circleMap 0 1 t))
  rw [coefficient_mean h]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ (2*π)⁻¹)).trans ?_
  rw [mul_add]
  exact add_le_add_left he _

theorem leading (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (_hν : 2 < ν) (hm : SmallMoments T d ν S) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, κ^n * |lead n L| ≤
      gauge L T X S n (polyData n L) + C * decay ν n := by
  obtain ⟨C,hC,hb⟩ := principal_small h.outside hm
  refine ⟨(2*π)⁻¹*C,by positivity,fun n => (coefficient_split h hL hs n).trans ?_⟩
  rw [mul_assoc]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (hb n) (by positivity)) _

end TetrationEnergy.Single.Rate
