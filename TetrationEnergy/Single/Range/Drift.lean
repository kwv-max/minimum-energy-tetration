import TetrationEnergy.Single.General.Growth
import TetrationEnergy.Single.Welding.WeldProfiles

/-!
# Uniform lower bound on the axial slope

The cotangent comparison in `General.Growth` bounds the density of the
welding phase directly. Its logistic minorant has an elementary cubic
primitive, so the estimate needs no sampling of the seam or the base.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Real MeasureTheory Filter Topology
open Fixed Weld

variable {L A c x y t : ℝ} {u : Cb}

private theorem slope_gap (hx : x ∈ Ioo 0 (π/2)) (hy : y ∈ Ioo 0 (π/2)) (hxy : x ≤ y) :
    (y-x)/3 ≤ slopeF x - slopeF y := by
  let r (z : ℝ) := (1-z*cos z/sin z)/z^2
  have he (z : ℝ) (hz : z ∈ Ioo 0 (π/2)) : z * r z = -slopeF z := by
    have hp := hz.1
    have hs := sin_pos_of_pos_of_lt_pi hp (hz.2.trans (half_lt_self pi_pos))
    unfold r slopeF
    field_simp
    ring
  have hm : r x ≤ r y :=
    A_sq_strict.monotoneOn (Ioo_subset_Ioc_self hx) (Ioo_subset_Ioc_self hy) hxy
  calc
    (y-x)/3 = (y-x)*(1/3) := by ring
    _ ≤ (y-x)*r x :=
      mul_le_mul_of_nonneg_left (A_sq_bounds hx.1 hx.2.le).1 (sub_nonneg.mpr hxy)
    _ = y*r x - x*r x := sub_mul _ _ _
    _ ≤ y*r y - x*r x := sub_le_sub (mul_le_mul_of_nonneg_left hm hy.1.le) le_rfl
    _ = slopeF x - slopeF y := by rw [he x hx,he y hy]; ring

private theorem logistic_rate (t : ℝ) :
    2*p t-1 = (exp t-1)/(exp t+1) := by
  unfold p
  rw [add_comm 1 (exp t)]
  field_simp
  ring

theorem jump_lower (h : Certificate L) (ht : 0 ≤ t) :
    θ L^2/3 * (p t*(1-p t)*(2*p t-1)) ≤ -Jprime L t := by
  have hr := rate_nonneg ht
  rw [← logistic_rate] at hr
  have hba : b L t ≤ a L t :=
    mul_le_mul_of_nonneg_left (by linarith only [hr]) h.theta_mem.1.le
  have hd := mul_le_mul_of_nonneg_left (slope_gap (h.b_half t) (h.a_half t) hba)
    (h.velocity_pos t).le
  unfold a b velocity at hd
  unfold Jprime a b velocity
  linarith only [hd]

private def density (t : ℝ) := p t*(1-p t)*(2*p t-1)^2
private def primitive (t : ℝ) := (2*p t-1)^3/6

private theorem primitive_deriv (t : ℝ) : HasDerivAt primitive (density t) t := by
  refine (((((p_deriv t).const_mul 2).sub_const 1).pow 3).div_const 6).congr_deriv ?_
  norm_num [density]
  ring

private theorem primitive_limit : Tendsto primitive atTop (𝓝 (1/6)) := by
  have he := tendsto_exp_neg_atTop_nhds_zero
  have hq : Tendsto (fun t : ℝ => p (-t)) atTop (𝓝 0) := by
    simpa [p] using! he.div (he.const_add 1) (by norm_num)
  have hp : Tendsto p atTop (𝓝 1) := by
    simpa [p_neg] using hq.const_sub 1
  simpa only [mul_one,show (2:ℝ)-1=1 by norm_num,one_pow] using!
    (((hp.const_mul 2).sub_const 1).pow 3).div_const 6

private theorem density_integral :
    IntegrableOn density (Ioi 0) ∧ (∫ t in Ioi (0:ℝ), density t) = 1/6 := by
  have hp : ∀ t ∈ Ioi (0:ℝ), 0 ≤ density t :=
    fun t _ => mul_nonneg (mul_pos (p_pos t) (q_pos t)).le (sq_nonneg _)
  have hd : ∀ t ∈ Ici (0:ℝ), HasDerivAt primitive (density t) t := fun t _ => primitive_deriv t
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' hd hp primitive_limit,?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd hp primitive_limit]
  norm_num [primitive,p]

/-- The exact lower bound only needs the real velocity of the path to be at least one. -/
theorem axial_drift (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hst : Steep 1 u) (hxy : x ≤ y) :
    θ L^2/(36*π)*(y-x) ≤ axial L u y - axial L u x := by
  obtain ⟨hi,hm⟩ := density_integral
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*π)).mp
  rw [axial_change h hu]
  calc
    2*π * (θ L^2/(36*π)*(y-x)) =
        ∫ t in Ioi (0:ℝ), θ L^2/3 * density t * (y-x) := by
      rw [integral_mul_const,integral_const_mul,hm]
      field_simp
      ring
    _ ≤ _ := by
      refine setIntegral_mono_on ((hi.const_mul _).mul_const _)
        ((phaseDensity_int h hu y).sub (phaseDensity_int h hu x)) measurableSet_Ioi ?_
      intro t ht
      have ht' : 0 < t := ht
      have hr : t ≤ (path u t).re := by simpa using path_steep hst ht'.le
      have ha := rate_mono hr
      have hb := rate_nonneg ht'.le
      rw [← logistic_rate] at ha hb
      refine le_trans ?_ (phaseDensity_delta h hu ht' hxy ha)
      refine mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hxy)
      convert! mul_le_mul_of_nonneg_right (jump_lower h ht'.le) hb using 1
      unfold density
      ring

theorem profile_of_le (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hs : Slant A u) (ha : A ≤ 0.098) (hst : Steep 1.14 u) (hc : c ≤ θ L^2/(36*π)) :
    Axis.Profile L A c (axial L u) := by
  refine ⟨(axial_cont h hu).continuousOn,(axial_mono h hu).monotoneOn _,
    fun _ hy => axial_low h hu hy,?_,fun _ hy => axial_high h hu hs ha hy⟩
  intro y hy
  have hst' : Steep 1 u := fun t => le_trans (by norm_num) (hst t)
  have hd := axial_drift h hu hst' hy.1
  linarith only [hd,axial_center h hu,mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hy.1)]

theorem profile_strong (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hs : Slant A u) (ha : A ≤ 0.098) (hst : Steep 1.14 u) :
    Axis.Profile L A (0.00884 * θ L^2) (axial L u) := by
  refine profile_of_le h hu hs ha hst ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right pi_lt_d4.le (sq_nonneg (θ L)),sq_nonneg (θ L)]

theorem profile (h : Certificate L) (hu : Solves outer L (h₀ L) 1 u)
    (hs : Slant A u) (ha : A ≤ 0.098) (hst : Steep 1.14 u) :
    Axis.Profile L A (0.0068 * θ L^2) (axial L u) := by
  refine profile_of_le h hu hs ha hst ?_
  rw [le_div_iff₀ (by positivity)]
  linarith only [mul_le_mul_of_nonneg_right pi_lt_d4.le (sq_nonneg (θ L)),sq_nonneg (θ L)]

end TetrationEnergy.Single.RangeProof
