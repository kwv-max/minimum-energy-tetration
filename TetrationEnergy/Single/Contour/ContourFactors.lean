import TetrationEnergy.Single.Contour.ContourPairing
import TetrationEnergy.Single.Montel.MontelCorners
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The angular factor and the reflected square root

The normalized root at the disk center is 1. Both logarithms are taken
on the slit plane, so the same formula works up to both open arcs.
-/
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real Filter Topology Metric MeasureTheory
open scoped ComplexConjugate
variable {z : ℂ} {T t p a b : ℝ}

theorem circle_ne_zero (t : ℝ) : circleMap 0 1 t ≠ 0 := by
  apply norm_ne_zero_iff.mp
  simp

theorem circle_mul_neg (t : ℝ) : circleMap 0 1 t * circleMap 0 1 (-t) = 1 := by
  rw [← conj_circleMap_zero, Complex.mul_conj']
  simp

theorem factor_conj (T : ℝ) (z : ℂ) :
    diskFactor T (conj z) = conj (diskFactor T z) := by
  simp only [diskFactor,map_mul,map_sub,conj_circleMap_zero,neg_neg]
  exact mul_comm _ _

theorem factor_norm_conj (T : ℝ) (z : ℂ) :
    ‖diskFactor T (conj z)‖ = ‖diskFactor T z‖ := by
  rw [factor_conj,Complex.norm_conj]

theorem conj_away (hz : z ∈ away T) : conj z ∈ away T := by
  refine ⟨mem_closedBall_zero_iff.mpr ?_,?_⟩
  · rw [Complex.norm_conj]
    exact mem_closedBall_zero_iff.mp hz.1
  · intro he
    have hh := diskFactor_eq_zero.mpr he
    rw [factor_conj,map_eq_zero] at hh
    exact hz.2 (diskFactor_eq_zero.mp hh)

theorem factor_circle (T t : ℝ) :
    diskFactor T (circleMap 0 1 t) =
      circleMap 0 1 t * ((2 * (cos t - cos T) : ℝ) : ℂ) := by
  have hs (x : ℝ) : circleMap 0 1 x + circleMap 0 1 (-x) = ((2 * cos x : ℝ) : ℂ) := by
    rw [← conj_circleMap_zero,Complex.add_conj,circleMap_zero_re,one_mul]
  rw [mul_sub,Complex.ofReal_sub, ← hs t, ← hs T]
  unfold diskFactor
  linear_combination circle_mul_neg T - circle_mul_neg t

theorem factor_circle_norm (T t : ℝ) :
    ‖diskFactor T (circleMap 0 1 t)‖ = ‖diskFactor T (circleMap 0 1 (-t))‖ := by
  rw [← conj_circleMap_zero,factor_norm_conj]

theorem right_cos (hT : T ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo (-T) T) : cos T < cos t := by
  rw [← cos_abs t]
  exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) hT.2.le (abs_lt.mpr ht)

theorem left_cos (hT : T ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo T (2*π-T)) : cos t < cos T := by
  rcases le_total t π with h | h
  · exact cos_lt_cos_of_nonneg_of_le_pi hT.1.le h ht.1
  · rw [← cos_two_pi_sub t]
    exact cos_lt_cos_of_nonneg_of_le_pi hT.1.le (by linarith) (by linarith [ht.2])

theorem circle_away (ht : cos t ≠ cos T) : circleMap 0 1 t ∈ away T := by
  refine ⟨circleMap_mem_closedBall _ zero_le_one _,?_⟩
  intro he
  have hh := diskFactor_eq_zero.mpr he
  rw [factor_circle] at hh
  exact mul_ne_zero (circle_ne_zero t)
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero two_ne_zero (sub_ne_zero.mpr ht))) hh

theorem right_away (hT : T ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo (-T) T) :
    circleMap 0 1 t ∈ away T := circle_away (right_cos hT ht).ne'

theorem left_away (hT : T ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo T (2*π-T)) :
    circleMap 0 1 t ∈ away T := circle_away (left_cos hT ht).ne

theorem sign_right (hT : T ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo (-T) T) :
    circleMap 0 1 t / diskFactor T (circleMap 0 1 t) =
      (‖diskFactor T (circleMap 0 1 (-t))‖ : ℂ)⁻¹ := by
  have hp : 0 < 2*(cos t-cos T) := mul_pos two_pos (sub_pos.mpr (right_cos hT ht))
  rw [factor_circle,norm_diskFactor_circleMap,Real.norm_of_nonneg hp.le]
  field_simp [circle_ne_zero]

theorem sign_left (hT : T ∈ Ioo (0:ℝ) π) (ht : t ∈ Ioo T (2*π-T)) :
    circleMap 0 1 t / diskFactor T (circleMap 0 1 t) =
      -(‖diskFactor T (circleMap 0 1 (-t))‖ : ℂ)⁻¹ := by
  have hn : 2*(cos t-cos T) < 0 := mul_neg_of_pos_of_neg two_pos (sub_neg.mpr (left_cos hT ht))
  rw [factor_circle,norm_diskFactor_circleMap,Real.norm_eq_abs,abs_of_neg hn,Complex.ofReal_neg]
  field_simp [circle_ne_zero]

theorem factor_power_integrable (hT : T ∈ Ioo (0:ℝ) π) (hp : -1 < p) (a b : ℝ) :
    IntervalIntegrable (fun t => ‖diskFactor T (circleMap 0 1 t)‖ ^ p) volume a b := by
  apply (intervalIntegrable_diskFactor hT hp a b).congr
  intro t _
  dsimp only
  rw [factor_circle_norm T t]

theorem factor_product (T : ℝ) (z : ℂ) : diskFactor T z =
    (1 - circleMap 0 1 T * z) * (1 - circleMap 0 1 (-T) * z) := by
  unfold diskFactor
  linear_combination (1-z^2) * circle_mul_neg T

private theorem one_sub_slit {u : ℂ} (hu : ‖u‖ ≤ 1) (hn : 1-u ≠ 0) :
    1-u ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  apply hn
  apply Complex.ext
  · simp only [Complex.sub_re,Complex.one_re,Complex.zero_re]
    have hm := h.1
    rw [Complex.sub_re,Complex.one_re] at hm
    linarith [Complex.re_le_norm u]
  · exact h.2

private theorem root_domain (hz : z ∈ away T) :
    1 - circleMap 0 1 T * z ∈ Complex.slitPlane ∧
    1 - circleMap 0 1 (-T) * z ∈ Complex.slitPlane := by
  have hn := mt diskFactor_eq_zero.mp hz.2
  rw [factor_product] at hn
  have hm (t : ℝ) : ‖circleMap 0 1 t * z‖ ≤ 1 := by
    rw [norm_mul,norm_circleMap_zero,abs_one,one_mul]
    exact mem_closedBall_zero_iff.mp hz.1
  exact ⟨one_sub_slit (hm _) (left_ne_zero_of_mul hn),
    one_sub_slit (hm _) (right_ne_zero_of_mul hn)⟩

/-- The exterior square root in reflected coordinates. -/
def root (T : ℝ) (z : ℂ) : ℂ :=
  Complex.exp ((Complex.log (1 - circleMap 0 1 T * z) +
    Complex.log (1 - circleMap 0 1 (-T) * z)) / 2)

theorem root_zero (T : ℝ) : root T 0 = 1 := by simp [root]

theorem root_ne (T : ℝ) (z : ℂ) : root T z ≠ 0 := Complex.exp_ne_zero _

theorem root_sq (hz : z ∈ away T) : (root T z)^2 = diskFactor T z := by
  obtain ⟨ha,hb⟩ := root_domain hz
  rw [root,sq, ← Complex.exp_add,add_halves,Complex.exp_add,Complex.exp_log
    (Complex.slitPlane_ne_zero ha),Complex.exp_log (Complex.slitPlane_ne_zero hb),factor_product]

theorem root_norm (hz : z ∈ away T) : ‖root T z‖ = Real.sqrt ‖diskFactor T z‖ := by
  rw [← root_sq hz,norm_pow,Real.sqrt_sq (norm_nonneg _)]

theorem root_diff (hz : z ∈ away T) : DifferentiableAt ℂ (root T) z := by
  obtain ⟨ha,hb⟩ := root_domain hz
  exact ((((differentiableAt_const _).sub
    ((differentiableAt_const _).mul differentiableAt_id)).clog ha).add
      (((differentiableAt_const _).sub
        ((differentiableAt_const _).mul differentiableAt_id)).clog hb)).div_const 2 |>.cexp

theorem circle_away_ae (T : ℝ) :
    ∀ᵐ t : ℝ, circleMap 0 1 t ∈ away T := by
  filter_upwards [ae_circleMap_avoid (corners_countable T)] with t ht
  have hh := conj_away (show circleMap 0 1 (-t) ∈ away T from
    ⟨circleMap_mem_closedBall _ zero_le_one _,ht⟩)
  simpa only [conj_circleMap_zero,neg_neg] using hh

theorem shrink_away (hz : z ∈ away T) {ρ : ℝ} (hρ : ρ ∈ Icc (1/2:ℝ) 1) :
    (ρ:ℂ)*z ∈ away T := by
  rcases hρ.2.eq_or_lt with rfl|hr
  · simpa
  · exact ball_subset_away T (dilate_maps ⟨hρ.1,hr⟩ hz.1)

private theorem dist_shrink {x : ℂ} (hz : ‖z‖ = 1) (hx : ‖x‖ = 1)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1/2:ℝ) 1) :
    ‖z - x‖ ≤ 2 * ‖(ρ:ℂ) * z - x‖ := by
  have h0 : 0 ≤ ρ := by linarith [hρ.1]
  have hp : 1-ρ ≤ ‖(ρ:ℂ)*z - x‖ := by
    have hm := norm_sub_norm_le x ((ρ:ℂ)*z)
    rw [norm_sub_rev, hx,norm_mul,Complex.norm_real,Real.norm_of_nonneg h0,hz,mul_one] at hm
    exact hm
  have he : ‖z - (ρ:ℂ)*z‖ = 1-ρ := by
    rw [show z - (ρ:ℂ)*z = ((1-ρ:ℝ):ℂ)*z by push_cast; ring,
      norm_mul,Complex.norm_real,hz,mul_one,Real.norm_of_nonneg (sub_nonneg.mpr hρ.2)]
  have ht := dist_triangle z ((ρ:ℂ)*z) x
  simp only [dist_eq_norm,he] at ht
  linarith

theorem factor_shrink (T : ℝ) (hz : ‖z‖ = 1) {ρ : ℝ} (hρ : ρ ∈ Icc (1/2:ℝ) 1) :
    (1/4:ℝ) * ‖diskFactor T z‖ ≤ ‖diskFactor T ((ρ:ℂ)*z)‖ := by
  have ha := dist_shrink (x := circleMap 0 1 T) hz (by simp) hρ
  have hb := dist_shrink (x := circleMap 0 1 (-T)) hz (by simp) hρ
  rw [diskFactor,diskFactor,norm_mul,norm_mul]
  linarith [mul_le_mul ha hb (norm_nonneg _) (by positivity)]

theorem power_shrink (hz : z ∈ away T) (h1 : ‖z‖ = 1)
    {ρ : ℝ} (hρ : ρ ∈ Icc (1/2:ℝ) 1) (hp : p ≤ 0) :
    ‖diskFactor T ((ρ:ℂ)*z)‖^p ≤ (1/4:ℝ)^p * ‖diskFactor T z‖^p := by
  rw [← Real.mul_rpow (by norm_num) (norm_nonneg _)]
  exact Real.rpow_le_rpow_of_nonpos (mul_pos (by norm_num) (diskFactor_pos hz.2))
    (factor_shrink T h1 hρ) hp

end TetrationEnergy.Single.Contour
