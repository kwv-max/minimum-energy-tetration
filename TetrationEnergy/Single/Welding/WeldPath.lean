import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Real parametrizations of the two sides of the seam. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Filter Topology
open scoped Real BoundedContinuousFunction

abbrev Cb := ℝ →ᵇ ℂ

structure Box where
  lo : ℝ
  hi : ℝ
  width : ℝ
  a : ℝ
  M : ℝ
  ordered : lo ≤ hi
  wide : 0 ≤ width
  pos : 0 < a
  floor : a ≤ Real.exp lo * (1 - width^2/2)
  ceil : Real.exp hi ≤ M

variable {b : Box} {u v : Cb}

def mapsBox (b : Box) (u : ℝ → ℂ) : Prop :=
  ∀ x, b.lo ≤ (u x).re ∧ (u x).re ≤ b.hi ∧ |(u x).im| ≤ b.width

def path (u : ℝ → ℂ) (x : ℝ) := ∫ t in (0:ℝ)..x, exp (u t)

theorem Box.max_pos (b : Box) : 0 < b.M := (Real.exp_pos b.hi).trans_le b.ceil

theorem mapsBox.norm_exp_le {u : ℝ → ℂ} (hu : mapsBox b u) (x : ℝ) : ‖exp (u x)‖ ≤ b.M := by
  rw [norm_exp]
  exact (Real.exp_le_exp.mpr (hu x).2.1).trans b.ceil

theorem mapsBox.im_exp_le {u : ℝ → ℂ} (hu : mapsBox b u) (x : ℝ) :
    |(exp (u x)).im| ≤ b.M * b.width := by
  rw [exp_im,abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul ((Real.exp_le_exp.mpr (hu x).2.1).trans b.ceil)
    (Real.abs_sin_le_abs.trans (hu x).2.2) (abs_nonneg _) b.max_pos.le

theorem mapsBox.re_exp_ge {u : ℝ → ℂ} (hu : mapsBox b u) (x : ℝ) :
    b.a ≤ (exp (u x)).re := by
  rw [exp_re]
  have hp := b.pos.trans_le b.floor
  have hc : 0 ≤ 1-b.width^2/2 := (pos_of_mul_pos_right hp (Real.exp_pos _).le).le
  apply b.floor.trans
  apply mul_le_mul (Real.exp_le_exp.mpr (hu x).1) _ hc (Real.exp_pos _).le
  have hh := sq_le_sq.mpr ((hu x).2.2.trans (le_abs_self _))
  linarith [Real.one_sub_sq_div_two_le_cos (x := (u x).im)]

theorem exp_dist (hu : mapsBox b u) (hv : mapsBox b v) (x : ℝ) :
    ‖exp (u x) - exp (v x)‖ ≤ b.M * ‖u-v‖ := by
  have hc : Convex ℝ {z : ℂ | z.re ≤ b.hi} := convex_halfSpace_le reLm.isLinear _
  refine (hc.norm_image_sub_le_of_norm_deriv_le (C := b.M)
    (fun z _ => Complex.differentiableAt_exp (𝕜 := ℂ)) ?_ (hv x).2.1 (hu x).2.1).trans ?_
  · intro z hz
    rw [Complex.deriv_exp,norm_exp]
    exact (Real.exp_le_exp.mpr hz).trans b.ceil
  · exact mul_le_mul_of_nonneg_left ((u-v).norm_coe_le_norm x) b.max_pos.le

theorem path_deriv (u : Cb) (x : ℝ) : HasDerivAt (path u) (exp (u x)) x :=
  intervalIntegral.integral_hasDerivAt_right
    (u.continuous.cexp.intervalIntegrable _ _) (u.continuous.cexp.stronglyMeasurableAtFilter _ _)
    u.continuous.cexp.continuousAt

theorem path_cont (u : Cb) : Continuous (path u) := continuous_iff_continuousAt.mpr
  fun x => (path_deriv u x).continuousAt

theorem path_sub (u : Cb) (x t : ℝ) :
    path u t - path u x = ∫ r in x..t, exp (u r) :=
  sub_eq_iff_eq_add.mpr (by
    rw [add_comm]
    exact (intervalIntegral.integral_add_adjacent_intervals
      (u.continuous.cexp.intervalIntegrable 0 x)
      (u.continuous.cexp.intervalIntegrable x t)).symm)

theorem path_lower (hu : mapsBox b u) {x t : ℝ} (h : x ≤ t) :
    b.a * (t-x) ≤ (path u t - path u x).re := by
  rw [path_sub,intervalIntegral.integral_of_le h]
  have hi : IntegrableOn (fun r => exp (u r)) (Icc x t) := u.continuous.cexp.integrableOn_Icc
  rw [← integral_Icc_eq_integral_Ioc]
  have hre : (∫ r in Icc x t, (exp (u r)).re) = (∫ r in Icc x t, exp (u r)).re := integral_re hi
  rw [← hre]
  have hh := setIntegral_mono_on (integrableOn_const measure_Icc_lt_top.ne) hi.re
    measurableSet_Icc (fun r _ => hu.re_exp_ge r)
  simpa [Real.volume_real_Icc_of_le h,mul_comm] using hh

theorem path_pair (hu : mapsBox b u) (hv : mapsBox b v) (x t : ℝ) :
    ‖(path u t - path u x) - (path v t - path v x)‖ ≤ b.M * ‖u-v‖ * |t-x| := by
  rw [path_sub,path_sub,← intervalIntegral.integral_sub
    (u.continuous.cexp.intervalIntegrable _ _) (v.continuous.cexp.intervalIntegrable _ _)]
  exact intervalIntegral.norm_integral_le_of_norm_le_const fun r _ => exp_dist hu hv r

/-- Sign correction puts both halves in the right half-plane. -/
def flip (r : ℝ) (z : ℂ) : ℂ := if 0 ≤ r then z else -z

@[simp] theorem norm_flip (r : ℝ) (z : ℂ) : ‖flip r z‖ = ‖z‖ := by
  unfold flip; split <;> simp

theorem flip_sub (r : ℝ) (z w : ℂ) : flip r z - flip r w = flip r (z-w) := by
  unfold flip; split <;> ring

def jump (u : ℝ → ℂ) (x y r : ℝ) :=
  flip r (path u (x+r) - path u x + (y:ℂ)*I)

theorem jump_re (hu : mapsBox b u) (x y r : ℝ) :
    b.a * |r| ≤ (jump u x y r).re := by
  unfold jump flip
  split
  next hr =>
    simpa [abs_of_nonneg hr] using path_lower hu (show x ≤ x+r by linarith)
  next hr =>
    have hh := path_lower hu (show x+r ≤ x by linarith)
    simp only [sub_re] at hh
    simp [abs_of_neg (lt_of_not_ge hr)]
    linarith

theorem jump_pair (hu : mapsBox b u) (hv : mapsBox b v) (x y r : ℝ) :
    ‖jump u x y r - jump v x y r‖ ≤ b.M * ‖u-v‖ * |r| := by
  rw [jump,jump,flip_sub,norm_flip,add_sub_add_right_eq_sub]
  simpa only [add_sub_cancel_left] using path_pair hu hv x (x+r)

end TetrationEnergy.Single.Weld
