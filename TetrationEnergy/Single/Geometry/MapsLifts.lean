import TetrationEnergy.Single.Geometry.MapsDisk

/-!
# The three lifts of the disk

The interior charts differ by a vertical translation through 2π.
For the exterior use the reciprocal variable q = 1/w, so the lifted
strip runs in the opposite direction. In particular q = 0 lifts to iπ.
-/
noncomputable section
namespace TetrationEnergy.Single.Maps
open Set Filter Topology Metric Real Warp
open Complex (I)
open scoped ComplexConjugate
variable {T : ℝ} {w z v : ℂ}

def level (T : ℝ) : ℂ := ((T+π : ℝ) : ℂ) * I

def liftX (T : ℝ) (w : ℂ) := logParam T w + level T
def liftY (T : ℝ) (w : ℂ) := logParam T w + (((T-π : ℝ) : ℂ) * I)
def liftZ (T : ℝ) (w : ℂ) := level T - logParam T w

@[simp] theorem level_re (T : ℝ) : (level T).re = 0 := by simp [level]
@[simp] theorem level_im (T : ℝ) : (level T).im = T+π := by simp [level]

theorem liftX_eq (T : ℝ) (w : ℂ) : liftX T w = liftY T w + 2 * π * I := by
  unfold liftX liftY level
  push_cast
  ring

theorem liftX_zero (hT : T ∈ Ioo (0 : ℝ) π) :
    liftX T 0 = ((π + 2*T : ℝ) : ℂ)*I := by
  rw [liftX, logParam_zero hT, level]
  push_cast
  ring

theorem liftZ_zero (hT : T ∈ Ioo (0 : ℝ) π) : liftZ T 0 = π*I := by
  rw [liftZ, logParam_zero hT, level]
  push_cast
  ring

theorem liftX_reflect (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    liftX T (conj w) = -conj (liftX T w) := by
  simp [liftX, level, logParam_reflect hT hw, add_comm]

theorem liftX_analytic (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    AnalyticAt ℂ (liftX T) w := (logParam_analytic hT hw).add analyticAt_const

theorem liftZ_analytic (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    AnalyticAt ℂ (liftZ T) w := analyticAt_const.sub (logParam_analytic hT hw)

theorem liftX_regular (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    deriv (liftX T) w ≠ 0 := by
  have h := ((logParam_analytic hT hw).differentiableAt.hasDerivAt.add_const (level T)).deriv
  exact h.trans_ne (logParam_regular hT hw)

theorem liftZ_deriv (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    deriv (liftZ T) w = -deriv (logParam T) w :=
  ((logParam_analytic hT hw).differentiableAt.hasDerivAt.const_sub (level T)).deriv

theorem liftX_away (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    liftX T w ∈ closedFlat (T+π) (T+2*π) := by
  have h := logParam_mem hT hw
  simp only [closedFlat, liftX, Complex.add_im, level_im, mem_setOf_eq, mem_Icc]
  constructor <;> linarith [h.1, h.2]

theorem liftY_away (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    liftY T w ∈ closedFlat (T-π) T := by
  have h := logParam_mem hT hw
  simp only [closedFlat, liftY, Complex.add_im, Complex.mul_I_im, Complex.ofReal_re,
    mem_setOf_eq, mem_Icc]
  constructor <;> linarith [h.1, h.2]

theorem liftZ_away (hT : T ∈ Ioo (0 : ℝ) π) (hw : w ∈ away T) :
    liftZ T w ∈ closedFlat T (T+π) := by
  have h := logParam_mem hT hw
  simp only [closedFlat, liftZ, Complex.sub_im, level_im, mem_setOf_eq, mem_Icc]
  constructor <;> linarith [h.1, h.2]

theorem liftZ_inj (hT : T ∈ Ioo (0 : ℝ) π) : InjOn (liftZ T) (away T) := by
  intro x hx y hy he
  have ht : logParam T x = logParam T y := sub_right_injective he
  exact (chi_logParam hT hx).symm.trans ((congrArg (Strip.chi T) ht).trans (chi_logParam hT hy))

theorem liftX_bij (hT : T ∈ Ioo (0 : ℝ) π) :
    BijOn (liftX T) disk (flat (T+π) (T+2*π)) := by
  refine ⟨?_, fun _ hx _ hy he => (logParam_bij hT).injOn hx hy (add_right_cancel he), ?_⟩
  · intro w hw
    have h := logParam_open hT hw
    simp only [liftX, flat, mem_setOf_eq, Complex.add_im, level_im, mem_Ioo]
    constructor <;> linarith [h.1, h.2]
  · intro v hv
    have hm : v - level T ∈ Strip.openStrip := by
      simp only [Strip.openStrip, mem_setOf_eq, Complex.sub_im, level_im, mem_Ioo]
      constructor <;> linarith [hv.1, hv.2]
    obtain ⟨w, hw, he⟩ := (logParam_bij hT).surjOn hm
    exact ⟨w, hw, by rw [liftX, he, sub_add_cancel]⟩

theorem liftY_bij (hT : T ∈ Ioo (0 : ℝ) π) :
    BijOn (liftY T) disk (flat (T-π) T) := by
  refine ⟨?_, fun _ hx _ hy he => (logParam_bij hT).injOn hx hy (add_right_cancel he), ?_⟩
  · intro w hw
    have h := logParam_open hT hw
    simp only [liftY, flat, mem_setOf_eq, Complex.add_im, Complex.mul_I_im,
      Complex.ofReal_re, mem_Ioo]
    constructor <;> linarith [h.1, h.2]
  · intro v hv
    have hm : v - ((T-π : ℝ):ℂ)*I ∈ Strip.openStrip := by
      simp only [Strip.openStrip, mem_setOf_eq, Complex.sub_im, Complex.mul_I_im,
        Complex.ofReal_re, mem_Ioo]
      constructor <;> linarith [hv.1, hv.2]
    obtain ⟨w, hw, he⟩ := (logParam_bij hT).surjOn hm
    exact ⟨w, hw, by rw [liftY, he, sub_add_cancel]⟩

theorem liftZ_side (hT : T ∈ Ioo (0 : ℝ) π)
    (hw : w ∈ sphere (0 : ℂ) 1 \ corners T) :
    liftZ T w = if w.re < cos T then liftX T (conj w) else liftY T (conj w) := by
  have hm : w ∈ away T := ⟨sphere_subset_closedBall hw.1, hw.2⟩
  have h := logParam_arc hT hw
  simp only [liftZ, liftX, liftY, logParam_reflect hT hm]
  split <;> rename_i hs
  · rw [if_pos hs] at h
    apply Complex.ext <;> simp [h]
  · rw [if_neg hs] at h
    apply Complex.ext <;> simp [h]

theorem outerZ_eq (T : ℝ) (v : ℂ) : Contour.outerZ T v = Strip.chi T (level T - v) := by
  have h : Complex.exp (level T - v) = (Contour.outerU T v)⁻¹ := by
    rw [Contour.outerU, add_comm π T, ← Complex.exp_neg, neg_sub, level]
  have hn : Contour.outerU T v ≠ 0 := Complex.exp_ne_zero _
  rw [Contour.outerZ, Contour.recip, Strip.chi, h,
    ← mul_div_mul_right (a T - (Contour.outerU T v)⁻¹) _ hn, sub_mul, sub_mul,
    inv_mul_cancel₀ hn, one_mul, mul_assoc, inv_mul_cancel₀ hn, mul_one,
    ← neg_sub _ (1 : ℂ), ← neg_sub _ (a T), neg_div_neg_eq]

theorem outerZ_away (hT : T ∈ Ioo (0 : ℝ) π) (hv : v ∈ closedFlat T (T+π)) :
    Contour.outerZ T v ∈ away T := by
  rw [outerZ_eq]
  apply Strip.chi_mem_away hT
  simp only [Strip.closedStrip, mem_setOf_eq, Complex.sub_im, level_im, mem_Icc]
  constructor <;> linarith [hv.1, hv.2]

theorem liftZ_outerZ (hT : T ∈ Ioo (0 : ℝ) π) (hv : v ∈ closedFlat T (T+π)) :
    liftZ T (Contour.outerZ T v) = v := by
  have hz : level T - v ∈ Strip.closedStrip := by
    simp only [Strip.closedStrip, mem_setOf_eq, Complex.sub_im, level_im, mem_Icc]
    constructor <;> linarith [hv.1, hv.2]
  rw [liftZ, outerZ_eq, logParam_chi hT hz, sub_sub_cancel]

theorem liftZ_bij (hT : T ∈ Ioo (0 : ℝ) π) :
    BijOn (liftZ T) (away T) (closedFlat T (T+π)) :=
  ⟨fun _ hw => liftZ_away hT hw, liftZ_inj hT,
    fun _ hv => ⟨_, outerZ_away hT hv, liftZ_outerZ hT hv⟩⟩

end TetrationEnergy.Single.Maps
