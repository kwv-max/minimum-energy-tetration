import TetrationEnergy.Single.Welding.WeldProfiles

/-! Geometric parameters and real integration along the actual strip axis. -/
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Fixed Warp Complex MeasureTheory
open scoped Real ComplexConjugate

variable {L c y x : ℝ} {u : Cb}

def spanT (L : ℝ) (u : Cb) (c : ℝ) :=
  ((χ L u c (point 0 (π+2*θ L))).im - π)/2
def midS (L : ℝ) (u : Cb) (c : ℝ) :=
  vertical (Φ L u c) 0 (π+spanT L u c)
def d₀ (L : ℝ) (u : Cb) (c : ℝ) := (deriv (χ L u c) (point 0 π)).re
def kappa (L : ℝ) (u : Cb) (c : ℝ) := Y L * d₀ L u c / Real.sin (spanT L u c)

theorem pi_flat (h : Certificate L) : point 0 π ∈ flat (θ L) (2*π) := by
  change (point 0 π).im ∈ Ioo _ _
  rw [point_im]
  constructor <;> linarith only [h.theta_mem.1,h.theta_mem.2,Real.pi_pos]

theorem span_flat (h : Certificate L) : point 0 (π+2*θ L) ∈ flat (θ L) (2*π) := by
  change (point 0 (π+2*θ L)).im ∈ Ioo _ _
  rw [point_im]
  constructor <;> linarith only [h.theta_mem.1,h.theta_mem.2,Real.pi_pos]

namespace Outside
variable (p : Outside L u c) (h : Certificate L)
include p

theorem tau_zero : tau u c 0 = c-2*π := by
  have hh := (path_seam p.solved.1).parameter_left 0
  rw [path_re_zero] at hh
  rw [tau,move,bottom,hh,show path u 0 = 0 by simp [path],zero_im]
  ring

theorem upper_zero : upper (tau u c) 0 = c := by
  rw [upper,p.tau_zero]
  ring

include h

theorem planeH_axis (y : ℝ) :
    planeH L (h₀ L) 1 u (atFiber u 0 y) = (axial L u y:ℂ) := by
  have hz : (atFiber u 0 y).re = 0 := by simp [atFiber,path_re_zero]
  exact Complex.ext (by rw [planeH_at p.solved.1,ofReal_re,axial])
    (by rw [ofReal_im]; exact p.solved.planeH_zero h hz)

omit p h in
theorem fiber_sub (y : ℝ) :
    point 0 (c-y) - (c:ℂ)*I = atFiber u 0 y := by
  simp only [point,ofReal_zero,ofReal_sub,atFiber,show path u 0 = 0 by simp [path]]
  ring

theorem vertical_formula (y : ℝ) : vertical (Φ L u c) 0 (c-y) =
    2*π - ∫ t in (0:ℝ)..y, Real.exp (-axial L u t) := by
  have hv (t : ℝ) : vector L (h₀ L) 1 u (atFiber u 0 t) =
      (Real.exp (-axial L u t) : ℂ) := by
    rw [vector,p.planeH_axis h,ofReal_exp,ofReal_neg]
  have hh := primitive_atFiber p.solved.1 abs_one (vector L (h₀ L) 1 u) (point 0 (2*π)) 0 y
  simp only [one_mul,ofReal_one,mul_one,ofReal_zero,zero_add,hv,
    intervalIntegral.integral_ofReal] at hh
  rw [vertical,Φ,translate,fiber_sub,outerSigma,sigma,hh,sub_im,point_im]
  simp [mul_im]

theorem span_point :
    χ L u c (point 0 (π+2*θ L)) = point 0 (π+2*spanT L u c) := by
  have hr := p.reflect _ (flat_subset _ _ (span_flat h))
  have hs (y : ℝ) : -conj (point 0 y) = point 0 y := by simp [point]
  rw [hs] at hr
  apply Complex.ext
  · rw [point_re]
    have ht := congrArg Complex.re hr
    rw [neg_re,conj_re] at ht
    linarith only [ht]
  · rw [point_im,spanT]; ring

theorem peak : d₀ L u c = Real.exp (axial L u (π+tau u c 0)) := by
  rw [d₀,p.inverse_deriv _ (pi_flat h),p.normalize,translate]
  have hf := fiber_sub (u := u) (c := c) (π+tau u c 0)
  rw [show c-(π+tau u c 0) = π by rw [p.tau_zero];ring] at hf
  rw [hf,p.planeH_axis h,← ofReal_exp,ofReal_re]

end Outside
end TetrationEnergy.Single.Weld
