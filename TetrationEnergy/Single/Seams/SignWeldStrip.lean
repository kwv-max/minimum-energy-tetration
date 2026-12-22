import TetrationEnergy.Single.Seams.SignWeld
import TetrationEnergy.Single.Welding.WeldStrips
import TetrationEnergy.Single.Fixed.FixedPoint
import Mathlib.Analysis.Complex.PhragmenLindelof

/-!
# Real bounds from the seam

The logarithm of the derivative is given by the original integral field
on the inverse chart. Subtract a linear harmonic function before applying
Phragmén–Lindelöf to get the affine interpolation in the strip.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Filter Topology Real Fixed Warp
open Complex (I)
variable {u : Cb} {L c A B l r M : ℝ} {z : ℂ} {F : ℂ → ℂ}

theorem strip_interpolate (hl : l < r) (hb : 0 ≤ B)
    (hd : DifferentiableOn ℂ F (flat l r)) (hc : ContinuousOn F (closedFlat l r))
    (hm : ∀ w ∈ flat l r, (F w).re ≤ M)
    (h₁ : ∀ w : ℂ, w.im = l → (F w).re ≤ A+B*(r-l))
    (h₂ : ∀ w : ℂ, w.im = r → (F w).re ≤ A)
    (hz : z ∈ closedFlat l r) : (F z).re ≤ A+B*(r-z.im) := by
  let G := fun w : ℂ => Complex.exp (F w - (B:ℂ)*I*w)
  have hg : DiffContOnCl ℂ G (Complex.im ⁻¹' Ioo l r) := by
    refine ⟨(hd.sub (by fun_prop)).cexp,?_⟩
    have hsc : closure (Complex.im ⁻¹' Ioo l r) ⊆ closedFlat l r :=
      closure_minimal (flat_subset _ _) (flat_closed _ _)
    exact ((hc.mono hsc).sub (by fun_prop)).cexp
  have he (w) : ‖G w‖ = exp ((F w).re+B*w.im) := by
    simp [G,Complex.norm_exp,Complex.mul_re,Complex.mul_im]
  have hh : ‖G z‖ ≤ exp (A+B*r) := by
    refine PhragmenLindelof.horizontal_strip hg
      ⟨0,div_pos pi_pos (sub_pos.mpr hl),0,?_⟩ ?_ ?_ hz.1 hz.2
    · rw [Asymptotics.isBigO_iff]
      refine ⟨exp (M+B*r),?_⟩
      rw [eventually_inf_principal]
      apply Eventually.of_forall
      intro w hw
      have hy : w.im ∈ Ioo l r := hw
      simp only [he,zero_mul,exp_zero,norm_one,mul_one,exp_le_exp]
      exact add_le_add (hm _ hw) (mul_le_mul_of_nonneg_left hy.2.le hb)
    · intro w hw
      rw [he,exp_le_exp,hw]
      linarith only [h₁ w hw]
    · intro w hw
      rw [he,exp_le_exp,hw]
      exact add_le_add (h₂ w hw) le_rfl
  rw [he,exp_le_exp] at hh
  linarith only [hh]

/-- The actual logarithm of the derivative of the outside inverse map. -/
def stripH (L : ℝ) (u : Cb) (c : ℝ) (w : ℂ) :=
  translate c (planeH L (h₀ L) 1 u) (χ L u c w)

namespace Outside

variable (p : Outside L u c)
include p

theorem stripH_cont (h : Certificate L) :
    ContinuousOn (stripH L u c) (closedFlat (θ L) (2*π)) :=
  (planeH_cont h p.solved.1 _ _).comp_continuousOn
    ((p.vert.chi_continuous p.edges).sub continuousOn_const)

theorem stripH_space (hz : z ∈ flat (θ L) (2*π)) :
    χ L u c z - (c:ℂ)*I ∈ domain u 1 := by
  rw [← outer_domain,translate_mem,move_upper]
  exact (p.vert.chi_spec p.edges.covers hz).1

theorem stripH_diff (h : Certificate L) (hz : z ∈ flat (θ L) (2*π)) :
    DifferentiableAt ℂ (stripH L u c) z :=
  (planeH_diff h p.solved.1 abs_one (p.stripH_space hz)).comp (f := fun w => χ L u c w - (c:ℂ)*I) z
    ((p.vert.chi_analytic p.edges.covers _ hz).differentiableAt.sub_const _)

theorem stripH_analytic (h : Certificate L) : AnalyticOnNhd ℂ (stripH L u c) (flat (θ L) (2*π)) :=
  (show DifferentiableOn ℂ (stripH L u c) (flat (θ L) (2*π)) from
    fun _ hz => (p.stripH_diff h hz).differentiableWithinAt).analyticOnNhd (flat_open _ _)

theorem stripH_rough (h : Certificate L) (hz : z ∈ flat (θ L) (2*π)) :
    (stripH L u c z).re ∈ Icc 0 0.47 := by
  have he := planeH_bounds h p.solved.1 abs_one (outer_bounds h)
    (z := χ L u c z - (c:ℂ)*I) (Ioo_subset_Icc_self (p.stripH_space hz))
  norm_num [outer] at he ⊢
  exact he.1

theorem stripH_top (x : ℝ) : stripH L u c (point x (2*π)) = u x := by
  have hh := planeH_at p.solved.1 L (h₀ L) 1 x 0
  rw [← step,p.solved.2,atFiber,Complex.ofReal_zero,zero_mul,sub_zero] at hh
  rw [stripH,translate,p.path_eq,add_sub_cancel_right,hh]

theorem stripH_bottom (x : ℝ) :
    stripH L u c (point (g L x) (θ L)) = u x + J L x := by
  have he := p.seam x
  rw [p.path_eq] at he
  have hs : χ L u c (point (g L x) (θ L)) - (c:ℂ)*I = atFiber u x (2*π*1) := by
    unfold atFiber
    push_cast
    linear_combination -he
  rw [stripH,translate,hs,planeH_at p.solved.1,H_jump _ _ abs_one,← step,p.solved.2]

theorem path_rise (h : Certificate L) {x : ℝ} (hx : 0 < x) :
    π < (χ L u c (point (-x) π)).im :=
  p.solved.pole_height h (p.vert.chi_analytic p.edges.covers) p.inverse_deriv p.normalize hx

theorem tau_min (h : Certificate L) (x : ℝ) : tau u c 0 ≤ tau u c x :=
  p.solved.tau_ge h c x

private theorem stripH_top' (hz : z.im = 2*π) : stripH L u c z = u z.re := by
  simpa only [← hz,point_parts] using p.stripH_top z.re

private theorem stripH_bottom' (h : Certificate L) (hz : z.im = θ L) :
    ∃ x, stripH L u c z = u x + J L x := by
  obtain ⟨x,hx⟩ := h.g_bijective.2 z.re
  exact ⟨x,by simpa only [hx,← hz,point_parts] using p.stripH_bottom x⟩

/-- A14 in the whole closed strip, with A the upper bound for the
corrected boundary value Re u(t) + J(t)/2. -/
theorem stripH_upper (h : Certificate L)
    (ha : ∀ t, (u t).re ≤ A-J L t/2) (hz : z ∈ closedFlat (θ L) (2*π)) :
    (stripH L u c z).re ≤ A + (J L 0/2 / D L)*(2*π-z.im) := by
  have ht : θ L < 2*π := by linarith only [h.theta.2,pi_gt_three]
  have hD : 0 < D L := sub_pos.mpr ht
  apply strip_interpolate ht (div_nonneg (half_pos (h.J_pos _)).le hD.le)
    (p.stripH_analytic h).differentiableOn (p.stripH_cont h)
    (fun _ hw => (p.stripH_rough h hw).2) _ _ hz
  · intro w hw
    obtain ⟨t,he⟩ := p.stripH_bottom' h hw
    change _ ≤ A + _*D L
    rw [he,Complex.add_re,Complex.ofReal_re,div_mul_cancel₀ _ hD.ne']
    linarith only [ha t,(h.J_bounds t).2.1]
  · intro w hw
    rw [p.stripH_top' hw]
    linarith only [ha w.re,h.J_pos w.re]

/-- No loss in passing from both boundary lines to a bound on the real
part in the whole strip. -/
theorem stripH_centered (h : Certificate L)
    (ha : ∀ t, A-J L t/2 ≤ (u t).re) (hb : ∀ t, (u t).re ≤ B-J L t/2)
    (hz : z ∈ closedFlat (θ L) (2*π)) :
    |(stripH L u c z).re-(A+B)/2| ≤ (B-A+J L 0)/2 := by
  have ht : θ L < 2*π := by linarith only [h.theta.2,pi_gt_three]
  have hD : 0 < D L := sub_pos.mpr ht
  have hu' := p.stripH_upper h hb hz
  have hr : (J L 0 / 2 / D L) * (2*π-z.im) ≤ J L 0/2 := by
    have hd : 2*π-z.im ≤ D L := sub_le_sub_left hz.1 _
    exact (mul_le_mul_of_nonneg_left hd (div_nonneg (half_pos (h.J_pos _)).le hD.le)).trans_eq
      (div_mul_cancel₀ _ hD.ne')
  have hl : (-stripH L u c z).re ≤ -(A-J L 0/2) + 0*(2*π-z.im) := by
    apply strip_interpolate (F := fun w => -stripH L u c w) ht le_rfl
      (p.stripH_analytic h).differentiableOn.neg (p.stripH_cont h).neg
      (M := 0) _ _ _ hz
    · intro w hw
      rw [Complex.neg_re]
      exact neg_nonpos.mpr (p.stripH_rough h hw).1
    · intro w hw
      obtain ⟨t,he⟩ := p.stripH_bottom' h hw
      rw [he,Complex.neg_re,Complex.add_re,Complex.ofReal_re]
      linarith only [ha t,h.J_pos t,h.J_pos 0]
    · intro w hw
      rw [p.stripH_top' hw,Complex.neg_re]
      linarith only [ha w.re,(h.J_bounds w.re).2.1]
  rw [Complex.neg_re] at hl
  rw [abs_le]
  constructor <;> linarith only [hl,hu',hr]

end Outside

end TetrationEnergy.Single.Weld
