import TetrationEnergy.Single.Contour.ContourStrip
import TetrationEnergy.Single.Warp.WarpCore
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-!
# Cauchy bounds for the lifted segment

This transfers the two derivative bounds from the analytic approximation
to χ′ on the horizontal axis. The normalization and reflection are those
of the strip inverse. Reflection supplies both the real slope and the
vanishing real part of the second derivative at iπ.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Real Fixed Metric Filter Topology
open Complex (I)
open scoped ComplexConjugate
variable {L t : ℝ} {χ b : ℂ → ℂ}

private def reflect (f : ℂ → ℂ) (z : ℂ) := (conj ∘ f ∘ conj) (-z)

private theorem reflect_deriv (f : ℂ → ℂ) : deriv (reflect f) = -reflect (deriv f) := by
  funext z
  unfold reflect
  rw [deriv_comp_neg,deriv_conj_conj]
  rfl

private theorem reflect_value (f : ℂ → ℂ) : reflect f (axis 0) = conj (f (axis 0)) := by
  simp [reflect,axis]

theorem axis_reflection (h : ∀ᶠ z in 𝓝 (axis 0), χ (-conj z) = -conj (χ z)) :
    deriv χ (axis 0) = ((deriv χ (axis 0)).re:ℂ) ∧
    (deriv (deriv χ) (axis 0)).re = 0 := by
  have he : χ =ᶠ[𝓝 (axis 0)] -reflect χ := by
    filter_upwards [h] with z hz
    simp [reflect,hz]
  have hd : deriv χ =ᶠ[𝓝 (axis 0)] reflect (deriv χ) := by
    have hh : deriv (-reflect χ) = reflect (deriv χ) := by
      have hh : deriv (-reflect χ) = -deriv (reflect χ) := deriv.neg'
      rw [hh,reflect_deriv,neg_neg]
    exact he.deriv.trans (EventuallyEq.of_eq hh)
  have h₁ := hd.eq_of_nhds
  have h₂ := hd.deriv_eq
  rw [reflect_value] at h₁
  rw [reflect_deriv,Pi.neg_apply,reflect_value] at h₂
  constructor
  · apply Complex.ext
    · simp
    · have hi := congrArg Complex.im h₁
      simp only [Complex.conj_im] at hi
      rw [Complex.ofReal_im]
      linarith only [hi]
  · have hr := congrArg Complex.re h₂
    rw [Complex.neg_re,Complex.conj_re] at hr
    linarith only [hr]

theorem axis_disk (h : Certificate L) (t : ℝ) :
    closedBall (axis t) 1.75 ⊆ Warp.flat (θ L) (2*π) := by
  intro z hz
  have hi := (Complex.abs_im_le_norm _).trans (mem_closedBall_iff_norm.mp hz)
  rw [Complex.sub_im,axis,Complex.add_im,Complex.neg_im,Complex.ofReal_im,Complex.mul_I_im,
    Complex.ofReal_re,neg_zero,zero_add,abs_le] at hi
  exact ⟨by linarith only [hi.1,h.strip.2.2],by linarith only [hi.2,pi_gt_three]⟩

/-- Inputs for the derivative check of the analytic approximation b to χ′. -/
structure PoleFit (L : ℝ) (χ b : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ b (Warp.flat (θ L) (2*π))
  error : ∀ z ∈ Warp.flat (θ L) (2*π), ‖deriv χ z - b z‖ ≤ 0.0029
  first : ∀ t ∈ Icc (0:ℝ) 5, ‖deriv b (axis t)‖ + 0.0029/1.75 ≤ 0.05
  second : ∀ t ∈ Icc (0:ℝ) 5, ‖deriv (deriv b) (axis t)‖ + 2*0.0029/1.75^2 ≤ 0.03

theorem PoleFit.cauchy (h : PoleFit L χ b) (p : Certificate L)
    (ha : AnalyticOnNhd ℂ χ (Warp.flat (θ L) (2*π))) (t : ℝ) (n : ℕ) :
    ‖iteratedDeriv n (deriv χ) (axis t)‖ ≤
      ‖iteratedDeriv n b (axis t)‖ + n.factorial*0.0029/1.75^n := by
  have hm := axis_disk p t
  have ht := hm (mem_closedBall_self (by norm_num))
  have hf : DiffContOnCl ℂ (deriv χ - b) (ball (axis t) 1.75) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball _ (by norm_num : (1.75:ℝ) ≠ 0)]
    exact fun z hz => ((ha z (hm hz)).deriv.sub (h.analytic z (hm hz))).differentiableAt.differentiableWithinAt
  have hc := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n
    (by norm_num : (0:ℝ) < 1.75) hf (fun z hz => h.error z (hm (sphere_subset_closedBall hz)))
  rw [iteratedDeriv_sub (ha _ ht).deriv.contDiffAt (h.analytic _ ht).contDiffAt] at hc
  exact (norm_le_norm_sub_add _ _).trans (by rw [add_comm]; exact add_le_add le_rfl hc)

theorem PoleFit.lift (h : PoleFit L χ b) (p : Certificate L)
    (ha : AnalyticOnNhd ℂ χ (Warp.flat (θ L) (2*π)))
    (hr : ∀ z ∈ Warp.closedFlat (θ L) (2*π), χ (-conj z) = -conj (χ z))
    (hz : χ (Warp.point 0 π) = Warp.point 0 π) : PoleLift (deriv χ (axis 0)).re χ := by
  have hf : ∀ᶠ z in 𝓝 (axis 0), χ (-conj z) = -conj (χ z) := by
    filter_upwards [closedBall_mem_nhds (axis 0) (by norm_num : (0:ℝ) < 1.75)] with z hz
    exact hr _ (Ioo_subset_Icc_self (axis_disk p 0 hz))
  obtain ⟨h₁,h₂⟩ := axis_reflection hf
  refine ⟨fun u _ => ha _ (axis_disk p u (mem_closedBall_self (by norm_num))),
    by simpa [axis,Warp.point] using hz,h₁,h₂,?_,?_⟩
  · intro u hu
    apply le_trans _ (h.first u hu)
    simpa only [iteratedDeriv_one,Nat.factorial_one,Nat.cast_one,one_mul,pow_one] using
      h.cauchy p ha u 1
  · intro u hu
    apply le_trans _ (h.second u hu)
    have hc := h.cauchy p ha u 2
    rw [iteratedDeriv_succ,iteratedDeriv_one,iteratedDeriv_succ,iteratedDeriv_one] at hc
    norm_num [Nat.factorial] at hc ⊢
    exact hc

end TetrationEnergy.Single.Contour
