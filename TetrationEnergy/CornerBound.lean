import TetrationEnergy.SecondDerivative
import Mathlib.Analysis.Complex.Liouville

/-! 꼭짓점에서 고정된 반지름을 요구하지 않는 코시 추정. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.RealScale
open Filter Topology Metric Set

/-- z마다 반지름과 일차식을 다르게 잡아도 된다.
R은 G에서 일차식을 뺀 함수의 국소 연장이다. -/
def LocalRemainder (G : ℂ → ℂ) (z : ℂ) (C : ℝ) : Prop :=
  ∃ (r : ℝ) (a b : ℂ) (R : ℂ → ℂ), 0 < r ∧ DiffContOnCl ℂ R (ball z r) ∧
    (∀ w ∈ sphere z r, ‖R w‖ ≤ C * r ^ 2) ∧
    (G =ᶠ[𝓝 z] fun w => R w + (a * w + b))

theorem second_of_remainder {G : ℂ → ℂ} {z : ℂ} {C : ℝ} (h : LocalRemainder G z C) :
    ‖deriv (deriv G) z‖ ≤ 2 * C := by
  obtain ⟨r, a, b, R, hr, hd, hb, he⟩ := h
  have hd' : deriv G =ᶠ[𝓝 z] fun w => deriv R w + a := by
    filter_upwards [he.deriv, ball_mem_nhds z hr] with w hw hw'
    have hR := (hd.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds hw')).hasDerivAt
    have ha : HasDerivAt (fun t : ℂ => a * t + b) a w := by
      simpa using ((hasDerivAt_id' w).const_mul a).add_const b
    exact hw.trans (hR.add ha).deriv
  have hdd := ((hd.differentiableOn.deriv isOpen_ball).differentiableAt
    (ball_mem_nhds z hr)).hasDerivAt
  rw [hd'.deriv_eq, (hdd.add_const a).deriv]
  have ht := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le 2 hr hd hb
  rw [show (2 : ℕ).factorial = 2 by decide, Nat.cast_ofNat,
      show (2 : ℝ) * (C * r ^ 2) / r ^ 2 = 2 * C by field_simp] at ht
  simpa only [iteratedDeriv_succ, iteratedDeriv_zero] using ht

/-- 좌표 P 주위에서 반지름 c |z-P|인 원판으로 연장되면 이차 나머지 상한을 옮긴다. -/
theorem corner_remainder {G R : ℂ → ℂ} {z P a b : ℂ} {C c : ℝ}
    (hne : z ≠ P) (hc : 0 < c) (hC : 0 ≤ C)
    (hd : DiffContOnCl ℂ R (ball z (c * dist z P)))
    (hb : ∀ w ∈ sphere z (c * dist z P), ‖R w‖ ≤ C * dist w P ^ 2)
    (he : G =ᶠ[𝓝 z] fun w => R w + (a * w + b)) :
    LocalRemainder G z (C * ((1 + c) / c) ^ 2) := by
  refine ⟨c * dist z P, a, b, R, mul_pos hc (dist_pos.mpr hne), hd, ?_, he⟩
  intro w hw
  have hw' : dist w z = c * dist z P := mem_sphere.mp hw
  have ht : dist w P ≤ (1+c) * dist z P := by
    rw [add_mul, one_mul, add_comm, ← hw']
    exact dist_triangle _ _ _
  refine (hb w hw).trans ((mul_le_mul_of_nonneg_left (pow_le_pow_left₀ dist_nonneg ht 2) hC).trans ?_)
  exact le_of_eq (by field_simp)

theorem second_of_disks (M : RealMultiOrderModel ℝ) {G : ℂ → ℂ} {C : ℝ}
    (hd : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ G (ball (x : ℂ) M.Y))
    (hr : ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ ball (x : ℂ) M.Y, LocalRemainder G z C) :
    SecondBound M G (2*C) := fun x hx =>
  ⟨((hd x hx).deriv isOpen_ball).deriv isOpen_ball,
    fun z hz => second_of_remainder (hr x hx z hz)⟩

end TetrationEnergy.RealScale
