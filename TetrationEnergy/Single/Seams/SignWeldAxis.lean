import TetrationEnergy.Single.Seams.SignWeldValues
import TetrationEnergy.Single.Contour.ContourAxis
import TetrationEnergy.Single.Welding.WeldMeasure

/-! The actual inverse satisfies the Taylor inequalities of §7. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Real Filter Topology Fixed Contour Warp
open Complex (I)
open scoped ComplexConjugate
variable {L c A B C a b K M M₂ M₃ r s : ℝ} {u : Cb}

namespace Outside
variable (p : Outside L u c)
include p

theorem axis_symm (h : Certificate L) :
    deriv (χ L u c) (axis 0) = (d₀ L u c:ℂ) ∧
    (deriv (deriv (χ L u c)) (axis 0)).re = 0 := by
  rw [d₀,show point 0 π = axis 0 by simp [point,axis]]
  apply axis_reflection
  filter_upwards [(flat_open _ _).mem_nhds (axis_flat h 0)] with z hz
  exact p.reflect _ (flat_subset _ _ hz)

theorem axis_left (h : Certificate L) {t : ℝ} (ht : 0 < t) :
    (χ L u c (axis t)).re < 0 := by
  have hm : π ∈ Ioo (θ L) (2*π) :=
    ⟨by linarith only [h.theta.2,pi_gt_three],by linarith only [pi_pos]⟩
  have he := (p.solved.inverse_row h (χ := χ L u c) (c := c) (y := π)
    (fun _ => p.vert.chi_analytic p.edges.covers _ (point_flat.mpr hm))
    (fun _ => p.inverse_deriv _ (point_flat.mpr hm)) (by simp [p.normalize])).1
  have he' := he (neg_neg_of_pos ht)
  simp only [p.normalize,point_re] at he'
  simpa only [point,Complex.ofReal_neg,axis] using he'

theorem axis_bounds (h : Certificate L) (q : StripBounds L u c A B C K a b M M₂ M₃)
    (hk : 0 ≤ K) (hi : K*M ≤ 5.5*r) (h₂ : M₂ ≤ 2*r) (h₃ : M₃ ≤ 6*s) :
    AxisBounds (χ L u c) (d₀ L u c) r s := by
  refine AxisBounds.of_derivs
    (fun t => p.vert.chi_analytic p.edges.covers _ (axis_flat h t))
    (by simpa [axis,point] using p.normalize) (p.axis_symm h).1 (p.axis_symm h).2
    (fun _ ht => p.axis_left h ht) ?_ (fun t => (q.axis_im h hk t).trans hi)
    (fun t => (q.pole t).2.1.trans h₂) (fun t => (q.pole t).2.2.trans h₃)
  intro t ht
  simpa only [axis,point,Complex.ofReal_neg] using p.path_rise h ht

end Outside

theorem Outside.taylor_two (p : Outside (log 2) u c) :
    AxisBounds (χ (log 2) u c) (d₀ (log 2) u c) 0.0145 (0.025/6) :=
  p.axis_bounds Fixed.two p.strip_two (by norm_num) (by norm_num) (by norm_num) (by norm_num)

theorem Outside.taylor_e (p : Outside 1 u c) :
    AxisBounds (χ 1 u c) (d₀ 1 u c) 0.028 0.0095 :=
  p.axis_bounds Fixed.e p.strip_e (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For base 2 the original tighter derivative certificate is also
available by taking the exact derivative for the analytic approximant. -/
theorem Outside.poleFit_two (p : Outside (log 2) u c) :
    PoleFit (log 2) (χ (log 2) u c) (deriv (χ (log 2) u c)) := by
  refine ⟨fun _ hz => (p.vert.chi_analytic p.edges.covers _ hz).deriv,
    fun _ _ => by norm_num,?_,?_⟩
  · intro t _
    linarith only [(p.strip_two.pole t).2.1]
  · intro t _
    linarith only [(p.strip_two.pole t).2.2]

end TetrationEnergy.Single.Weld
