import TetrationEnergy.Single.Above.Graph

/-! Differentiability of the normalized solution and direct formulas for its logarithmic derivatives. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Above
open Real Set Filter Topology


open RealFixed
variable {x L : ℝ} {W : ℝ → Data}

def trace (W : ℝ → Data) (t : ℝ) := (W t).val

private theorem lift_order (n : ℕ) {f g : ℝ → ℝ}
    (hd : ∀ t > -2, HasDerivAt f (g t) t)
    (hu : ContDiffOn ℝ n g (Ioi (-2))) :
    ContDiffOn ℝ (n+1) f (Ioi (-2)) := by
  exact (contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioi).mpr
    ⟨fun t ht => (hd t ht).differentiableAt.differentiableWithinAt,by simp,
      hu.congr fun t ht => (hd t ht).deriv⟩

namespace Graph
variable (g : Graph L W)
include g

theorem deriv_pos (hx : -2 < x) : 0 < deriv (trace W) x := by
  unfold trace
  rw [(g.reg x hx).value.deriv]
  exact (g.reg x hx).pos

theorem log_deriv (hx : -2 < x) :
    HasDerivAt (RealFixed.logSpeed (trace W)) (W x).slope x := by
  have h := g.reg x hx
  have hd := h.speed.log h.pos.ne'
  rw [mul_div_cancel_left₀ _ h.pos.ne'] at hd
  refine hd.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  unfold RealFixed.logSpeed trace
  rw [(g.reg t ht).value.deriv]

theorem log_deriv_two (hx : -2 < x) :
    HasDerivAt (deriv (RealFixed.logSpeed (trace W))) (W x).curve x := by
  refine (g.reg x hx).slope.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hx] with t ht
  exact (g.log_deriv ht).deriv

theorem smooth : ContDiffOn ℝ 3 (trace W) (Ioi (-2)) := by
  have hc : ContDiffOn ℝ 0 (fun t => (W t).curve) (Ioi (-2)) :=
    contDiffOn_zero.mpr (fun t ht => (g.reg t ht).curve.continuousWithinAt)
  have hs : ContDiffOn ℝ 1 (fun t => (W t).slope) (Ioi (-2)) :=
    lift_order 0 (fun t ht => (g.reg t ht).slope) hc
  have hv : ContDiffOn ℝ 0 (fun t => (W t).vel) (Ioi (-2)) :=
    contDiffOn_zero.mpr (fun t ht => (g.reg t ht).speed.continuousAt.continuousWithinAt)
  have h₁ : ContDiffOn ℝ 1 (fun t => (W t).vel) (Ioi (-2)) :=
    lift_order 0 (fun t ht => (g.reg t ht).speed)
      (hv.mul (hs.of_le (by norm_num)))
  have h₂ : ContDiffOn ℝ 2 (fun t => (W t).vel) (Ioi (-2)) :=
    lift_order 1 (fun t ht => (g.reg t ht).speed) (h₁.mul hs)
  exact lift_order 2 (fun t ht => (g.reg t ht).value) h₂

end Graph

end TetrationEnergy.Single.Above
