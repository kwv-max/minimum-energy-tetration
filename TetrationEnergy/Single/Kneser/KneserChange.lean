import TetrationEnergy.Single.Orbit.OrbitReal

/-! A change of Abel coordinate lifted to the whole universal cover.
No derivative lower bound or growth bound is assumed on the other
coordinate. Injectivity modulo the period gives ordinary injectivity. -/
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Filter Topology Complex Fixed
open scoped Real

variable {L : ℝ} {ψ D q : ℂ → ℂ} {z w : ℂ}

theorem low_difference (L : ℝ) (ψ q : ℂ → ℂ) (z : ℂ) :
    low L q z - low L ψ z = q (landing L z) - ψ (landing L z) := by
  unfold low
  ring

theorem low_differentiable (h : Certificate L)
    (hd : ∀ z ∈ half L, DifferentiableAt ℂ (low L q) z) (hz : z ∈ basin L) :
    DifferentiableAt ℂ (low L q) z := by
  obtain ⟨w,hw,e⟩ := landing_exists h hz
  clear hz
  induction e with
  | refl => exact hd _ hw
  | step hu hi _ ih => exact (Sewing.low_deriv_step h hu hi (ih hw)).differentiableAt

theorem fiber_difference (h : Certificate L) (hi : InjOn (exp ∘ ψ) (half L))
    (hz : z ∈ basin L) (hw : w ∈ basin L) (he : exp (low L ψ z) = exp (low L ψ w)) :
    low L q z - low L ψ z = low L q w - low L ψ w := by
  rw [exp_low,exp_low] at he
  have hl := hi (landing_spec h hz).1 (landing_spec h hw).1 he
  rw [low_difference,low_difference,hl]

namespace Sewing
variable (p : Sewing L ψ D) (h : Certificate L)
include p h

theorem delta_descends (hd : ∀ z ∈ half L, DifferentiableAt ℂ (low L q) z) :
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (univ \ {0}) ∧
      ∀ z ∈ half L, g (exp (ψ z)) = q z - ψ z := by
  let W := exp ∘ low L ψ
  have hder {z} (hz : z ∈ basin L) :
      HasDerivAt W (W z * deriv (low L ψ) z) z :=
    (p.low_regular h hz).1.hasDerivAt.cexp
  have hs (y : ℂ) (hy : y ≠ 0) : ∃ z ∈ basin L, W z = y := by
    obtain ⟨z,hz,rfl⟩ := p.exp_bijective.surjOn hy
    exact ⟨z,half_basin L hz,by rw [show W z = exp (low L ψ z) from rfl,low_self h ψ hz];rfl⟩
  have hd' : DifferentiableOn ℂ (fun z => low L q z - low L ψ z) (basin L) :=
    fun _ hz => ((low_differentiable h hd hz).sub
      (p.low_regular h hz).1).differentiableWithinAt
  obtain ⟨g,_,hg,he⟩ := descends (W := W) (basin_open L)
    (fun _ hz => (hder hz).differentiableAt.differentiableWithinAt)
    (fun _ hz => (hder hz).deriv.trans_ne (mul_ne_zero (exp_ne_zero _) (p.low_regular h hz).2))
    (fun _ _ => exp_ne_zero _) hs hd' (fun _ hz _ hw he =>
      fiber_difference h p.exp_bijective.injOn hz hw he)
  refine ⟨g,hg,fun z hz => ?_⟩
  simpa only [W,Function.comp_apply,low_self h _ hz] using he z (half_basin L hz)

theorem change_entire (hd : ∀ z ∈ half L, DifferentiableAt ℂ (low L q) z)
    (hi : InjOn (exp ∘ q) (half L)) :
    ∃ F : ℂ → ℂ, Differentiable ℂ F ∧ Function.Injective F ∧
      (∀ w, F (w + period) = F w + period) ∧ ∀ z ∈ half L, F (ψ z) = q z := by
  obtain ⟨g,hg,he⟩ := p.delta_descends h hd
  let F := fun w : ℂ => w + g (exp w)
  have hp (w : ℂ) : ∃ z ∈ half L, exp (ψ z) = exp w :=
    p.exp_bijective.surjOn (exp_ne_zero _)
  have hr {w z : ℂ} (hz : z ∈ half L) (hw : exp (ψ z) = exp w) :
      exp (F w) = exp (q z) := by
    rw [show F w = w + g (exp w) from rfl,exp_add,← hw,he z hz,← exp_add]
    congr 1
    ring
  refine ⟨F,?_,?_,?_,?_⟩
  · intro w
    have ho : IsOpen (univ \ ({0} : Set ℂ)) := isOpen_univ.sdiff isClosed_singleton
    have hm := hg.differentiableAt (ho.mem_nhds ⟨mem_univ (exp w),exp_ne_zero w⟩)
    exact differentiableAt_id.add (hm.comp w (differentiableAt_exp))
  · intro w v heq
    obtain ⟨x,hx,hxe⟩ := hp w
    obtain ⟨y,hy,hye⟩ := hp v
    have ee := hi hx hy ((hr hx hxe).symm.trans ((congrArg exp heq).trans (hr hy hye)))
    rw [ee,hye] at hxe
    change w + g (exp w) = v + g (exp v) at heq
    rw [← hxe] at heq
    exact add_right_cancel heq
  · intro w
    unfold F
    rw [period,Complex.exp_periodic]
    ring
  · intro z hz
    unfold F
    rw [he z hz]
    ring

end Sewing
end TetrationEnergy.Single.Orbit
