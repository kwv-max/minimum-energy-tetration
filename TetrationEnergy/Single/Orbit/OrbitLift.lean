import TetrationEnergy.Single.Orbit.OrbitSecond
import Mathlib.Data.Nat.Find

/-! Continue the second coordinate downward by its first landing time.
Along the seam, two one-sided complex derivatives agree. This proves
regularity directly without a uniform collar or a monodromy argument. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Filter Topology Fixed
open scoped Real ComplexConjugate

variable {L : ℝ} {z w : ℂ} {ψ D : ℂ → ℂ}

def period : ℂ := 2*(π:ℂ)*I

theorem Route.time {x : ℂ} (p : Route L x z) : ∃ n : ℕ, (advance L)^[n] x = z := by
  induction p with
  | refl => exact ⟨0,rfl⟩
  | step _ _ _ ih =>
    obtain ⟨n,hn⟩ := ih
    exact ⟨n+1,hn⟩

theorem lands (h : Certificate L) (hz : z ∈ basin L) :
    ∃ n : ℕ, (advance L)^[n] z ∈ half L := by
  obtain ⟨w,hw,pp⟩ := landing_exists h hz
  obtain ⟨n,rfl⟩ := pp.time
  exact ⟨n,hw⟩

open Classical in
def count (L : ℝ) (z : ℂ) :=
  if p : ∃ n : ℕ, (advance L)^[n] z ∈ half L then Nat.find p else 0

theorem count_zero (hz : z ∈ half L) : count L z = 0 := by
  classical
  have hp : ∃ n : ℕ, (advance L)^[n] z ∈ half L := ⟨0,hz⟩
  rw [count,dif_pos hp]
  exact (Nat.find_eq_zero hp).mpr hz

theorem count_next (h : Certificate L) (hz : z ∈ basin L) (hi : z.im < 0) :
    count L z = count L (advance L z) + 1 := by
  classical
  have hp := lands h hz
  have hq := lands h (basin_next h hz hi)
  rw [count,count,dif_pos hp,dif_pos hq]
  exact Nat.find_comp_succ hp hq (fun hh => hi.not_ge hh.1)

/-- A single-valued logarithm of the punctured-plane coordinate. -/
def low (L : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : ℂ :=
  ψ (landing L z) - (count L z:ℂ) * period

theorem low_self (h : Certificate L) (ψ : ℂ → ℂ) (hz : z ∈ half L) : low L ψ z = ψ z := by
  rw [low,landing_self h hz,count_zero hz,Nat.cast_zero,zero_mul,sub_zero]

theorem low_step (h : Certificate L) (ψ : ℂ → ℂ) (hz : z ∈ basin L) (hi : z.im < 0) :
    low L ψ z = low L ψ (advance L z) - period := by
  rw [low,low,landing_next h hz hi,count_next h hz hi,Nat.cast_succ,add_mul,one_mul,sub_add_eq_sub_sub]

theorem exp_low (L : ℝ) (ψ : ℂ → ℂ) (z : ℂ) : exp (low L ψ z) = exp (ψ (landing L z)) := by
  rw [low,period,← nsmul_eq_mul]
  exact (Complex.exp_periodic.nsmul (count L z)).sub_eq _

namespace Sewing
variable (p : Sewing L ψ D) (h : Certificate L)
include p h

theorem low_seam (t : ℝ) : HasDerivAt (low L ψ) (D t) (t:ℂ) := by
  have ht := real_half h t
  have hd := advance_deriv h (basin_zone h (half_basin _ ht))
  have h₁ : HasDerivWithinAt (low L ψ) (D t) (half L) (t:ℂ) :=
    (p.within h (half_core L ht)).congr_mono
      (fun _ hz => low_self h ψ hz) (low_self h ψ ht) (half_core L)
  let B := {u ∈ basin L | u.im < 0 ∧ advance L u ∈ half L}
  have hb : HasDerivWithinAt (ψ ∘ advance L) (D (advance L t) * deriv (G L) t) B (t:ℂ) :=
    (p.within h (real_advanced h t)).comp _ hd.hasDerivAt.hasDerivWithinAt
      (fun _ hu => half_core L hu.2.2)
  rw [p.seam_slope h t] at hb
  have h₂ : HasDerivWithinAt (low L ψ) (D t) B (t:ℂ) := by
    apply (hb.sub_const period).congr
    · intro u hu
      rw [low_step h ψ hu.1 hu.2.1,low_self h ψ hu.2.2]
      rfl
    · rw [low_self h ψ ht,Function.comp_apply,p.seam,period,add_sub_cancel_right]
  apply (h₁.union h₂).hasDerivAt
  have ha : 0 < (advance L t).im := by simpa [advance_real h] using h.root.angle.1
  filter_upwards [(basin_open L).eventually_mem (half_basin L ht),
    (continuous_im.continuousAt.comp hd.hasDerivAt.continuousAt).eventually
      (lt_mem_nhds ha)] with u hu hv
  rcases le_or_gt 0 u.im with hp|hn
  · exact Or.inl ⟨hp,hu.1⟩
  · exact Or.inr ⟨hu,hn,⟨le_of_lt hv,advance_below h (basin_zone h hu) hn⟩⟩

theorem low_deriv_half (hz : z ∈ half L) : HasDerivAt (low L ψ) (D z) z := by
  rcases hz.1.eq_or_lt with he|hi
  · have hreal : z = (z.re:ℂ) := by apply Complex.ext <;> simp [← he]
    rw [hreal]
    exact p.low_seam h _
  · have hm : z ∈ Warp.flat 0 (θ L) := ⟨hi,hz.2⟩
    apply (p.interior _ hm).congr_of_eventuallyEq
    filter_upwards [(Warp.flat_open _ _).eventually_mem hm] with w hw
    exact low_self h ψ ⟨hw.1.le,hw.2⟩

omit p in
theorem low_deriv_step (hz : z ∈ basin L) (hi : z.im < 0)
    (hp : DifferentiableAt ℂ (low L ψ) (advance L z)) :
    HasDerivAt (low L ψ) (deriv (low L ψ) (advance L z) * deriv (G L) z) z := by
  have hd := advance_deriv h (basin_zone h hz)
  apply ((hp.hasDerivAt.comp _ hd.hasDerivAt).sub_const period).congr_of_eventuallyEq
  filter_upwards [(basin_open L).eventually_mem hz,continuous_im.continuousAt.eventually
    (gt_mem_nhds hi)] with w hw hv
  exact low_step h ψ hw hv

theorem low_regular (hz : z ∈ basin L) :
    DifferentiableAt ℂ (low L ψ) z ∧ deriv (low L ψ) z ≠ 0 := by
  obtain ⟨w,hw,q⟩ := landing_exists h hz
  clear hz
  induction q with
  | refl =>
    have hd := p.low_deriv_half h hw
    exact ⟨hd.differentiableAt,hd.deriv.symm ▸ p.ne _ (half_core L hw)⟩
  | step hu hi _ ih =>
    obtain ⟨hd,hn⟩ := ih hw
    have h₁ := low_deriv_step h hu hi hd
    refine ⟨h₁.differentiableAt,?_⟩
    rw [h₁.deriv]
    exact mul_ne_zero hn (h.G_deriv_ne (zone_chart (basin_zone h hu)))

theorem low_slope (hz : z ∈ basin L) (hi : z.im < 0) :
    deriv (low L ψ) z = deriv (low L ψ) (advance L z) * deriv (G L) z :=
  (low_deriv_step h hz hi (p.low_regular h (basin_next h hz hi)).1).deriv

theorem low_reflect (hz : z ∈ basin L) : low L ψ (-conj z) = -conj (low L ψ z) := by
  obtain ⟨w,hw,q⟩ := landing_exists h hz
  clear hz
  induction q with
  | refl =>
    rw [low_self h ψ (half_reflect hw),low_self h ψ hw,p.reflect _ hw]
  | step hu hi _ ih =>
    rw [low_step h ψ hu hi,low_step h ψ (basin_reflect hu) (by simpa using hi),
      advance_reflect h (basin_zone h hu),ih hw]
    simp [period,map_ofNat]
    ring

end Sewing
end TetrationEnergy.Single.Orbit
