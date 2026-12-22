import TetrationEnergy.Single.Rate.Height.SmoothRules
import TetrationEnergy.Single.Rate.Height.Recovery
import TetrationEnergy.Single.FlowLimit

/-! The rate survives inversion. Transfer each next derivative via
the differential equation on a neighborhood of the closed interval. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.SmoothRate
open Set Filter Topology

variable {s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {K H : Set ℝ} {j k : ℕ}

open Welding
variable {c : ℕ → ℝ} {d : ℝ}

theorem flow (hv : SmoothRate s v w H) (hc : Tendsto c atTop (𝓝 d))
    (hc' : ∃ C > (0:ℝ), ∀ᶠ n in atTop, |c n - d| ≤ C * decay s n)
    (hK : IsCompact K) (ht : SmoothLimit t u K)
    (hu : MapsTo u K H) (hm : ∀ᶠ n in atTop, MapsTo (t n) K H) (hb : UniformRate s t u K)
    (he : ∀ x ∈ K, ∀ᶠ y in 𝓝 x, deriv u y = d*w (u y))
    (hf : ∀ᶠ n in atTop, ∀ x ∈ K, ∀ᶠ y in 𝓝 x, deriv (t n) y = c n*v n (t n y)) :
    SmoothRate s t u K := by
  have h₀ := UpTo.zero (ht.upTo 0) hb
  refine of_upTo fun j => ?_
  induction j with
  | zero => exact h₀
  | succ j ih =>
    have hw := (hv.upTo j).comp ih hK hu hm
    have hs := (scalars (K := K) hc hc').upTo j
    exact h₀.next_order (hs.mul hw hK) he hf

theorem inverse (h : SmoothRate s v w (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < w x) :
    SmoothRate s (fun n => flowSeed (v n)) (flowSeed w) (Icc (-1) 0) := by
  have hc := h.1.2.1.mono fun _ ha => ha.continuousOn
  obtain ⟨a,b,hv,hb⟩ := Recover.common_bounds hc h.1.uniform hp
  have ht := flowSeed_spec hv h.1.1
  have hu : ∀ᶠ n in atTop, InverseFlow (v n) (flowSeed (v n)) :=
    (hb.and h.1.2.1).mono fun _ hx => flowSeed_spec hx.1 hx.2
  refine h.flow (Recover.time_tendsto hc h.1.uniform hp) (h.time_rate hp)
    isCompact_Icc (h.1.inverse hp) (ht.maps hv)
    ((hu.and hb).mono fun _ hx => hx.1.maps hx.2) ?_ ht.ode (hu.mono fun _ hx => hx.ode)
  exact (h.inverse_rate hp).congr ht.same.symm (hu.mono fun _ hx => hx.same.symm)

end TetrationEnergy.Single.Rate.SmoothRate
