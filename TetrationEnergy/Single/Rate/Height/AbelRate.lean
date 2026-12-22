import TetrationEnergy.Single.Rate.Height.FlowRate
import TetrationEnergy.Single.Rate.JetRate

/-! Transfer to the Abel coordinate and the analytic inverse seed. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.SmoothRate
open Set Filter Topology

variable {s : ℝ} {v t : ℕ → ℝ → ℝ} {w u : ℝ → ℝ} {K H : Set ℝ} {j k : ℕ}

open Welding

theorem inv (h : SmoothRate s v w K) (hK : IsCompact K) (hn : ∀ x ∈ K, w x ≠ 0)
    (he : ∀ᶠ n in atTop, ∀ x ∈ K, v n x ≠ 0) :
    SmoothRate s (fun n x => (v n x)⁻¹) (fun x => (w x)⁻¹) K := by
  have ha : AnalyticOnNhd ℝ (fun x : ℝ => x⁻¹) {x | x ≠ 0} := fun _ hx => analyticAt_id.inv hx
  exact (const ha).comp h hK (fun _ hx => hn _ hx) (he.mono fun _ hh _ hx => hh _ hx)

theorem abel (h : SmoothRate s v w (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < w x) :
    SmoothRate s (fun n => recoveredAbel (v n)) (recoveredAbel w) (Icc 0 1) := by
  have hc := h.1.2.1.mono fun _ ha => ha.continuousOn
  obtain ⟨a,b,hv,hf⟩ := Recover.common_bounds hc h.1.uniform hp
  have ht := (scalars (K := Icc (0:ℝ) 1) (Recover.time_tendsto hc h.1.uniform hp)
    (h.time_rate hp)).inv isCompact_Icc (fun _ _ => (Recover.time_pos hv).ne')
    (hf.mono fun _ he _ _ => (Recover.time_pos he).ne')
  have hi := h.inv isCompact_Icc (fun x hx => (hp x hx).ne')
    (hf.mono fun _ he x hx => (lt_of_lt_of_le he.pos (he.lower x hx)).ne')
  have h₀ := UpTo.zero ((h.1.abel hp).upTo 0) (h.abel_rate hp)
  refine of_upTo fun j => ?_
  cases j with
  | zero => exact h₀
  | succ j =>
    refine h₀.next_order ((hi.upTo j).mul (ht.upTo j) isCompact_Icc) ?_ ?_
    · intro x hx
      filter_upwards [Recover.abel_deriv_germ hv h.1.1 hx] with y hy
      exact hy.trans (div_eq_mul_inv _ _)
    filter_upwards [hf,h.1.2.1] with n hn ha x hx
    filter_upwards [Recover.abel_deriv_germ hn ha hx] with y hy
    exact hy.trans (div_eq_mul_inv _ _)

end TetrationEnergy.Single.Rate.SmoothRate

namespace TetrationEnergy.Single.Rate
open Set Filter Topology Welding

variable {L : ℝ} (hl : L = Real.log 2 ∨ L = 1)
include hl

theorem smooth_minimum :
    SmoothRate (exponent L) (minimumSequence L) (kneserSpeed L) (Icc 0 1) := by
  have hm := minimum_smooth hl
  refine ⟨hm,fun j => ?_⟩
  have ht : UniformRate (exponent L)
      (fun n => iteratedDerivWithin j (minimumSequence L n) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed L) (Icc 0 1)) (Icc 0 1) := minimum_rate hl j
  apply ht.congr (fun _ hx => iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc zero_lt_one) (hm.1 _ hx).contDiffAt hx)
  exact hm.2.1.mono fun _ hn _ hx => iteratedDerivWithin_eq_iteratedDeriv
    (uniqueDiffOn_Icc zero_lt_one) (hn _ hx).contDiffAt hx

theorem smooth_abel :
    SmoothRate (exponent L) (fun n => recoveredAbel (minimumSequence L n))
      (kneser L) (Icc 0 1) := by
  have he := (smooth_minimum hl).abel ((kneser_spec hl).speed_pos hl)
  have ha := (kneser_spec hl).analytic
  refine ⟨minimum_abel_smooth hl,fun j => (he.2 j).congr ?_
    (Eventually.of_forall fun _ _ _ => rfl)⟩
  intro x hx
  have hg : recoveredAbel (kneserSpeed L) =ᶠ[𝓝 x] kneser L :=
    ((he.1.1 x hx).frequently_eq_iff_eventually_eq (ha x hx)).mp
      ((frequently_mem_iff_neBot.mpr (uniqueDiffOn_Icc zero_lt_one x hx).accPt).mono
        fun _ hy => kneser_recovered hl hy)
  exact hg.iteratedDeriv_eq j

theorem smooth_inverse :
    SmoothRate (exponent L) (fun n => flowSeed (minimumSequence L n))
      (flowSeed (kneserSpeed L)) (Icc (-1) 0) :=
  (smooth_minimum hl).inverse ((kneser_spec hl).speed_pos hl)

end TetrationEnergy.Single.Rate
