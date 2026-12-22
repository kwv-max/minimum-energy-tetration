import TetrationEnergy.Single.Height.Smooth
import TetrationEnergy.Single.Kneser.KneserLaws
import TetrationEnergy.Single.Height.HeightFlow
import Mathlib.Analysis.Analytic.Polynomial

/-! From interval jets to ordinary derivatives, and from a positive speed
to its normalized Abel coordinate. All statements include the endpoints. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Welding

namespace SmoothLimit
variable {K : Set ℝ} {f : ℕ → ℝ → ℝ} {v w : ℝ → ℝ}

theorem inv (h : SmoothLimit f v K) (hK : IsCompact K) (hn : ∀ x ∈ K, v x ≠ 0) :
    SmoothLimit (fun n x => (f n x)⁻¹) (fun x => (v x)⁻¹) K := by
  let H := {x : ℝ | x ≠ 0}
  have ha : AnalyticOnNhd ℝ (fun x : ℝ => x⁻¹) H :=
    fun _ hx => analyticAt_id.inv hx
  have hm : ∀ᶠ n in atTop, MapsTo (f n) K H := by
    rcases K.eq_empty_or_nonempty with h₀|h₀
    · exact Eventually.of_forall fun _ _ hx => False.elim (by simp [h₀] at hx)
    obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn h₀ h.1.continuousOn.abs
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp h.uniform |v x| (abs_pos.mpr (hn x hx))]
      with n he y hy
    change f n y ≠ 0
    intro hz
    have hh := he y hy
    rw [hz,Real.dist_eq,sub_zero] at hh
    exact hh.not_ge (hmin hy)
  exact of_upTo fun j => ((const ha).upTo j).comp (h.upTo j) hK (fun _ hx => hn _ hx) hm

/-- A positive limiting speed suffices. Uniform lower bounds for the
approximating speeds follow from convergence in order zero. -/
theorem abel (h : SmoothLimit f v (Icc 0 1)) (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < v x) :
    SmoothLimit (fun n => recoveredAbel (f n)) (recoveredAbel v) (Icc 0 1) := by
  have hc := h.2.1.mono fun _ ha => ha.continuousOn
  obtain ⟨a,b,hv,hf⟩ := Recover.common_bounds hc h.uniform hp
  have ht := (Recover.time_tendsto hc h.uniform hp).inv₀ (Recover.time_pos hv).ne'
  have hi := h.inv isCompact_Icc (fun x hx => (hp x hx).ne')
  have hd := hi.mul (scalars ht) isCompact_Icc
  have h₀ := UpTo.zero (Recover.abel_analytic hv h.1)
    ((hf.and h.2.1).mono fun _ hn => Recover.abel_analytic hn.1 hn.2)
    (Recover.uniform hc h.uniform hp).1
  refine of_upTo fun j => ?_
  cases j with
  | zero => exact h₀
  | succ j =>
    refine h₀.next_order (hd.upTo j) ?_ ?_
    · intro x hx
      filter_upwards [Recover.abel_deriv_germ hv h.1 hx] with y hy
      exact hy.trans (div_eq_mul_inv _ _)
    filter_upwards [hf,h.2.1] with n hn ha x hx
    filter_upwards [Recover.abel_deriv_germ hn ha hx] with y hy
    exact hy.trans (div_eq_mul_inv _ _)

/-- Analytic representatives agreeing on a nondegenerate closed interval
have the same germs at its endpoints as well as in its interior. -/
theorem congr_right_Icc {a b : ℝ} (h : SmoothLimit f v (Icc a b)) (hab : a < b)
    (ha : AnalyticOnNhd ℝ w (Icc a b)) (he : EqOn v w (Icc a b)) :
    SmoothLimit f w (Icc a b) := by
  refine ⟨ha,h.2.1,fun j => (h.2.2 j).congr_right ?_⟩
  intro x hx
  have hg : v =ᶠ[𝓝 x] w :=
    ((h.1 x hx).frequently_eq_iff_eventually_eq (ha x hx)).mp
      ((frequently_mem_iff_neBot.mpr (uniqueDiffOn_Icc hab x hx).accPt).mono fun _ hy => he hy)
  exact hg.iteratedDeriv_eq j

end SmoothLimit

theorem minimum_smooth {L : ℝ} (hl : L = Real.log 2 ∨ L = 1) :
    SmoothLimit (minimumSequence L) (kneserSpeed L) (Icc 0 1) := by
  have hm (n : ℕ) : AnalyticOnNhd ℝ (minimumSequence L n) (Icc 0 1) :=
    (AnalyticOnNhd.eval_polynomial (minimumPolynomial n L)).mono (subset_univ _)
  have ha := kneser_speed_analytic hl
  refine ⟨ha,Eventually.of_forall hm,fun j => ?_⟩
  have ht := kneser_jets hl j
  apply (ht.congr_right (g := iteratedDeriv j (kneserSpeed L))
    (fun x hx => iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (ha x hx).contDiffAt hx)).congr
  exact Eventually.of_forall fun n x hx =>
    iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (hm n x hx).contDiffAt hx

theorem minimum_abel_smooth {L : ℝ} (hl : L = Real.log 2 ∨ L = 1) :
    SmoothLimit (fun n => recoveredAbel (minimumSequence L n)) (kneser L) (Icc 0 1) :=
  ((minimum_smooth hl).abel ((kneser_spec hl).speed_pos hl)).congr_right_Icc
    zero_lt_one (kneser_spec hl).analytic (kneser_recovered hl)

end TetrationEnergy.Single
