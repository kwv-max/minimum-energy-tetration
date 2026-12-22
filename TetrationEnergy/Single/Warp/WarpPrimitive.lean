import TetrationEnergy.Single.Warp.WarpPrimitiveValue
import Mathlib.Analysis.Complex.HasPrimitives

/-! The explicit formula is a genuine holomorphic primitive on the open
strip, for either orientation. A local primitive on a disk agrees with it
by integrating first along a level curve and then on a vertical fiber. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Complex MeasureTheory Primitive Filter Topology Metric
open scoped Real ComplexConjugate

variable {b : Box} {u : Cb} {e x y r s : ℝ} {F G : ℂ → ℂ} {z z₀ : ℂ}

theorem primitive_agree (hu : mapsBox b u) (he : |e| = 1) (hc : Continuous F)
    (hd : DifferentiableOn ℂ F (domain u e)) (h₀ : ∀ x, F (path u x) = exp (-u x))
    (hr : r ∈ Icc 0 (2*π))
    (hg : G (spot u e x r) = primitive u e F z₀ (spot u e x r))
    (hG : ∀ t ∈ uIcc x y, ∀ v ∈ uIcc r s,
      HasDerivAt G (F (spot u e t v)) (spot u e t v)) :
    primitive u e F z₀ (spot u e y s) = G (spot u e y s) := by
  have h₁ : (∫ t in x..y, across u e F t r) = G (spot u e y r) - G (spot u e x r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t => G (spot u e t r))
      (fun t ht => (hG t ht r left_mem_uIcc).comp t (spot_horizontal u e t r))
      (((across_continuous u e hc).uncurry_right r).intervalIntegrable _ _)
  have h₂ : (∫ v in r..s, along u e F y v) = G (spot u e y s) - G (spot u e y r) :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun v => G (spot u e y v))
      (fun v hv => (hG y right_mem_uIcc v hv).comp v (spot_vertical u e y v))
      (((along_continuous u e hc).uncurry_left y).intervalIntegrable _ _)
  rw [← primitive_across hu he hc hd h₀ z₀ x y hr,hg] at h₁
  have hy : primitive u e F z₀ (spot u e y r) = G (spot u e y r) := sub_left_inj.mp h₁
  rw [← primitive_along hu he hc z₀,hy] at h₂
  exact sub_left_inj.mp h₂

theorem primitive_deriv (hu : mapsBox b u) (he : |e| = 1) (hc : Continuous F)
    (hd : DifferentiableOn ℂ F (domain u e)) (h₀ : ∀ x, F (path u x) = exp (-u x))
    (z₀ : ℂ) (hz : z ∈ domain u e) : HasDerivAt (primitive u e F z₀) (F z) z := by
  obtain ⟨δ,hδ,hs⟩ := Metric.isOpen_iff.mp (domain_open hu e) z hz
  obtain ⟨G,hg,hG⟩ := (hd.mono hs).isExactOn_ball.with_val_at z (primitive u e F z₀ z)
  apply (hG z (mem_ball_self hδ)).congr_of_eventuallyEq
  let p (w : ℂ) := (foot u w,e * depth u w)
  have hp : Continuous p := (foot_cont hu).prodMk (continuous_const.mul (depth_cont hu))
  have hspot : ∀ w, (spot u e).uncurry (p w) = w := spot_recover hu he
  have hnear : ∀ᶠ q in 𝓝 (p z), (spot u e).uncurry q ∈ ball z δ :=
    (spot_continuous u e).continuousAt.eventually (isOpen_ball.eventually_mem
      (show (spot u e).uncurry (p z) ∈ ball z δ by rw [hspot]; exact mem_ball_self hδ))
  obtain ⟨ε,hε,hε'⟩ := Metric.eventually_nhds_iff.mp hnear
  filter_upwards [hp.continuousAt.eventually (ball_mem_nhds (p z) hε)] with w hw
  have hdist : dist (p z).1 (p w).1 < ε ∧ dist (p z).2 (p w).2 < ε := by
    rw [dist_comm,Prod.dist_eq,max_lt_iff] at hw
    exact hw
  have hm : primitive u e F z₀ (spot u e (p w).1 (p w).2) = G (spot u e (p w).1 (p w).2) := by
    refine primitive_agree (x := (p z).1) (r := (p z).2) hu he hc hd h₀
      (Ioo_subset_Icc_self hz) ?_ ?_
    · change G ((spot u e).uncurry (p z)) = primitive u e F z₀ ((spot u e).uncurry (p z))
      rw [hspot,hg]
    · intro t ht v hv
      apply hG
      apply hε' (y := (t,v))
      rw [dist_comm,Prod.dist_eq]
      exact max_lt ((Real.dist_left_le_of_mem_uIcc ht).trans_lt hdist.1)
        ((Real.dist_left_le_of_mem_uIcc hv).trans_lt hdist.2)
  change primitive u e F z₀ ((spot u e).uncurry (p w)) = G ((spot u e).uncurry (p w)) at hm
  rwa [hspot] at hm

theorem primitive_analytic (hu : mapsBox b u) (he : |e| = 1) (hc : Continuous F)
    (hd : DifferentiableOn ℂ F (domain u e)) (h₀ : ∀ x, F (path u x) = exp (-u x))
    (z₀ : ℂ) : AnalyticOnNhd ℂ (primitive u e F z₀) (domain u e) :=
  DifferentiableOn.analyticOnNhd (fun _ hz =>
    (primitive_deriv hu he hc hd h₀ z₀ hz).differentiableAt.differentiableWithinAt)
    (domain_open hu e)

theorem primitive_reflect_atFiber (hu : mapsBox b u) (he : |e| = 1)
    (hs : ∀ x y, F (atFiber u (-x) y) = conj (F (atFiber u x y)))
    (h₀ : z₀.re = 0) (x r : ℝ) :
    primitive u e F z₀ (atFiber u (-x) (e*r)) =
      -conj (primitive u e F z₀ (atFiber u x (e*r))) := by
  have hi : (∫ t in (0:ℝ)..r, F (atFiber u (-x) (e*t))) =
      conj (∫ t in (0:ℝ)..r, F (atFiber u x (e*t))) := by
    simp_rw [hs]
    rw [intervalIntegral,intervalIntegral,map_sub,integral_conj,integral_conj]
  have hz : conj z₀ = -z₀ := by apply Complex.ext <;> simp [h₀]
  rw [primitive_atFiber hu he,primitive_atFiber hu he,hi,ofReal_neg,
    map_sub,map_add,conj_ofReal,hz,map_mul,map_mul,conj_I,conj_ofReal]
  ring

theorem primitive_axis (hu : mapsBox b u) (he : |e| = 1)
    (hs : ∀ x y, F (atFiber u (-x) y) = conj (F (atFiber u x y)))
    (h₀ : z₀.re = 0) (r : ℝ) :
    (primitive u e F z₀ (atFiber u 0 (e*r))).re = 0 := by
  have hx := congrArg Complex.re (primitive_reflect_atFiber hu he hs h₀ 0 r)
  rw [neg_zero,neg_re,conj_re] at hx
  linarith

end TetrationEnergy.Single.Weld
