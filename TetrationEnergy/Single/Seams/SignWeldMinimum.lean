import TetrationEnergy.Single.Seams.SignWeldAtlas
import TetrationEnergy.Single.Jets.JetsAtlas

/-!
# Unconditional limit at both bases

The normalized analytic Abel coordinate and all the limits below are
obtained from the welded charts. Its derivative is strictly positive
throughout the closed unit interval.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Weld
open Set Real Filter Topology Fixed
variable {L : ℝ} {α : ℝ → ℝ}

def normalizedSpeed (α : ℝ → ℝ) (x : ℝ) : ℝ := deriv α 0 / deriv α x

structure AbelLimit (L : ℝ) (α : ℝ → ℝ) : Prop where
  zero : α 0 = 0
  one : α 1 = 1
  analytic : AnalyticOnNhd ℝ α (Icc 0 1)
  increasing : ∀ x ∈ Icc (0:ℝ) 1, 0 < deriv α x
  step : ∀ᶠ x in 𝓝 (0:ℝ), α (exp (L*x)) = α x + 1
  minimum : ∀ f : ℕ → ℝ → ℝ, (∀ n, MinimizingFunction n L (f n)) →
    TendstoUniformlyOn f (normalizedSpeed α) atTop (Icc 0 1)
  minimum_jets : ∀ f : ℕ → ℝ → ℝ, (∀ n, MinimizingFunction n L (f n)) → ∀ j : ℕ,
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (normalizedSpeed α) (Icc 0 1)) atTop (Icc 0 1)
  near_jets : ∀ f : ℕ → ℝ → ℝ, (∀ n, AdmissibleFunction n L (f n)) → ∀ M : ℝ, 0 ≤ M →
    (∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) → ∀ j : ℕ,
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (normalizedSpeed α) (Icc 0 1)) atTop (Icc 0 1)
  sobolev : ∀ v : ∀ n, Sobolev n, (∀ n, (v n).IsMinimum L) → ∀ j : ℕ,
    TendstoUniformlyOn (fun n => (v n).jet j)
      (iteratedDerivWithin j (normalizedSpeed α) (Icc 0 1)) atTop (Icc 0 1)

theorem AbelLimit.speed_pos (h : AbelLimit L α) {x : ℝ} (hx : x ∈ Icc 0 1) :
    0 < normalizedSpeed α x :=
  div_pos (h.increasing 0 (left_mem_Icc.mpr zero_le_one)) (h.increasing x hx)

theorem AbelLimit.speed_analytic (h : AbelLimit L α) :
    AnalyticOnNhd ℝ (normalizedSpeed α) (Icc 0 1) :=
  fun x hx => analyticAt_const.div (h.analytic.deriv x hx) (h.increasing x hx).ne'

theorem abel_limit_exists (hl : L = log 2 ∨ L = 1) : ∃ α, AbelLimit L α := by
  obtain ⟨u,c,v,h,_,p,s,q⟩ := stripAtlas_exists hl
  have hs := Orbit.inside_sewing h p
  have hL := h.root.Lpos
  let T := spanT L u c
  let σ := Band.extended L u c
  have hr : Regular (Maps.X L T σ) :=
    ⟨fun w hw => (s.X_analytic (ball_subset_away _ hw)).differentiableAt.differentiableWithinAt,
     fun w hw => s.X_regular (ball_subset_away _ hw)⟩
  have hz : ((0:ℝ):ℂ) ∈ Maps.X L T σ '' disk :=
    ⟨0,Metric.mem_ball_self zero_lt_one,by rw [Complex.ofReal_zero];exact s.X_zero⟩
  refine ⟨Orbit.alpha L T σ (ψ L v),Orbit.alpha_zero _ _ _ _,s.alpha_one _,
    fun x hx => s.alpha_analytic hs (s.segment x hx),fun _ hx => s.alpha_pos hs hx,
    ?_,q.minimum hL h,q.minimum_jets hL h,?_,q.minimum_sobolev_jets hL h⟩
  · filter_upwards [Complex.continuous_ofReal.continuousAt.eventually
      (hr.open_image.eventually_mem hz)] with x hx using s.alpha_abel _ hx
  · intro f hf M hM hE
    exact q.near_jets hL ⟨h.horizontal.1.le,h.horizontal.2.le⟩
      ⟨h.vertical.1.le,h.vertical.2.le⟩ f hf hM hE

theorem abel_limit_two : ∃ α, AbelLimit (log 2) α := abel_limit_exists (Or.inl rfl)
theorem abel_limit_e : ∃ α, AbelLimit 1 α := abel_limit_exists (Or.inr rfl)

end TetrationEnergy.Single.Weld
