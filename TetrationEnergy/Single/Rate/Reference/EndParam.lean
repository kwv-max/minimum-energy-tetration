import TetrationEnergy.Single.Rate.Reference.Continuation

/-! Local change of variables which turns the perturbed shift
into an exact period. Horizontal cutoffs are uniform in the angle. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Real
open Complex (I)

def leftward : Filter ℂ := comap Complex.re atBot

theorem re_leftward : Tendsto Complex.re leftward atBot := tendsto_comap

theorem exp_leftward : Tendsto Complex.exp leftward (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa [Function.comp_def,Complex.norm_exp] using Real.tendsto_exp_atBot.comp re_leftward

structure EndParam (T : ℝ) (D : ℂ) (X Y : ℂ → ℂ) where
  angle : T ∈ Ioo (0:ℝ) π
  b : ℂ → ℂ
  c : ℂ → ℂ
  Φ : ℂ → ℂ
  R : ℝ
  b_an : AnalyticAt ℂ b 0
  c_an : AnalyticAt ℂ c 0
  b_zero : b 0 = 0
  c_zero : c 0 = 0
  rev : ∀ᶠ t in 𝓝 (0:ℂ), b t + c (t*Complex.exp (b t)) = 0
  inv : ∀ᶠ t in 𝓝 (0:ℂ), c t + b (t*Complex.exp (c t)) = 0
  charts : ∀ z ∈ Strip.closedStrip, z.re ≤ R →
    X (Strip.chi T z) = Φ (z+b (Complex.exp z)) ∧
    Y (Strip.chi T z) = Φ (z+D+b (Complex.exp z))

theorem cut_left {p : ℂ → Prop} (h : ∀ᶠ z in leftward, p z) :
    ∃ R : ℝ, ∀ z : ℂ, z.re < R → p z := by
  obtain ⟨R,hR⟩ := eventually_atBot.1 (eventually_comap.mp h)
  exact ⟨R,fun z hz => hR z.re hz.le z rfl⟩

theorem toward_left {p : ℂ → Prop} {R : ℝ} (h : ∀ z : ℂ, z.re < R → p z) :
    ∀ᶠ z in leftward, p z :=
  (re_leftward.eventually (eventually_lt_atBot R)).mono h

theorem leftward_add (D : ℂ) : Tendsto (fun z => z+D) leftward leftward := by
  apply tendsto_comap_iff.mpr
  exact tendsto_atBot.2 fun a =>
    (re_leftward.eventually (eventually_le_atBot (a-D.re))).mono
      fun z hz => (le_sub_iff_add_le.mp hz)

namespace EndParam
variable {T : ℝ} {D : ℂ} {X Y : ℂ → ℂ}

theorem construct (hT : T ∈ Ioo (0:ℝ) π)
    (h : Strip.CommonCoordinate T D X Y) : Nonempty (EndParam T D X Y) := by
  obtain ⟨b₀,Φ,R,hb₀,hh⟩ := h
  let b := fun z => b₀ z - b₀ 0
  have hb : AnalyticAt ℂ b 0 := hb₀.sub analyticAt_const
  have hb0 : b 0 = 0 := sub_self _
  let f := fun t : ℂ => t * Complex.exp (b t)
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.mul hb.cexp
  have h0 : f 0 = 0 := zero_mul _
  have hd : deriv f 0 ≠ 0 := by
    rw [show deriv f 0 = _ from
      ((hasDerivAt_id' (0:ℂ)).mul hb.cexp.differentiableAt.hasDerivAt).deriv]
    simp [Complex.exp_ne_zero]
  let g := hf.hasStrictDerivAt.localInverse _ _ _ hd
  have hg : AnalyticAt ℂ g 0 := h0 ▸ (show AnalyticAt ℂ g (f 0) from hf.analyticAt_localInverse hd)
  have hgf : g (f 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
  have hg0 : g 0 = 0 := by rwa [h0] at hgf
  have hfg : ∀ᶠ x in 𝓝 0, f (g x) = x := by
    have hfg' : ∀ᶠ x in 𝓝 (f 0), f (g x) = x := hf.hasStrictDerivAt.eventually_right_inverse hd
    rwa [h0] at hfg'
  let c := fun t => -b (g t)
  have hc : AnalyticAt ℂ c 0 := ((show AnalyticAt ℂ b (g 0) by rwa [hg0]).comp hg).neg
  refine ⟨⟨hT,b,c,fun w => Φ (w+b₀ 0),R,hb,hc,hb0,by simp [c,hg0,hb0],?_,?_,?_⟩⟩
  · filter_upwards [hf.hasStrictDerivAt.eventually_left_inverse hd] with t ht
    change b t + -b (g (f t)) = 0
    change g (f t) = t at ht
    rw [ht,add_neg_cancel]
  · filter_upwards [hfg] with t ht
    have hi : t * Complex.exp (c t) = g t := by
      calc
        _ = f (g t) * Complex.exp (-b (g t)) := by rw [ht]
        _ = _ := by unfold f; rw [mul_assoc,← Complex.exp_add,add_neg_cancel,Complex.exp_zero,mul_one]
    rw [hi]
    exact neg_add_cancel _
  · intro z hz hr
    simpa [b,add_assoc] using hh z hz hr

end EndParam
end TetrationEnergy.Single.Rate
