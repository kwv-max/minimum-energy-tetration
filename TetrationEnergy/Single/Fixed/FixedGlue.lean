import TetrationEnergy.Single.Fixed.Branch.FixedGInputs

/-! # Complex continuation of the real seam

`two_extension` and `e_extension` give the analytic data of §4.
`Certificate.down_iterate` controls every intermediate lower transition.
`two_overlap` and `e_overlap` give the angular and distance bounds of (2)
in §5. These results do not assume a numerical subdivision or a solution
of the welding equation.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed
open Complex Gluing Filter
open scoped Topology

/-- Uniform facts about the explicit seam and its inverse branch. -/
structure Extension (L : ℝ) : Prop where
  analytic : AnalyticOnNhd ℂ (G L) region
  real_axis : ∀ t : ℝ, G L t = (g L t : ℂ)
  seam : ∀ z ∈ region, exp ((L : ℂ)*J₀ L z) = J₀ L (G L z + (θ L : ℂ)*I)
  regular : ∀ z ∈ region, deriv (G L) z ≠ 0
  estimates : ∀ z ∈ region, 0.23 < (deriv (G L) z).re ∧
    |(deriv (G L) z).im| < 1.8 ∧ |(G L z-z).re| < 0.7
  ends : ∀ z : ℂ, 3 ≤ |z.re| →
    ‖G L z-z+(↑(Real.sign z.re*ℓ L) : ℂ)‖ < 2*Real.exp (-|z.re|) ∧
    ‖deriv (G L) z-1‖ < 2*Real.exp (-|z.re|) ∧ ‖G L z-z‖ < 0.42
  principal : ∀ z : ℂ, |z.im| ≤ 2.43 → G L z = log (sin (X L z)/sin (Yc L z))
  narrow : ∀ z : ℂ, |z.im| ≤ θ L → 0.73 < (deriv (G L) z).re ∧
    |(deriv (G L) z).im| < 1
  injective : Set.InjOn (G L) (band 2.43)
  inverse : ∀ w : ℂ, |w.im| ≤ 0.73*θ L →
    G L (GI L w) = w ∧ |(GI L w).im| < θ L ∧ AnalyticAt ℂ (GI L) w ∧
    HasStrictDerivAt (GI L) (deriv (G L) (GI L w))⁻¹ w

theorem Certificate.extension {L : ℝ} (h : Certificate L) : Extension L where
  analytic := h.G_on
  real_axis := h.G_real
  seam _ hz := h.G_seam (region_chart hz)
  regular _ hz := h.G_deriv_ne (region_chart hz)
  estimates _ hz := h.G_region hz
  ends _ ht := ⟨(h.G_ends ht).1,(h.G_ends ht).2,(h.G_end_bounds ht).1⟩
  principal _ hz := h.G_principal hz
  narrow _ hz := h.G_narrow hz
  injective := h.G_injective
  inverse _ hw := ⟨(h.G_GI hw).1,(h.G_GI hw).2,h.GI_analytic hw,h.GI_strict_deriv hw⟩

theorem two_extension : Extension (Real.log 2) := two.extension
theorem e_extension : Extension 1 := e.extension

namespace Certificate
variable {L : ℝ} {ι : Type*} {l : Filter ι}

theorem G_end_limits (h : Certificate L) {z : ι → ℂ}
    (hz : Tendsto (fun i => |(z i).re|) l atTop) :
    Tendsto (fun i => G L (z i) - z i + (↑(Real.sign (z i).re*ℓ L) : ℂ)) l (𝓝 0) ∧
    Tendsto (fun i => deriv (G L) (z i)) l (𝓝 1) := by
  have he : Tendsto (fun i => 2*Real.exp (-|(z i).re|)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (2:ℝ))).mul
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hz)
  have hs := hz.eventually (eventually_ge_atTop 3)
  have hd : Tendsto (fun i => deriv (G L) (z i) - 1) l (𝓝 0) :=
    squeeze_zero_norm' (hs.mono (fun _ ht => (h.G_ends ht).2.le)) he
  exact ⟨squeeze_zero_norm' (hs.mono (fun _ ht => (h.G_ends ht).1.le)) he,
    by simpa using hd.add_const 1⟩

theorem down_iterate_limits (h : Certificate L) {x : ι → ℝ} {z : ι → ℂ} {n : ι → ℕ}
    (hx : Tendsto x l atTop)
    (hb : ∀ᶠ i in l, x i/1.41 ≤ |(z i).re| ∧ (n i : ℝ) ≤ steps (x i)) :
    Tendsto (fun i => deriv ((down L)^[n i]) (z i)) l (𝓝 1) := by
  have he : Tendsto (fun i => 0.019*weight (x i)) l (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := (0.019:ℝ))).mul (weight_tendsto.comp hx)
  have hd : Tendsto (fun i => deriv ((down L)^[n i]) (z i) - 1) l (𝓝 0) := by
    apply squeeze_zero_norm' _ he
    filter_upwards [hx.eventually (eventually_ge_atTop 8.5),hb] with i hi hi'
    exact (h.down_iterate hi hi'.1 hi'.2).2.2.1.le
  simpa using hd.add_const 1

end Certificate
end TetrationEnergy.Single.Fixed
