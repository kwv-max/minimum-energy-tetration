import TetrationEnergy.Single.Rate.Rescale.WindowChartDepth

/-!
# The disk weight at the straightened end

The square-root factor is exactly the square root of a sine ratio.
On every interior substrip it is bounded above and below. Its upper
bound holds up to both edges of the original strip.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Real Metric
variable {T a b q : ℝ} {D : ℂ} {X Y : ℂ → ℂ} (p : EndParam T D X Y)

private theorem weight_upper {B r : ℝ} {z : ℂ} (hT : T ∈ Ioo 0 π)
    (hz : z ∈ Strip.closedStrip) (hq : 0 < q) (hB : 0 < B)
    (hd : depth (Strip.chi T z) ≤ B * Real.exp r) :
    window T q (Strip.chi T z) ≤ (B^q * √(1/sin T)) * Real.exp (q*r) := by
  have ht := sin_pos_of_mem_Ioo hT
  have hw := mem_closedBall_zero_iff.mp (Strip.chi_mem_away hT hz).1
  have h₀ : 0 ≤ depth (Strip.chi T z) :=
    sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hw)
  rw [window,chi_depth_ratio hT hz]
  calc
    _ ≤ (B * Real.exp r)^q * √(1/sin T) :=
      mul_le_mul (Real.rpow_le_rpow h₀ hd hq.le)
        (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (sin_le_one _) ht.le))
        (Real.sqrt_nonneg _) (by positivity)
    _ = _ := by
      rw [Real.mul_rpow hB.le (Real.exp_pos _).le,← Real.exp_mul,mul_comm r q]
      ring

theorem window_bounds (ha : 0 < a) (hb : b < π) (hq : 0 < q) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ s in leftward, s.im ∈ Ioo a b →
      c * Real.exp (q*s.re) ≤ window T q (p.chart s) ∧
        window T q (p.chart s) ≤ C * Real.exp (q*s.re) := by
  obtain ⟨c,C,hc,hC,hdepth⟩ := p.depth_bounds ha hb
  obtain ⟨m,hm,hmin⟩ := p.back_sine ha hb
  have ht := sin_pos_of_mem_Ioo p.angle
  refine ⟨c^q * √(m/sin T),C^q * √(1/sin T),by positivity,by positivity,?_⟩
  filter_upwards [p.back_strip ha hb,hdepth,hmin] with s h₁ h₂ h₃ hs
  have hz := Strip.open_subset_closed (h₁ hs)
  have he := h₂ hs
  rw [p.chart_eq] at he ⊢
  refine ⟨?_,weight_upper p.angle hz hq hC he.2⟩
  rw [window,chi_depth_ratio p.angle hz]
  calc
    _ = (c * Real.exp s.re)^q * √(m/sin T) := by
      rw [Real.mul_rpow hc.le (Real.exp_pos _).le,← Real.exp_mul,mul_comm s.re q]
      ring
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow (by positivity) he.1 hq.le)
      (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (h₃ hs) ht.le))
      (Real.sqrt_nonneg _) (Real.rpow_nonneg (le_trans (by positivity) he.1) _)

theorem window_upper (hq : 0 < q) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in leftward, z ∈ Strip.closedStrip →
      window T q (Strip.chi T z) ≤ C * Real.exp (q*(p.forward z).re) := by
  obtain ⟨B,hB,h⟩ := p.depth_upper
  have ht := sin_pos_of_mem_Ioo p.angle
  refine ⟨B^q * √(1/sin T),by positivity,?_⟩
  filter_upwards [h] with z hz hmem
  exact weight_upper p.angle hmem hq hB (hz hmem)

end TetrationEnergy.Single.Rate.EndParam
