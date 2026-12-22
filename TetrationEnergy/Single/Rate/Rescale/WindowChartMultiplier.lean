import TetrationEnergy.Single.Rate.Rescale.WindowChart

/-!
# Comparison with the exponential multiplier of the velocity

The chart derivative removes one unit of the real exponent. The
resulting multiplier is bounded by the disk weight on an interior strip,
and controls the weight even at the edges of the original strip.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Real
variable {T a b q : ℝ} {D σ : ℂ} {X Y : ℂ → ℂ} (p : EndParam T D X Y)

theorem multiplier_bounds (hσ : σ.re = q+1) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ s in leftward, s.im ∈ Icc (-1) (π+1) →
      c * Real.exp (q*s.re) ≤ ‖Complex.exp (σ*s) / deriv p.chart s‖ ∧
        ‖Complex.exp (σ*s) / deriv p.chart s‖ ≤ C * Real.exp (q*s.re) := by
  obtain ⟨c,C,hc,hC,he⟩ := exp_mul_bounds σ
  obtain ⟨u,U,hu,hU,hd⟩ := p.deriv_bounds
  refine ⟨c/U,C/u,by positivity,by positivity,?_⟩
  filter_upwards [hd] with s hd hs
  have hn := lt_of_lt_of_le (by positivity : 0 < u * Real.exp s.re) hd.1
  have hm : Real.exp (σ.re*s.re) = Real.exp (q*s.re) * Real.exp s.re := by
    rw [hσ,add_mul,one_mul,Real.exp_add]
  rw [norm_div,le_div_iff₀ hn,div_le_iff₀ hn]
  constructor
  · apply le_trans _ (he s hs).1
    apply (mul_le_mul_of_nonneg_left hd.2 (by positivity)).trans_eq
    rw [hm]
    field_simp
  apply (he s hs).2.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left hd.1 (by positivity))
  rw [hm]
  exact le_of_eq (by field_simp)

theorem multiplier_exp_upper (_hq : 0 < q) (hσ : σ.re = q+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in leftward, s.im ∈ Icc (-1) (π+1) →
      ‖Complex.exp (σ*s) / deriv p.chart s‖ ≤ C * Real.exp (q*s.re) := by
  obtain ⟨_,C,_,hC,he⟩ := p.multiplier_bounds hσ
  exact ⟨C,hC,he.mono fun _ h hs => (h hs).2⟩

theorem multiplier_upper (ha : 0 < a) (hb : b < π) (hq : 0 < q) (hσ : σ.re = q+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ s in leftward, s.im ∈ Ioo a b →
      ‖Complex.exp (σ*s) / deriv p.chart s‖ ≤ C * window T q (p.chart s) := by
  obtain ⟨C,hC,he⟩ := p.multiplier_exp_upper hq hσ
  obtain ⟨c,_,hc,_,hw⟩ := p.window_bounds ha hb hq
  refine ⟨C/c,by positivity,?_⟩
  filter_upwards [he,hw] with s he hw hs
  have hs' : s.im ∈ Icc (-1) (π+1) := ⟨by linarith [hs.1],by linarith [hs.2]⟩
  apply (he hs').trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hw hs).1 (by positivity))
  exact le_of_eq (by field_simp)

theorem multiplier_lower (hq : 0 < q) (hσ : σ.re = q+1) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in leftward, z ∈ Strip.closedStrip →
      window T q (Strip.chi T z) ≤
        C * ‖Complex.exp (σ*p.forward z) / deriv p.chart (p.forward z)‖ := by
  obtain ⟨c,_,hc,_,he⟩ := p.multiplier_bounds hσ
  obtain ⟨C,hC,hw⟩ := p.window_upper hq
  have ht := Complex.continuous_im.continuousAt.tendsto.comp p.forward_small
  refine ⟨C/c,by positivity,?_⟩
  filter_upwards [p.forward_left.eventually he,hw,ht.eventually
    (Icc_mem_nhds (by simp : -1 < (0:ℂ).im) (by simp : (0:ℂ).im < 1))] with z he hw hi hz
  have hs : (p.forward z).im ∈ Icc (-1) (π+1) := by
    change (p.b (Complex.exp z)).im ∈ Icc (-1) 1 at hi
    rw [forward,Complex.add_im]
    exact ⟨by linarith [hz.1,hi.1],add_le_add hz.2 hi.2⟩
  apply (hw hz).trans
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he hs).1 (by positivity))
  exact le_of_eq (by field_simp)

end TetrationEnergy.Single.Rate.EndParam
