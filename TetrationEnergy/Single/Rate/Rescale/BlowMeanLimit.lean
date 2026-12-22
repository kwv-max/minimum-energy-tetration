import TetrationEnergy.Single.Rate.Rescale.Average
import TetrationEnergy.Single.Rate.Rescale.BlowBase
import TetrationEnergy.Single.Rate.Rescale.BlowChart
import TetrationEnergy.Single.Rate.Rescale.WindowChartMultiplier

/-! The Hardy bound is uniform near the left end on an interior band.
Multiplication by the exponential factor therefore fixes the integration
constant in the tilted mean, separately for each field. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Metric Real
open Complex (I)
variable {T a b R y q B c C L κ ν d : ℝ} {D σ : ℂ} {X Y F H S : ℂ → ℂ}

theorem weighted_tilted_zero (p : EndParam T D X Y)
    (ha : 0 < a) (hb : b < π) (hd : 0 < D.im) (hl : a < y) (hh : y+D.im < b)
    (hq : 0 < q) (hσ : σ.re = q+1) (hg : DiskGrowth T B F) :
    Tendsto (tilted D (fun w => p.weighted σ F (w + (y:ℂ)*I))) atBot (𝓝 0) := by
  have hg' : DiskGrowth T (|B|+1) F := by
    intro w hw
    apply (hg w hw).trans
    exact mul_le_mul_of_nonneg_right (by nlinarith [sq_abs B,abs_nonneg B]) (norm_nonneg _)
  obtain ⟨K,hK,hgK⟩ := p.chart_bound ha hb (by linarith) (by positivity) hg'
  obtain ⟨A,hA,hm⟩ := p.multiplier_exp_upper hq hσ
  have ht : Tendsto (fun z : ℂ => A * exp (q*z.re) * K) leftward (𝓝 0) := by
    have hf := Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_pos hq).mpr re_leftward)
    simpa only [Function.comp_def,mul_zero,zero_mul] using (hf.const_mul A).mul_const K
  apply tilted_limit_zero
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  obtain ⟨r,hr⟩ := cut_left ((hgK.and hm).and (ht.eventually (gt_mem_nhds hε)))
  filter_upwards [eventually_lt_atBot (r - |D.re|)] with x hx
  intro t ht'
  let z := (x:ℂ) + (t:ℂ)*D + (y:ℂ)*I
  have hz : z ∈ halfBand a b r := blow_segment_mem hd hl hh hx ht'
  obtain ⟨⟨h₁,h₂⟩,h₃⟩ := hr z hz.2
  have hi : z.im ∈ Icc (-1) (π+1) := ⟨by linarith [hz.1.1],by linarith [hz.1.2]⟩
  rw [Pi.zero_apply,dist_zero_left]
  change ‖p.weighted σ F z‖ < ε
  rw [weighted,multiplier,norm_mul]
  exact (mul_le_mul (h₂ hi) (h₁ hz.1) (norm_nonneg _) (by positivity)).trans_lt h₃

theorem RegularBand.weighted_tilted_bound {p : EndParam T D X Y} (h : p.RegularBand a b R)
    (ha : 0 < a) (hb : b < π) (hd : 0 < D.im) (hl : a < y) (hh : y+D.im < b)
    (hq : 1 < q) (hσ : σ.re = q+1) (hg : DiskGrowth T B F)
    (hf : AnalyticOnNhd ℂ F disk) (n : ℕ) (hc : 0 < c) (hC : 0 < C)
    (hj : ∀ z ∈ halfBand a b R, z+D ∈ halfBand a b R →
      ‖p.weighted σ F (z+D) - p.weighted σ F z‖ ≤
        C * exp (q*z.re) * exp (-c*((n:ℝ)+1)*exp z.re)) (x : ℝ) (hx : x < R - |D.re|) :
    ‖tilted D (fun w => p.weighted σ F (w + (y:ℂ)*I)) x‖ ≤
      tiltedConstant D q c C * decay q n := by
  have hn : D ≠ 0 := by intro he; simp [he] at hd
  apply tilted_bound n hn hq hc hC _
    (p.weighted_tilted_zero ha hb hd hl hh (zero_lt_one.trans hq) hσ hg) _ x hx
  · intro z hz t ht
    have hu := h.weighted_analytic σ hf _ (blow_segment_mem hd hl hh hz ht)
    exact hu.comp (f := fun w : ℂ => w + (y:ℂ)*I) (x := (z:ℂ) + (t:ℂ)*D) (by fun_prop)
  intro z hz
  have h₀ := blow_segment_mem hd hl hh hz (left_mem_Icc.mpr zero_le_one)
  have h₁ := blow_segment_mem hd hl hh hz (right_mem_Icc.mpr zero_le_one)
  simp only [Complex.ofReal_zero,zero_mul,add_zero] at h₀
  simp only [Complex.ofReal_one,one_mul,add_right_comm (z:ℂ) D] at h₁
  simpa only [Complex.add_re,Complex.mul_I_re,Complex.ofReal_re,Complex.ofReal_im,
    neg_zero,add_zero,add_right_comm (z:ℂ) D] using hj _ h₀ h₁

end TetrationEnergy.Single.Rate.EndParam

