import TetrationEnergy.Single.Rate.Reference.EndCharts
import TetrationEnergy.Single.Rate.Reference.Period

/-! Quantitative control of the exact coordinate on a smaller strip. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Metric Real
open Complex (I)
variable {T : ℝ} {D : ℂ} {X Y : ℂ → ℂ} (p : EndParam T D X Y)

variable {a b R : ℝ} {z : ℂ}

theorem derivative : ∀ᶠ s in leftward, AnalyticAt ℂ p.chart s ∧
    deriv p.chart s = deriv p.P (Complex.exp s) * Complex.exp s := by
  filter_upwards [exp_leftward.eventually p.P_an.eventually_analyticAt] with s hs
  exact ⟨hs.comp (f := Complex.exp) (by fun_prop),
    (hs.differentiableAt.hasDerivAt.comp s (Complex.hasDerivAt_exp s)).deriv⟩

theorem deriv_bounds : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ s in leftward,
    c * Real.exp s.re ≤ ‖deriv p.chart s‖ ∧ ‖deriv p.chart s‖ ≤ C * Real.exp s.re := by
  have hn := norm_pos_iff.mpr p.P_ne
  refine ⟨‖deriv p.P 0‖/2,‖deriv p.P 0‖+1,by positivity,by positivity,?_⟩
  have ht := p.P_an.deriv.continuousAt.norm.tendsto.comp exp_leftward
  filter_upwards [p.derivative,ht.eventually (Icc_mem_nhds (half_lt_self hn)
    (lt_add_one _))] with s hd hs
  rw [hd.2,norm_mul,Complex.norm_exp]
  exact ⟨mul_le_mul_of_nonneg_right hs.1 (Real.exp_pos _).le,
    mul_le_mul_of_nonneg_right hs.2 (Real.exp_pos _).le⟩

theorem back_left : Tendsto p.back leftward leftward := by
  apply tendsto_comap_iff.mpr
  apply tendsto_atBot.mpr
  intro A
  have ht := Complex.continuous_re.continuousAt.tendsto.comp p.back_small
  filter_upwards [re_leftward.eventually (eventually_le_atBot (A-1)),
    ht.eventually (ge_mem_nhds (by simp : (0:ℂ).re < 1))] with s hs h
  exact (add_le_add hs h).trans (sub_add_cancel A 1).le

theorem forward_left : Tendsto p.forward leftward leftward := by
  apply tendsto_comap_iff.mpr
  apply tendsto_atBot.mpr
  intro A
  have ht := Complex.continuous_re.continuousAt.tendsto.comp p.forward_small
  filter_upwards [re_leftward.eventually (eventually_le_atBot (A-1)),
    ht.eventually (ge_mem_nhds (by simp : (0:ℂ).re < 1))] with s hs h
  exact (add_le_add hs h).trans (sub_add_cancel A 1).le

theorem back_im (ha : 0 < a) (hb : b < π) :
    ∀ᶠ s in leftward, s.im ∈ Ioo a b → (p.back s).im ∈ Icc (a/2) ((b+π)/2) := by
  have ht := Complex.continuous_im.continuousAt.tendsto.comp p.back_small
  filter_upwards [ht.eventually (Ioo_mem_nhds (show -(a/2) < (0:ℂ).im by
      simp only [Complex.zero_im]; linarith)
    (show (0:ℂ).im < (π-b)/2 by simp only [Complex.zero_im]; linarith))] with s hs h
  change (p.c (Complex.exp s)).im ∈ Ioo _ _ at hs
  simp only [back,Complex.add_im,mem_Icc]
  constructor <;> linarith [hs.1,hs.2,h.1,h.2]

theorem back_strip (ha : 0 < a) (hb : b < π) :
    ∀ᶠ s in leftward, s.im ∈ Ioo a b → p.back s ∈ Strip.openStrip := by
  filter_upwards [p.back_im ha hb] with s hs h
  exact ⟨lt_of_lt_of_le (by linarith : 0 < a/2) (hs h).1,
    lt_of_le_of_lt (hs h).2 (by linarith)⟩

theorem chart_disk (ha : 0 < a) (hb : b < π) :
    ∀ᶠ s in leftward, s.im ∈ Ioo a b → p.chart s ∈ disk := by
  filter_upwards [p.back_strip ha hb] with s hs h
  rw [p.chart_eq]
  exact Strip.chi_mem_disk p.angle (hs h)

theorem chart_regular :
    ∀ᶠ s in leftward, AnalyticAt ℂ p.chart s ∧ deriv p.chart s ≠ 0 := by
  obtain ⟨c,C,hc,_,h⟩ := p.deriv_bounds
  filter_upwards [p.derivative,h] with s hs h
  exact ⟨hs.1,norm_pos_iff.mp (lt_of_lt_of_le (by positivity) h.1)⟩

theorem chart_exact : ∀ᶠ s in leftward, p.back s ∈ Strip.closedStrip →
    X (p.chart s) = p.Φ s ∧ Y (p.chart s) = p.Φ (s+D) := by
  filter_upwards [p.forward_back,p.back_left.eventually
    (re_leftward.eventually (eventually_le_atBot p.R))] with s he hs h
  rw [p.chart_eq]
  have hc := p.charts _ h hs
  have he' : p.back s + p.b (Complex.exp (p.back s)) = s := he
  rwa [add_right_comm (p.back s) D,he'] at hc

def RegularBand (a b R : ℝ) : Prop :=
  ∀ s ∈ halfBand a b R, p.chart s ∈ disk ∧ AnalyticAt ℂ p.chart s ∧
    deriv p.chart s ≠ 0 ∧ X (p.chart s) = p.Φ s ∧ Y (p.chart s) = p.Φ (s+D)

theorem regular_left (ha : 0 < a) (hb : b < π) : ∃ R : ℝ, p.RegularBand a b R := by
  obtain ⟨R,hR⟩ := cut_left ((((p.back_strip ha hb).and
    (p.chart_disk ha hb)).and p.chart_regular).and p.chart_exact)
  refine ⟨R,fun s hs => ?_⟩
  obtain ⟨⟨⟨h,h'⟩,han,hne⟩,he⟩ := hR s hs.2
  exact ⟨h' hs.1,han,hne,he ⟨(h hs.1).1.le,(h hs.1).2.le⟩⟩

theorem RegularBand.mono {p : EndParam T D X Y} {r : ℝ}
    (h : p.RegularBand a b R) (hr : r ≤ R) : p.RegularBand a b r :=
  fun z hz => h z (halfBand_mono hr hz)

theorem RegularBand.matching {p : EndParam T D X Y}
    (h : p.RegularBand a b R) {s : ℂ} (hs : s ∈ halfBand a b R)
    (ht : s+D ∈ halfBand a b R) :
    Y (p.chart s) = X (p.chart (s+D)) :=
  (h s hs).2.2.2.2.trans (h _ ht).2.2.2.1.symm

theorem RegularBand.dmatching {p : EndParam T D X Y}
    (h : p.RegularBand a b R) (hx : AnalyticOnNhd ℂ X disk) (hy : AnalyticOnNhd ℂ Y disk)
    {s : ℂ} (hs : s ∈ halfBand a b R) (ht : s+D ∈ halfBand a b R) :
    deriv Y (p.chart s) * deriv p.chart s =
      deriv X (p.chart (s+D)) * deriv p.chart (s+D) := by
  have hw : Y ∘ p.chart =ᶠ[𝓝 s] (X ∘ p.chart) ∘ (fun z => z+D) := by
    filter_upwards [(halfBand_open _ _ _).mem_nhds hs,
      (continuousAt_id.add continuousAt_const).eventually
        ((halfBand_open _ _ _).mem_nhds ht)] with z hz hz'
    exact h.matching hz hz'
  have h₁ := (hy _ (h s hs).1).differentiableAt.hasDerivAt.comp s
    (h s hs).2.1.differentiableAt.hasDerivAt
  have h₂ := ((hx _ (h _ ht).1).differentiableAt.hasDerivAt.comp (s+D)
    (h _ ht).2.1.differentiableAt.hasDerivAt).comp s ((hasDerivAt_id' s).add_const D)
  exact h₁.deriv.symm.trans (hw.deriv_eq.trans (h₂.deriv.trans (mul_one _)))

end TetrationEnergy.Single.Rate.EndParam
