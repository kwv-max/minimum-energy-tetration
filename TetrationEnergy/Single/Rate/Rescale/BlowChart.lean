import TetrationEnergy.Single.Rate.Reference.EndSeries
import TetrationEnergy.Single.Rate.Rescale.WeightBase

/-! Rescale a field near an end to expose the translation period. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Metric Real
open Complex (I)
variable {T : ℝ} {D : ℂ} {X Y : ℂ → ℂ} (p : EndParam T D X Y)

variable {a b R : ℝ} {s σ : ℂ} {S H : ℂ → ℂ}

def multiplier (σ s : ℂ) : ℂ := Complex.exp (σ*s) / deriv p.chart s

def weighted (σ : ℂ) (F : ℂ → ℂ) (s : ℂ) : ℂ :=
  p.multiplier σ s * F (p.chart s)

theorem weighted_eq (σ : ℂ) (F : ℂ → ℂ) (s : ℂ) :
    p.weighted σ F s = Complex.exp (σ*s) * p.velocity F s := by
  rw [weighted,multiplier,velocity]; ring

theorem RegularBand.weighted_analytic {p : EndParam T D X Y} (h : p.RegularBand a b R)
    (σ : ℂ) (ha : AnalyticOnNhd ℂ S disk) :
    AnalyticOnNhd ℂ (p.weighted σ S) (halfBand a b R) := by
  rw [show p.weighted σ S = fun s => Complex.exp (σ*s) * p.velocity S s from
    funext (p.weighted_eq σ S)]
  exact fun s hs => (analyticAt_const.mul analyticAt_id).cexp.mul (h.analytic ha s hs)

theorem multiplier_period (hs : σ * D = 2 * (π:ℂ) * I) (s : ℂ) :
    Complex.exp (σ*(s+D)) = Complex.exp (σ*s) := by
  rw [mul_add,hs,Complex.exp_add,Complex.exp_two_pi_mul_I,mul_one]

def Aligned (s : ℂ) : Prop :=
  p.chart s ∈ disk ∧ p.chart (s+D) ∈ disk ∧ deriv p.chart s ≠ 0 ∧
    deriv p.chart (s+D) ≠ 0 ∧ Y (p.chart s) = X (p.chart (s+D)) ∧
    deriv Y (p.chart s) * deriv p.chart s =
      deriv X (p.chart (s+D)) * deriv p.chart (s+D)

theorem RegularBand.aligned {p : EndParam T D X Y}
    (h : p.RegularBand a b R) (hx : AnalyticOnNhd ℂ X disk) (hy : AnalyticOnNhd ℂ Y disk)
    {s : ℂ} (hs : s ∈ halfBand a b R) (ht : s+D ∈ halfBand a b R) :
    p.Aligned s :=
  ⟨(h _ hs).1,(h _ ht).1,(h _ hs).2.2.1,(h _ ht).2.2.1,
    h.matching hs ht,h.dmatching hx hy hs ht⟩

theorem aligned_left (hx : AnalyticOnNhd ℂ X disk) (hy : AnalyticOnNhd ℂ Y disk) :
    ∀ᶠ s in leftward, p.back s ∈ Strip.openStrip → p.back (s+D) ∈ Strip.openStrip →
      p.Aligned s := by
  obtain ⟨R,hR⟩ := cut_left ((p.chart_exact.and p.chart_regular).and
    (exp_leftward.eventually p.c_an.eventually_analyticAt))
  have ho : IsOpen Strip.openStrip := isOpen_Ioo.preimage Complex.continuous_im
  have hc (t : ℂ) (ht : t.re < R) : ContinuousAt p.back t :=
    continuousAt_id.add ((hR t ht).2.continuousAt.comp Complex.continuous_exp.continuousAt)
  have hx' : ∀ᶠ s in leftward, s.re < R := re_leftward.eventually (eventually_lt_atBot R)
  filter_upwards [hx',(leftward_add D).eventually hx'] with s hs ht h₁ h₂
  have hm (u : ℂ) (hu : u.re < R) (hv : (u+D).re < R)
      (ha : p.back u ∈ Strip.openStrip) (hb : p.back (u+D) ∈ Strip.openStrip) :
      Y (p.chart u) = X (p.chart (u+D)) :=
    ((hR _ hu).1.1 ⟨ha.1.le,ha.2.le⟩).2.trans
      ((hR _ hv).1.1 ⟨hb.1.le,hb.2.le⟩).1.symm
  have h₃ : p.chart s ∈ disk := by
    rw [p.chart_eq]; exact Strip.chi_mem_disk p.angle h₁
  have h₄ : p.chart (s+D) ∈ disk := by
    rw [p.chart_eq]; exact Strip.chi_mem_disk p.angle h₂
  have h₅ := (hR _ hs).1.2
  have h₆ := (hR _ ht).1.2
  refine ⟨h₃,h₄,h₅.2,h₆.2,hm s hs ht h₁ h₂,?_⟩
  have hh : ContinuousAt (fun z : ℂ => z+D) s := by fun_prop
  have hw : Y ∘ p.chart =ᶠ[𝓝 s] (X ∘ p.chart) ∘ (fun z => z+D) := by
    filter_upwards [Complex.continuous_re.continuousAt.eventually (gt_mem_nhds hs),
      (Complex.continuous_re.continuousAt.comp hh).eventually (gt_mem_nhds ht),
      (hc s hs).eventually (ho.mem_nhds h₁),
      ((hc _ ht).comp (f := fun z => z+D) hh).eventually (ho.mem_nhds h₂)] with z hz hz' h h'
    exact hm z hz hz' h h'
  have hl := (hy _ h₃).differentiableAt.hasDerivAt.comp s
    h₅.1.differentiableAt.hasDerivAt
  have hr := ((hx _ h₄).differentiableAt.hasDerivAt.comp (s+D)
    h₆.1.differentiableAt.hasDerivAt).comp s ((hasDerivAt_id' s).add_const D)
  exact hl.deriv.symm.trans (hw.deriv_eq.trans (hr.deriv.trans (mul_one _)))

end TetrationEnergy.Single.Rate.EndParam
