import TetrationEnergy.Single.Rate.Reference.EndSeries
import TetrationEnergy.Single.Rate.Reference.CollarBase

/-! The periodic chart splits into a holomorphic germ in the original
variable and a remainder of order Re(σ)+1 on an extended strip. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Metric Real
open Complex (I)
variable {T : ℝ} {D : ℂ} {X Y : ℂ → ℂ} (p : EndParam T D X Y)

variable {a b R : ℝ} {s σ : ℂ} {g S : ℂ → ℂ}

def initial (g : ℂ → ℂ) (w : ℂ) :=
  g 0 * (deriv p.P (p.Q w) * p.Q w)

def extended (σ : ℂ) (g : ℂ → ℂ) (z : ℂ) :=
  g (Complex.exp (σ*p.forward z)) * deriv p.chart (p.forward z)

theorem initial_an (g : ℂ → ℂ) : AnalyticAt ℂ (p.initial g) (Maps.a T) := by
  have h : AnalyticAt ℂ (deriv p.P) (p.Q (Maps.a T)) := by
    rw [p.Q_zero]; exact p.P_an.deriv
  exact analyticAt_const.mul ((h.comp p.Q_an).mul p.Q_an)

theorem initial_zero (g : ℂ → ℂ) : p.initial g (Maps.a T) = 0 := by
  simp [initial,p.Q_zero]

theorem forward_an : ∀ᶠ z in leftward, AnalyticAt ℂ p.forward z := by
  filter_upwards [exp_leftward.eventually p.b_an.eventually_analyticAt] with z hz
  exact analyticAt_id.add (hz.comp (f := Complex.exp) (by fun_prop))

theorem forward_wide (R : ℝ) : ∀ᶠ z in leftward, z.im ∈ Icc (-1) (π+1) →
    p.forward z ∈ halfBand (-3) (π+3) R ∧ (p.forward z).re ≤ z.re + 1 := by
  have hi := Complex.continuous_im.continuousAt.tendsto.comp p.forward_small
  have hr := Complex.continuous_re.continuousAt.tendsto.comp p.forward_small
  filter_upwards [p.forward_left.eventually (re_leftward.eventually (eventually_lt_atBot R)),
    hi.eventually (Icc_mem_nhds (by simp : -1 < (0:ℂ).im) (by simp : (0:ℂ).im < 1)),
    hr.eventually (ge_mem_nhds (by simp : (0:ℂ).re < 1))] with z hz h h' h₁
  change (p.b (Complex.exp z)).im ∈ Icc _ _ at h
  refine ⟨⟨?_,hz⟩,add_le_add_right h' _⟩
  simp only [forward,Complex.add_im,mem_Ioo]
  constructor <;> linarith [h.1,h.2,h₁.1,h₁.2]

theorem extended_an (he : 0 < σ.re) (hg : AnalyticAt ℂ g 0) :
    ∀ᶠ z in leftward, z.im ∈ Icc (-1) (π+1) → AnalyticAt ℂ (p.extended σ g) z := by
  obtain ⟨R,hR⟩ := period_eventually (-3) (π+3) he
    (hg.eventually_analyticAt.filter_mono nhdsWithin_le_nhds)
  filter_upwards [p.forward_an,p.forward_left.eventually p.derivative,
    p.forward_wide R] with z hz h hw hi
  exact ((hR _ (hw hi).1).comp (f := fun z => Complex.exp (σ*p.forward z)) (analyticAt_const.mul hz).cexp).mul (h.1.deriv.comp hz)

theorem remainder (he : 0 < σ.re) (hg : AnalyticAt ℂ g 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in leftward, z.im ∈ Icc (-1) (π+1) →
      ‖p.extended σ g z - p.initial g (Strip.chi T z)‖ ≤ C * Real.exp ((σ.re+1)*z.re) := by
  obtain ⟨K,R,hK,_,hk⟩ := period_remainder (a := -3) (b := π+3) (R := 0)
    (f := fun s => g (Complex.exp (σ*s))) he hg (fun _ _ => rfl)
  obtain ⟨_,B,_,hB,hb⟩ := p.deriv_bounds
  refine ⟨K * B * Real.exp (σ.re+1),by positivity,?_⟩
  filter_upwards [p.forward_wide R,p.Q_chi,p.forward_left.eventually p.derivative,
    p.forward_left.eventually hb] with z hz hq hd hb' hi
  obtain ⟨hw,hr⟩ := hz hi
  rw [extended,initial,hq,← hd.2,← sub_mul,norm_mul]
  calc
    _ ≤ K * Real.exp (σ.re*(p.forward z).re) * (B * Real.exp (p.forward z).re) :=
      mul_le_mul (hk _ hw) hb'.2 (norm_nonneg _) (by positivity)
    _ = K * B * Real.exp ((σ.re+1)*(p.forward z).re) := by
      rw [add_mul,one_mul,Real.exp_add]; ring
    _ ≤ K * B * Real.exp ((σ.re+1)*(z.re+1)) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hr
        (by positivity))) (by positivity)
    _ = _ := by rw [mul_add,mul_one,Real.exp_add]; ring

theorem forward_core {a' b' : ℝ} (ha : a < a') (hb : b' < b) (R : ℝ) :
    ∀ᶠ z in leftward, z.im ∈ Ioo a' b' → p.forward z ∈ halfBand a b R := by
  have hi := Complex.continuous_im.continuousAt.tendsto.comp p.forward_small
  filter_upwards [p.forward_left.eventually (re_leftward.eventually (eventually_lt_atBot R)),
    hi.eventually (Ioo_mem_nhds (show a-a' < (0:ℂ).im by simp; exact ha)
      (show (0:ℂ).im < b-b' by simp; exact hb))] with z hz h h'
  change (p.b (Complex.exp z)).im ∈ Ioo _ _ at h
  refine ⟨?_,hz⟩
  simp only [forward,Complex.add_im,mem_Ioo]
  constructor <;> linarith [h.1,h.2,h'.1,h'.2]

theorem extended_core {a' b' : ℝ} (ha : a < a') (hb : b' < b)
    (hf : ∀ z ∈ halfBand a b R, p.velocity S z = g (Complex.exp (σ*z))) :
    ∃ r : ℝ, EqOn (p.extended σ g) (S ∘ Strip.chi T) (halfBand a' b' r) := by
  obtain ⟨r,hr⟩ := cut_left (((p.forward_core ha hb R).and p.chart_forward).and
    (p.forward_left.eventually p.chart_regular))
  refine ⟨r,fun z hz => ?_⟩
  obtain ⟨⟨h₁,h₂⟩,_,h₃⟩ := hr _ hz.2
  rw [extended,←hf _ (h₁ hz.1),velocity,div_mul_cancel₀ _ h₃,h₂]
  rfl

end TetrationEnergy.Single.Rate.EndParam
