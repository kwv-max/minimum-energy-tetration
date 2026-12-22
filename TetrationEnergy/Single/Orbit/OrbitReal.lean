import TetrationEnergy.Single.Orbit.OrbitPhysical
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-! Reflection, the real unit segment and the normalized real Abel
coordinate. No integration or choice of a branch of the logarithm along
the segment is needed. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology Relation
open scoped Real ComplexConjugate

variable {L T t r : ℝ} {σ ψ D X : ℂ → ℂ} {z x : ℂ}

/-- No positive forward iterate of a nonnegative real number belongs to
the half-open unit interval. -/
theorem real_forward (hL : 0 < L) (ht : 0 ≤ t) (q : ReflTransGen (link L X) (t:ℂ) z) :
    z = t ∨ ∃ a : ℝ, 1 ≤ a ∧ z = a := by
  induction q with
  | refl => exact Or.inl rfl
  | @tail w v _ h ih =>
    have hm : ∃ a : ℝ, 0 ≤ a ∧ w = a := by
      rcases ih with he|⟨a,ha,he⟩
      · exact ⟨t,ht,he⟩
      · exact ⟨a,zero_le_one.trans ha,he⟩
    obtain ⟨a,ha,he⟩ := hm
    right
    rw [h.2,he,← ofReal_mul,← ofReal_exp]
    exact ⟨_,Real.one_le_exp_iff.mpr (mul_nonneg hL.le ha),rfl⟩

theorem real_return (hL : 0 < L) (ht : 0 ≤ t) (hr : r < 1)
    (q : ReflTransGen (link L X) (t:ℂ) r) : t = r := by
  rcases real_forward hL ht q with he|⟨a,ha,he⟩
  · exact ofReal_injective he.symm
  · exact (hr.not_ge ((ofReal_injective he).symm ▸ ha)).elim

def alpha (L T : ℝ) (σ ψ : ℂ → ℂ) (t : ℝ) : ℝ :=
  ((logW L T σ ψ t).im - (logW L T σ ψ 0).im) / (2*π)

@[simp] theorem alpha_zero (L T : ℝ) (σ ψ : ℂ → ℂ) : alpha L T σ ψ 0 = 0 := by simp [alpha]

theorem period_ne : period ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero
  (ofReal_ne_zero.mpr Real.pi_ne_zero)) I_ne_zero

namespace Shape
variable (s : Shape L T σ)
include s

theorem reflect_U (hz : z ∈ regionU σ T) : -conj z ∈ regionU σ T := by
  simp only [regionU,band,mem_setOf_eq,neg_im,conj_im,neg_neg,neg_re,conj_re,
    s.horizontal.profile_even s.reflect _ (Ioo_subset_Icc_self (h₁ T)),
    s.horizontal.profile_even s.reflect _ (Ioo_subset_Icc_self (h₀ T))]
  exact hz

theorem logW_reflect (p : Sewing L ψ D) (hx : x ∈ region L (Maps.X L T σ)) :
    logW L T σ ψ (conj x) = -conj (logW L T σ ψ x) := by
  rw [s.region_eq] at hx
  obtain ⟨z,hz,rfl⟩ := hx
  rw [← Maps.J_reflect,s.logW_J ψ (s.reflect_U hz),s.logW_J ψ hz,s.lifted_reflect p hz]

theorem logW_real (p : Sewing L ψ D) (ht : (t:ℂ) ∈ region L (Maps.X L T σ)) :
    (logW L T σ ψ t).re = 0 := by
  have he := congrArg Complex.re (s.logW_reflect p ht)
  rw [conj_ofReal,neg_re,conj_re] at he
  linarith

theorem W_unit (p : Sewing L ψ D) (ht : t ∈ Icc (0:ℝ) 1) :
    ‖W L T σ ψ t‖ = 1 := by
  rw [W,Function.comp_apply,norm_exp,s.logW_real p (s.segment _ ht),Real.exp_zero]

theorem W_injective (p : Sewing L ψ D) :
    InjOn (fun t : ℝ => W L T σ ψ t) (Ico (0:ℝ) 1) := by
  intro t ht r hr he
  rcases s.W_ordered p (s.segment t (Ico_subset_Icc_self ht))
    (s.segment r (Ico_subset_Icc_self hr)) he with q|q
  · exact real_return s.certificate.root.Lpos ht.1 hr.2 q
  · exact (real_return s.certificate.root.Lpos hr.1 ht.2 q).symm

theorem alpha_abel (ψ : ℂ → ℂ) (ht : (t:ℂ) ∈ Maps.X L T σ '' disk) :
    alpha L T σ ψ (Real.exp (L*t)) = alpha L T σ ψ t + 1 := by
  have he := congrArg Complex.im (s.logW_step ψ ht)
  rw [← ofReal_mul,← ofReal_exp,add_im,period,mul_I_im] at he
  have hp : (2*(π:ℂ)).re = 2*π := by simp
  rw [alpha,he,hp,alpha]
  field_simp
  ring

theorem alpha_one (ψ : ℂ → ℂ) : alpha L T σ ψ 1 = 1 := by
  have hz : ((0:ℝ):ℂ) ∈ Maps.X L T σ '' disk :=
    ⟨0,Metric.mem_ball_self zero_lt_one,by rw [s.X_zero,ofReal_zero]⟩
  simpa using s.alpha_abel ψ hz

theorem alpha_analytic (p : Sewing L ψ D) (ht : (t:ℂ) ∈ region L (Maps.X L T σ)) :
    AnalyticAt ℝ (alpha L T σ ψ) t := by
  have ha : AnalyticAt ℂ (logW L T σ ψ) (t:ℂ) := by
    rw [Complex.analyticAt_iff_eventually_differentiableAt]
    filter_upwards [s.open_region.eventually_mem ht] with v hv using (s.logW_regular p hv).1
  exact (ha.im_ofReal.sub analyticAt_const).div analyticAt_const Real.two_pi_pos.ne'

theorem alpha_speed (p : Sewing L ψ D) (ht : (t:ℂ) ∈ region L (Maps.X L T σ)) :
    deriv (logW L T σ ψ) t = period * deriv (alpha L T σ ψ) t := by
  let d := deriv (logW L T σ ψ) t
  have hd := (s.logW_regular p ht).1.hasDerivAt.comp_ofReal
  have hr : HasDerivAt (fun x : ℝ => (logW L T σ ψ x).re) d.re t :=
    reCLM.hasFDerivAt.comp_hasDerivAt _ hd
  have hi : HasDerivAt (fun x : ℝ => (logW L T σ ψ x).im) d.im t :=
    imCLM.hasFDerivAt.comp_hasDerivAt _ hd
  have hr' : d.re = 0 := by
    apply hr.unique
    apply (hasDerivAt_const _ _).congr_of_eventuallyEq
    filter_upwards [continuous_ofReal.continuousAt.eventually (s.open_region.eventually_mem ht)]
      with y hy using s.logW_real p hy
  have hv : HasDerivAt (alpha L T σ ψ) (d.im / (2*π)) t :=
    (hi.sub_const _).div_const _
  change d = _
  rw [hv.deriv,period,ofReal_div,ofReal_mul,ofReal_ofNat]
  have he := re_add_im d
  rw [hr',ofReal_zero,zero_add] at he
  calc
    d = (d.im:ℂ)*I := he.symm
    _ = _ := by field_simp [Real.pi_ne_zero]

theorem W_fits (p : Sewing L ψ D) :
    FitsReal (W L T σ ψ) (deriv (alpha L T σ ψ)) := by
  refine ⟨period,period_ne,fun t ht => ?_⟩
  rw [s.W_speed p (s.segment t ht)]
  exact s.alpha_speed p (s.segment _ ht)

theorem alpha_ne (p : Sewing L ψ D) (ht : t ∈ Icc (0:ℝ) 1) :
    deriv (alpha L T σ ψ) t ≠ 0 := by
  intro h
  have hx := s.segment _ ht
  apply (s.logW_regular p hx).2
  rw [s.alpha_speed p hx,h,ofReal_zero,mul_zero]

theorem alpha_pos (p : Sewing L ψ D) (ht : t ∈ Icc (0:ℝ) 1) :
    0 < deriv (alpha L T σ ψ) t := by
  have ha : AnalyticOnNhd ℝ (alpha L T σ ψ) (Icc 0 1) :=
    fun x hx => s.alpha_analytic p (s.segment x hx)
  obtain ⟨a,ha',he⟩ := exists_deriv_eq_slope (alpha L T σ ψ) zero_lt_one ha.continuousOn
    (fun x hx => (ha x (Ioo_subset_Icc_self hx)).differentiableAt.differentiableWithinAt)
  have hp : 0 < deriv (alpha L T σ ψ) a := by
    rw [he,s.alpha_one,alpha_zero]
    norm_num
  by_contra! hn
  obtain ⟨b,hb,h₀⟩ := isPreconnected_Icc.intermediate_value ht (Ioo_subset_Icc_self ha')
    ha.deriv.continuousOn (show (0:ℝ) ∈ Icc _ _ from ⟨hn,hp.le⟩)
  exact s.alpha_ne p hb h₀

theorem alpha_mono (p : Sewing L ψ D) :
    StrictMonoOn (alpha L T σ ψ) (Icc (0:ℝ) 1) :=
  strictMonoOn_of_deriv_pos (convex_Icc _ _)
    (fun x hx => (s.alpha_analytic p (s.segment x hx)).continuousAt.continuousWithinAt)
    (fun _ hx => s.alpha_pos p (interior_subset hx))

theorem alpha_bijective (p : Sewing L ψ D) :
    BijOn (alpha L T σ ψ) (Icc (0:ℝ) 1) (Icc (0:ℝ) 1) := by
  have hc : ContinuousOn (alpha L T σ ψ) (Icc 0 1) :=
    fun x hx => (s.alpha_analytic p (s.segment x hx)).continuousAt.continuousWithinAt
  have hm := s.alpha_mono p
  have hl := left_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  have hr := right_mem_Icc.mpr (zero_le_one : (0:ℝ) ≤ 1)
  refine ⟨fun t ht => ?_,hm.injOn,?_⟩
  · simpa [s.alpha_one] using
      (show alpha L T σ ψ t ∈ Icc (alpha L T σ ψ 0) (alpha L T σ ψ 1) from
        ⟨hm.monotoneOn hl ht ht.1,hm.monotoneOn ht hr ht.2⟩)
  · have hs := isPreconnected_Icc.intermediate_value hl hr hc
    rw [alpha_zero,s.alpha_one] at hs
    exact hs

/-- The real interval traverses the entire unit circle exactly once. -/
theorem W_circle (p : Sewing L ψ D) :
    BijOn (fun t : ℝ => W L T σ ψ t) (Ico (0:ℝ) 1) {z : ℂ | ‖z‖ = 1} := by
  refine ⟨fun _ ht => s.W_unit p (Ico_subset_Icc_self ht),s.W_injective p,?_⟩
  intro y hy
  change ‖y‖ = 1 at hy
  have hn := norm_ne_zero_iff.mp (hy.trans_ne one_ne_zero)
  let c := (logW L T σ ψ 0).im
  obtain ⟨v,hv,rfl⟩ := (exp_slice (fun _ => c)).surjOn (show y ∈ ({0}ᶜ : Set ℂ) from hn)
  change v.im ∈ Ico c (c + 2*π) at hv
  rw [norm_exp,Real.exp_eq_one_iff] at hy
  have ht : (v.im - c) / (2*π) ∈ Ico (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hv.1) Real.two_pi_pos.le,
      (div_lt_iff₀ Real.two_pi_pos).mpr (by linarith only [hv.2])⟩
  obtain ⟨t,hr,he⟩ := (s.alpha_bijective p).surjOn (Ico_subset_Icc_self ht)
  refine ⟨t,⟨hr.1,lt_of_le_of_ne hr.2 ?_⟩,?_⟩
  · rintro rfl
    rw [s.alpha_one] at he
    exact ht.2.ne he.symm
  · apply congrArg Complex.exp
    apply Complex.ext
    · exact (s.logW_real p (s.segment t hr)).trans hy.symm
    · rw [alpha] at he
      exact sub_left_inj.mp ((div_left_inj' Real.two_pi_pos.ne').mp he)

end Shape
end TetrationEnergy.Single.Orbit
