import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Sharp coefficients from a real-part bound

For f with |Re f| < ω we send f to the unit disk by exponentiating
iπf/(2ω) and applying a fractional linear map. Cauchy's estimate gives
the sharp first coefficient. Applying the same argument to the even
part of f removes the quadratic chain-rule term for the second.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Contour
open Set Filter Metric Topology Real
open Complex (I)
open scoped ComplexConjugate
variable {f g : ℂ → ℂ} {x z w : ℂ} {s ω : ℝ}

theorem second_comp (hg : AnalyticAt ℂ g (f x)) (hf : AnalyticAt ℂ f x) :
    deriv (deriv (g ∘ f)) x =
      deriv (deriv g) (f x) * (deriv f x)^2 + deriv g (f x) * deriv (deriv f) x := by
  have he : deriv (g ∘ f) =ᶠ[𝓝 x] (fun z => deriv g (f z) * deriv f z) := by
    filter_upwards [hf.eventually_analyticAt,hf.continuousAt.eventually hg.eventually_analyticAt]
      with y hy hg'
    exact (hg'.differentiableAt.hasDerivAt.comp y hy.differentiableAt.hasDerivAt).deriv
  have h := (hg.deriv.differentiableAt.hasDerivAt.comp x hf.differentiableAt.hasDerivAt).fun_mul
    hf.deriv.differentiableAt.hasDerivAt
  rw [he.deriv_eq]
  simpa only [Function.comp_def,pow_two,← mul_assoc] using h.deriv

theorem unit_coeff (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, ‖f z‖ ≤ 1) (n : ℕ) :
    ‖iteratedDeriv n f 0‖ ≤ n.factorial := by
  have ht : Tendsto (fun r : ℝ => (n.factorial:ℝ)*1 / r^n) (𝓝[<] 1)
      (𝓝 (n.factorial:ℝ)) := by
    simpa using (show ContinuousAt (fun r : ℝ => (n.factorial:ℝ)*1 / r^n) 1 from
      by fun_prop (disch := simp)).continuousWithinAt (s := Iio 1) |>.tendsto
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin,Eventually.filter_mono nhdsWithin_le_nhds
    (lt_mem_nhds (zero_lt_one : (0:ℝ) < 1))] with r hr hp
  have hi : closedBall (0:ℂ) r ⊆ ball 0 1 := closedBall_subset_ball hr
  apply Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hp _
    (fun z hz => hb z (hi (sphere_subset_closedBall hz)))
  apply DifferentiableOn.diffContOnCl
  rw [closure_ball _ hp.ne']
  exact (hf.mono hi).differentiableOn

private def wave (s : ℝ) (z : ℂ) := Complex.exp ((s:ℂ)*I*z)
private def centerMap (s : ℝ) (w z : ℂ) :=
  (wave s z-wave s w)/(wave s z+conj (wave s w))

private theorem wave_pos (hs : 0 < s) (hz : |z.re| < ω) (hw : s*ω = π/2) :
    0 < (wave s z).re := by
  rw [wave,Complex.exp_re]
  apply mul_pos (Real.exp_pos _)
  apply cos_pos_of_mem_Ioo
  rw [mem_Ioo,← abs_lt]
  simpa only [Complex.mul_im,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,Complex.I_im,
    Complex.I_re,mul_one,mul_zero,zero_mul,sub_zero,zero_add,add_zero,abs_mul,abs_of_pos hs,hw]
    using mul_lt_mul_of_pos_left hz hs

private theorem center_ne (hz : 0 < (wave s z).re) (hw : 0 < (wave s w).re) :
    wave s z + conj (wave s w) ≠ 0 := by
  intro he
  have hg := congrArg Complex.re he
  rw [Complex.add_re,Complex.conj_re,Complex.zero_re] at hg
  exact (add_pos hz hw).ne' hg

private theorem center_analytic (hz : 0 < (wave s z).re) (hw : 0 < (wave s w).re) :
    AnalyticAt ℂ (centerMap s w) z := by
  have ha : AnalyticAt ℂ (wave s) z := by unfold wave; fun_prop
  exact (ha.sub analyticAt_const).div (ha.add analyticAt_const) (center_ne hz hw)

private theorem center_bound (hz : 0 < (wave s z).re) (hw : 0 < (wave s w).re) :
    ‖centerMap s w z‖ ≤ 1 := by
  rw [centerMap,norm_div,div_le_one (norm_pos_iff.mpr (center_ne hz hw))]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [← Complex.normSq_eq_norm_sq,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
    Complex.normSq_add,Complex.normSq_conj,Complex.conj_conj,Complex.mul_re,
    Complex.mul_re,Complex.conj_re,Complex.conj_im]
  linarith only [mul_pos hz hw]

private theorem center_deriv (hs : 0 < s) (hw : 0 < (wave s w).re) :
    s/2 ≤ ‖deriv (centerMap s w) w‖ := by
  have hd : HasDerivAt (wave s) (wave s w * ((s:ℂ)*I)) w := by
    simpa only [wave,mul_one] using! ((hasDerivAt_id' w).const_mul ((s:ℂ)*I)).cexp
  have hn := center_ne hw hw
  have he : deriv (centerMap s w) w =
      (wave s w * ((s:ℂ)*I)) / (wave s w + conj (wave s w)) := by
    have h := (hd.sub_const (wave s w)).fun_div (hd.add_const (conj (wave s w))) hn
    refine h.deriv.trans ?_
    rw [sub_self,zero_mul,sub_zero]
    field_simp
  rw [he,norm_div,norm_mul,norm_mul,Complex.norm_real,Real.norm_of_nonneg hs.le,
    Complex.norm_I,mul_one,le_div_iff₀ (norm_pos_iff.mpr hn)]
  have h := norm_add_le (wave s w) (conj (wave s w))
  rw [Complex.norm_conj] at h
  linarith only [mul_le_mul_of_nonneg_left h hs.le]

private theorem disk_aux (hω : 0 < ω) (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, |(f z).re| < ω) :
    ‖deriv f 0‖ ≤ 4/π*ω ∧ (deriv f 0 = 0 → ‖deriv (deriv f) 0‖ ≤ 8/π*ω) := by
  let s := π/(2*ω)
  have hs : 0 < s := by unfold s; positivity
  have he : s*ω = π/2 := by unfold s; field_simp
  have hp (z : ℂ) (hz : z ∈ ball (0:ℂ) 1) : 0 < (wave s (f z)).re :=
    wave_pos hs (hb z hz) he
  have hz : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  let g := centerMap s (f 0)
  have hg : AnalyticOnNhd ℂ (g ∘ f) (ball 0 1) :=
    fun z h => (center_analytic (hp z h) (hp _ hz)).comp (hf _ h)
  have hgb : ∀ z ∈ ball (0:ℂ) 1, ‖(g ∘ f) z‖ ≤ 1 :=
    fun z h => center_bound (hp z h) (hp _ hz)
  have hd : s/2 ≤ ‖deriv g (f 0)‖ := center_deriv hs (hp _ hz)
  have ha : AnalyticAt ℂ g (f 0) := center_analytic (hp _ hz) (hp _ hz)
  constructor
  · have hh := unit_coeff hg hgb 1
    rw [iteratedDeriv_one,(ha.differentiableAt.hasDerivAt.comp 0
      (hf _ hz).differentiableAt.hasDerivAt).deriv,norm_mul,Nat.factorial_one,Nat.cast_one] at hh
    have hb' := (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans hh
    unfold s at hb'
    field_simp at hb' ⊢
    linarith only [hb']
  · intro h0
    have hh := unit_coeff hg hgb 2
    rw [iteratedDeriv_succ,iteratedDeriv_one,second_comp ha (hf _ hz),h0,zero_pow
      (by decide : 2 ≠ 0),mul_zero,zero_add,norm_mul] at hh
    norm_num [Nat.factorial] at hh
    have hb' := (mul_le_mul_of_nonneg_right hd (norm_nonneg _)).trans hh
    unfold s at hb'
    field_simp at hb' ⊢
    linarith only [hb']

private theorem even_part (hf : AnalyticOnNhd ℂ f (ball 0 1)) :
    AnalyticOnNhd ℂ (fun z => f z + f (-z)) (ball 0 1) ∧
    deriv (fun z => f z + f (-z)) 0 = 0 ∧
    deriv (deriv (fun z => f z + f (-z))) 0 = 2 * deriv (deriv f) 0 := by
  have hn : AnalyticOnNhd ℂ (fun z => f (-z)) (ball 0 1) := by
    intro z hz
    have hz' : -z ∈ ball (0:ℂ) 1 := by simpa using hz
    exact (hf _ hz').comp (show AnalyticAt ℂ (fun z : ℂ => -z) z by fun_prop)
  have hz : (0:ℂ) ∈ ball 0 1 := mem_ball_self zero_lt_one
  refine ⟨fun z h => (hf _ h).add (hn _ h),?_,?_⟩
  · rw [deriv_fun_add (hf _ hz).differentiableAt (hn _ hz).differentiableAt,
      deriv_comp_neg,neg_zero,add_neg_cancel]
  · have h := iteratedDeriv_fun_add (n := 2) (hf _ hz).contDiffAt (hn _ hz).contDiffAt
    rw [iteratedDeriv_comp_neg,neg_zero] at h
    norm_num [iteratedDeriv_succ,iteratedDeriv_one,two_mul] at h ⊢
    exact h

private theorem second_aux (hω : 0 < ω) (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, |(f z).re| < ω) :
    ‖deriv (deriv f) 0‖ ≤ 8/π*ω := by
  obtain ⟨he,h₁,h₂⟩ := even_part hf
  have hh := (disk_aux (add_pos hω hω) he (fun z hz => by
    have hz' : -z ∈ ball (0:ℂ) 1 := by simpa using hz
    rw [Complex.add_re]
    exact (abs_add_le _ _).trans_lt (add_lt_add (hb z hz) (hb _ hz')))).2 h₁
  rw [h₂,norm_mul,Complex.norm_ofNat] at hh
  linarith only [hh]

/-- The two sharp real-part bounds A13. -/
theorem real_part_derivs (hf : AnalyticOnNhd ℂ f (ball 0 1))
    (hb : ∀ z ∈ ball (0:ℂ) 1, |(f z).re| ≤ ω) :
    ‖deriv f 0‖ ≤ 4/π*ω ∧ ‖deriv (deriv f) 0‖ ≤ 8/π*ω := by
  have h₀ := (abs_nonneg _).trans (hb _ (mem_ball_self zero_lt_one))
  have he : ∀ᶠ t : ℝ in 𝓝[>] ω, ‖deriv f 0‖ ≤ 4/π*t ∧ ‖deriv (deriv f) 0‖ ≤ 8/π*t := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hp := h₀.trans_lt (show ω < t from ht)
    have hm := fun z hz => (hb z hz).trans_lt (show ω < t from ht)
    exact ⟨(disk_aux hp hf hm).1,second_aux hp hf hm⟩
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] ω) (𝓝 ω) := nhdsWithin_le_nhds
  exact ⟨ge_of_tendsto (ht.const_mul (4/π)) (he.mono fun _ h => h.1),
    ge_of_tendsto (ht.const_mul (8/π)) (he.mono fun _ h => h.2)⟩

end TetrationEnergy.Single.Contour
