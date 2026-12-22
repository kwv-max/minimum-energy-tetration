import TetrationEnergy.Single.Orbit.OrbitGrowth
import TetrationEnergy.Single.Orbit.OrbitReal

/-! A univalent Abel coordinate on the physical union. Its additive
normalization here is zero at 1. The interval parameter alpha used for
the derivative is zero at 0, and differs by exactly one. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Relation
open scoped Real ComplexConjugate

variable {L T t : ℝ} {σ ψ D : ℂ → ℂ} {x y : ℂ}

/-- Single-valued Abel coordinate normalized at the physical point 1. -/
def abelValue (L T : ℝ) (σ ψ : ℂ → ℂ) (x : ℂ) :=
  (logW L T σ ψ x - logW L T σ ψ 1) / period

@[simp] theorem abelValue_one (L T : ℝ) (σ ψ : ℂ → ℂ) : abelValue L T σ ψ 1 = 0 := by
  simp [abelValue]

namespace Shape
variable (s : Shape L T σ)
include s

theorem logW_chain (ψ : ℂ → ℂ) (q : ReflTransGen (link L (Maps.X L T σ)) x y) :
    x = y ∨ (logW L T σ ψ x).im < (logW L T σ ψ y).im := by
  induction q with
  | refl => exact Or.inl rfl
  | @tail u v _ h ih =>
    have he : (logW L T σ ψ x).im ≤ (logW L T σ ψ u).im := by
      rcases ih with rfl|hi
      · exact le_rfl
      · exact hi.le
    right
    rw [h.2,s.logW_step ψ h.1,add_im,period]
    simp
    linarith only [he,Real.pi_pos]

theorem logW_injective (p : Sewing L ψ D) :
    InjOn (logW L T σ ψ) (region L (Maps.X L T σ)) := by
  intro x hx y hy he
  rcases s.W_ordered p hx hy (congrArg exp he) with q|q
  · exact (s.logW_chain ψ q).resolve_right (by rw [he]; exact lt_irrefl _)
  · exact ((s.logW_chain ψ q).resolve_right (by rw [he]; exact lt_irrefl _)).symm

theorem abel_injective (p : Sewing L ψ D) :
    InjOn (abelValue L T σ ψ) (region L (Maps.X L T σ)) := by
  intro x hx y hy he
  apply s.logW_injective p hx hy
  exact sub_left_inj.mp ((div_left_inj' period_ne).mp he)

theorem abel_step (ψ : ℂ → ℂ) (hx : x ∈ Maps.X L T σ '' disk) :
    abelValue L T σ ψ (exp (L*x)) = abelValue L T σ ψ x + 1 := by
  rw [abelValue,abelValue,s.logW_step ψ hx,add_sub_right_comm,add_div,div_self period_ne]

theorem abel_deriv (p : Sewing L ψ D) (hx : x ∈ region L (Maps.X L T σ)) :
    HasDerivAt (abelValue L T σ ψ) (deriv (logW L T σ ψ) x / period) x :=
  ((s.logW_regular p hx).1.hasDerivAt.sub_const _).div_const _

theorem abel_regular (p : Sewing L ψ D) (hx : x ∈ region L (Maps.X L T σ)) :
    AnalyticAt ℂ (abelValue L T σ ψ) x ∧ deriv (abelValue L T σ ψ) x ≠ 0 := by
  refine ⟨?_,(s.abel_deriv p hx).deriv.trans_ne
    (div_ne_zero (s.logW_regular p hx).2 period_ne)⟩
  rw [Complex.analyticAt_iff_eventually_differentiableAt]
  filter_upwards [s.open_region.eventually_mem hx] with y hy
  exact (s.abel_deriv p hy).differentiableAt

theorem abel_reflect (p : Sewing L ψ D) (hx : x ∈ region L (Maps.X L T σ)) :
    abelValue L T σ ψ (conj x) = conj (abelValue L T σ ψ x) := by
  have h₁ : (1:ℂ) ∈ region L (Maps.X L T σ) :=
    Or.inr ⟨0,Metric.mem_ball_self zero_lt_one,s.Y_zero⟩
  have he := s.logW_reflect p h₁
  rw [map_one] at he
  have hh : conj period = -period := by simp [period,map_ofNat]
  rw [abelValue,abelValue,s.logW_reflect p hx,map_div₀,map_sub,hh,
    show conj (logW L T σ ψ 1) = -logW L T σ ψ 1 by rw [← neg_eq_iff_eq_neg]; exact he.symm]
  ring

theorem abel_real (p : Sewing L ψ D) (ht : (t:ℂ) ∈ region L (Maps.X L T σ)) :
    abelValue L T σ ψ t = ((alpha L T σ ψ t - 1 : ℝ) : ℂ) := by
  have h₀ : ((0:ℝ):ℂ) ∈ region L (Maps.X L T σ) := s.segment _ (left_mem_Icc.mpr zero_le_one)
  have h₁ : ((1:ℝ):ℂ) ∈ region L (Maps.X L T σ) := s.segment _ (right_mem_Icc.mpr zero_le_one)
  have he (r : ℝ) (hr : (r:ℂ) ∈ region L (Maps.X L T σ)) :
      ((alpha L T σ ψ r:ℝ):ℂ) * period = logW L T σ ψ r - logW L T σ ψ 0 := by
    have ha := re_add_im (logW L T σ ψ r)
    have hb := re_add_im (logW L T σ ψ 0)
    rw [s.logW_real p hr,ofReal_zero,zero_add] at ha
    have h₀' := s.logW_real p h₀
    rw [ofReal_zero] at h₀'
    rw [h₀',ofReal_zero,zero_add] at hb
    rw [alpha,ofReal_div,ofReal_sub,ofReal_mul,ofReal_ofNat,period,← mul_assoc,
      div_mul_cancel₀ _ (mul_ne_zero two_ne_zero (ofReal_ne_zero.mpr Real.pi_ne_zero)),
      sub_mul,ha,hb]
  have h := he 1 h₁
  rw [s.alpha_one,ofReal_one,one_mul] at h
  rw [abelValue,div_eq_iff period_ne,ofReal_sub,ofReal_one,sub_mul,one_mul,he t ht]
  linear_combination h

theorem abel_real_deriv (p : Sewing L ψ D) (ht : (t:ℂ) ∈ region L (Maps.X L T σ)) :
    deriv (abelValue L T σ ψ) t = Complex.ofReal (deriv (alpha L T σ ψ) t) := by
  rw [(s.abel_deriv p ht).deriv,s.alpha_speed p ht,mul_div_cancel_left₀ _ period_ne]

/-- Integer translates of the image of the physical union cover the
whole complex plane. The representative comes with the bound of
OrbitCover before the integer shift. -/
theorem abel_translates (p : Sewing L ψ D) (hd : Drift L ψ D) (y : ℂ) :
    ∃ x ∈ region L (Maps.X L T σ), ∃ n : ℤ, y = abelValue L T σ ψ x + n := by
  obtain ⟨_,_,h⟩ := s.global_bound p hd
  obtain ⟨V,w,hv,hw,he,_⟩ := h _ (exp_ne_zero (y*period + logW L T σ ψ 1))
  have hm : V w ∈ region L (Maps.X L T σ) := by
    rcases hv with rfl|rfl
    · exact Or.inl (mem_image_of_mem _ hw)
    · exact Or.inr (mem_image_of_mem _ hw)
  obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp (show exp (y*period + logW L T σ ψ 1) =
    exp (logW L T σ ψ (V w)) from he.symm)
  change y*period + logW L T σ ψ 1 = logW L T σ ψ (V w) + n*period at hn
  refine ⟨V w,hm,n,?_⟩
  rw [abelValue,← sub_eq_iff_eq_add,eq_div_iff period_ne]
  linear_combination hn

end Shape
end TetrationEnergy.Single.Orbit
