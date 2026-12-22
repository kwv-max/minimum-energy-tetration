import TetrationEnergy.Single.RealFixed.Interpolation.GeometricSum
import TetrationEnergy.Single.RealFixed.Interpolation.Span

/-! Uniform bounds for the distance to the fixed point and the length of the last step. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L μ v : ℝ} (p : Param L)

theorem Param.remaining_next (n : ℕ) :
    remaining L p.t (n+1) = p.t * (1-exp (-(remaining L p.t n))) := by
  rw [p.gap_scale,p.gap_scale,p.gap_step]

theorem Param.remaining_cap (n : ℕ) :
    remaining L p.t n * runSum p.t (n+2) ≤ 2*p.t^(n+2) := by
  induction n with
  | zero =>
    have he : remaining L p.t 0 = p.t * (1-exp (-p.t)) := by
      rw [p.gap_scale,tipGap,Nat.cast_zero,show p.tower 0 = 1 from p.real_tower.1.zero,
        sub_div,div_self (exp_pos _).ne',exp_neg,one_div]
    have hd : 1-exp (-p.t) ≤ p.t := by linarith only [add_one_le_exp (-p.t)]
    have hu := mul_le_mul_of_nonneg_left hd p.pos.le
    rw [he,show runSum p.t (0+2) = 1+p.t by simp [runSum,Finset.sum_range_succ]]
    have h := mul_le_mul hu (show 1+p.t ≤ 2 by linarith [p.small])
      (by linarith [p.pos]) (mul_nonneg p.pos.le p.pos.le)
    rw [Nat.zero_add]
    linarith only [h]
  | succ n ih =>
    have hp := p.rem_pos n
    have hμ := p.pos
    have hr := p.remaining_next n
    have hs := mul_le_mul_of_nonneg_left (rational_upper hp.le) hμ.le
    rw [← hr] at hs
    have hc := runSum_pos hμ (n+2)
    rw [show n.succ+2=n+2+1 by omega,pow_succ]
    refine (mul_le_mul_of_nonneg_right hs hc.le).trans ?_
    rw [runSum_succ p.t (n+2),← mul_div_assoc,div_mul_eq_mul_div,
      div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left ih hμ.le]

theorem quadratic_step_cap (hμ : 0 < μ) (hl : μ ≤ 1) (hv : 0 < v)
    {m : ℕ} (hh : v * runSum μ (m+1) ≤ 2*μ^(m+1)) :
    (v-μ*(1-exp (-v))) * runSum μ (m+1)^2 ≤ 2*μ^(m+1) := by
  let s := runSum μ (m+1)
  have hs : 0 < s := runSum_pos hμ m
  have hn : (1-μ)*s = 1-μ^(m+1) := by
    unfold s runSum
    linarith only [mul_geom_sum μ (m+1)]
  have h₁ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (quadratic_drop hv.le) hμ.le) (sq_nonneg s)
  have h₂ := mul_le_mul_of_nonneg_right hh (mul_nonneg (sub_nonneg.mpr hl) hs.le)
  have h₃ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (mul_pos hv hs).le hh 2) hμ.le
  have h₄ := mul_le_mul_of_nonneg_right hl (sq_nonneg (μ^(m+1)))
  have h₅ := congrArg (fun v => μ^(m+1)*v) hn
  change (v-μ*(1-exp (-v))) * s^2 ≤ _
  change μ^(m+1)*((1-μ)*s) = μ^(m+1)*(1-μ^(m+1)) at h₅
  change v*s*((1-μ)*s) ≤ 2*μ^(m+1)*((1-μ)*s) at h₂
  linarith only [h₁,h₂,h₃,h₄,h₅]

include p in
theorem Param.span_cap (n : ℕ) : spanAt L n ≤ 2*p.t/((n:ℝ)+2)^2 := by
  have ha := quadratic_step_cap p.pos p.small (p.rem_pos n) (p.remaining_cap n)
  rw [← p.remaining_next,show remaining L p.t n - remaining L p.t (n+1) = spanAt L n
      by rw [remaining_step]; ring] at ha
  have hu := (mul_le_mul_of_nonneg_left (runSum_reflect p.pos (n+1))
    (p.span_pos n).le).trans ha
  rw [Nat.cast_add_one,show (n:ℝ)+1+1=n+2 by ring,pow_succ p.t (n+1)] at hu
  rw [le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_right _ (pow_pos p.pos (n+1))
  linarith only [hu]

theorem Param.remaining_cap_simple (n : ℕ) :
    remaining L p.t n ≤ 2 / ((n:ℝ)+2) := by
  rw [p.gap_scale]
  exact (mul_le_of_le_one_left (p.gap_pos n).le p.small).trans (p.gap_order n)

end TetrationEnergy.Single.RealFixed
