import TetrationEnergy.Single.RealFixed.Interpolation.Caps
import TetrationEnergy.Single.RealFixed.Interpolation.Error

/-! Certified inverse interpolation from a finite list of integer towers, uniform up to the critical base. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x : ℝ} (p : Param L)

theorem Param.cubic_error (hx : x ∈ Icc (0:ℝ) 1) (n : ℕ) :
    |p.tower x - corrected L p.t n x| ≤
      (exp L-1)*p.t/(24*((n:ℝ)+2)^3) := by
  have hd := sub_pos.mpr (Real.one_lt_exp_iff.mpr p.Lpos)
  have hp := p.pos
  refine (p.corrected_error hx n).trans ?_
  have h := mul_le_mul (mul_le_mul_of_nonneg_left (p.span_cap n) hd.le)
    (p.remaining_cap_simple n) (p.rem_pos n).le (by positivity)
  exact (div_le_div_of_nonneg_right h (by norm_num : (0:ℝ) ≤ 96)).trans_eq (by
    field_simp
    ring)

/-- The algorithm does not evaluate the unknown function or minimize any energy. -/
theorem real_interpolation {a : ℝ} (ha : a ∈ Ioc (1:ℝ) (exp (1 / exp 1))) :
    let p := byBase a ha
    HeightSolution (log a) p.tower ∧
    TendstoUniformlyOn (fun k => recoveredTower (log a) (minimumAt (log a) k))
      p.tower atTop (Ioi (-2)) ∧
    ∀ n : ℕ, ∀ x ∈ Icc (0:ℝ) 1,
      let e := |p.tower x - corrected (log a) p.t n x|
      e ≤ (a-1)*spanAt (log a) n*remaining (log a) p.t n/96 ∧
      e ≤ (a-1)*p.t/(24*((n:ℝ)+2)^3) ∧
      e ≤ (a-1)*(p.t^(n+1) * (1-1/exp p.t))^2/96 := by
  let p := byBase a ha
  refine ⟨p.real_tower.1,p.tower_uniform,fun n x hx => ?_⟩
  have hp := Real.exp_log (lt_trans zero_lt_one ha.1)
  exact ⟨by simpa only [hp] using p.corrected_error hx n,
    by simpa only [hp] using p.cubic_error hx n,
    by simpa only [hp] using p.geometric_interpolation hx n⟩

/-- A normalized error independent of both the base and the fractional height. -/
theorem interpolation_uniform (n : ℕ) (a : ℝ)
    (ha : a ∈ Ioc (1:ℝ) (exp (1 / exp 1))) (hx : x ∈ Icc (0:ℝ) 1) :
    let p := byBase a ha
    |p.tower x - corrected (log a) p.t n x| / (a-1) ≤ 1/(24*((n:ℝ)+2)^3) := by
  let p := byBase a ha
  dsimp only
  rw [div_le_iff₀ (sub_pos.mpr ha.1),div_mul_eq_mul_div,one_mul]
  exact ((real_interpolation ha).2.2 n x hx).2.1.trans (div_le_div_of_nonneg_right
    (mul_le_of_le_one_right (sub_pos.mpr ha.1).le p.small) (by positivity))

end TetrationEnergy.Single.RealFixed
