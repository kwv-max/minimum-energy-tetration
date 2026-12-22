import TetrationEnergy.Single.RealFixed.Uniform.Scale

/-! Bounds for the absolute moments of the source, including small multipliers. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


variable {L K s : ℝ} (p : Param L)

theorem Param.source_abs (i : ℕ) :
    |source p.t i| = (weight p.t i * mass p.t i) * (exp p.t)^2 / p.t := by
  have he : exp (-p.t) * (exp p.t)^2 = exp p.t := by
    rw [exp_neg,sq,← mul_assoc,inv_mul_cancel₀ (exp_pos _).ne',one_mul]
  rw [source,abs_div,abs_mul,abs_of_pos (p.weight_pos i),abs_of_pos p.pos,mass,mass,
    neg_neg,abs_mul,abs_of_pos (exp_pos _),abs_div,abs_pow,abs_neg,abs_of_pos p.pos,
    abs_of_pos (by positivity : (0:ℝ) < i.factorial)]
  rw [mul_assoc (weight _ _),mul_right_comm (exp (-p.t)),he]

theorem Param.budget_formula :
    budget p.t =
      (p.t^3+3*p.t^2+p.t+slope p.t*(p.t^4+6*p.t^3+7*p.t^2+p.t)) * (exp p.t)^2 / p.t := by
  have h := (((moment3 p.t).add ((moment4 p.t).mul_left (slope p.t))).mul_right
    ((exp p.t)^2)).div_const p.t
  exact (source_budget p.t).hasSum.unique (h.congr_fun fun i => by
    rw [p.source_abs,weight]; ring)

theorem Param.budget_bounded (ht : 1 ≤ K*p.t) : budget p.t ≤ 180*K^2 := by
  obtain ⟨hK,h1,hi,-⟩ := p.inv_scale ht
  have ht0 := p.pos
  have hs : slope p.t ≤ K := (div_le_div_of_nonneg_right
    (sub_le_self (1:ℝ) ht0.le) ht0.le).trans hi
  have hm (n : ℕ) : p.t^n ≤ 1 := pow_le_one₀ ht0.le p.small
  have h3 : p.t^3+3*p.t^2+p.t ≤ 5 := by linarith only [hm 3,hm 2,p.small]
  have h4 : p.t^4+6*p.t^3+7*p.t^2+p.t ≤ 15 := by linarith only [hm 4,hm 3,hm 2,p.small]
  have h0 := p.slope_nn
  rw [p.budget_formula,div_eq_mul_one_div]
  calc
    _ ≤ (5+K*15)*3^2*K := by gcongr; exact p.small_exp
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_left h1 hK.le]

theorem Param.expo_formula (he : p.F s = s) (hs : 0 ≤ s) :
    expoBudget p.t s = (1+(1-p.t)*s)*s*(exp p.t)^2/p.t := by
  have h := ((weighted_eval p.t p.t s).mul_right ((exp p.t)^2)).div_const p.t
  have ht := p.pos
  rw [show exp (p.t*(s-1)) = s from he,
    show slope p.t * (p.t*s) = (1-p.t)*s by unfold slope; field_simp] at h
  exact (expoBudget_sum _ hs).unique (h.congr_fun fun i => by rw [p.source_abs]; ring)

theorem Param.expo_bounded (ht : 1 ≤ s*p.t) (he : p.F s = s) :
    expoBudget p.t s ≤ 18*s^3 := by
  obtain ⟨hs,h1,hi,-⟩ := p.inv_scale ht
  have ht0 := p.pos
  have ha : 1 + (1-p.t)*s ≤ 2*s := by
    nlinarith only [h1,mul_pos p.pos hs]
  rw [p.expo_formula he hs.le,div_eq_mul_one_div]
  calc
    _ ≤ 2*s*s*3^2*s := by gcongr; exact p.small_exp
    _ = _ := by ring

end TetrationEnergy.Single.RealFixed
