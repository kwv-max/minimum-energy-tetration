import TetrationEnergy.Single.RealFixed.Uniform.Budget

/-! Constants uniform up to the double real fixed point, away from multiplier zero. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Filter Set Topology
variable {L R x : ℝ} (p : Param L) {n : ℕ} {d : Data n}

theorem jetScale_pos (j : ℕ) : 0 < jetScale j := by unfold jetScale; positivity

def coreCost (R : ℝ) (j : ℕ) :=
  R*(180*4^2) + jetScale j * 4^(j+3) * ((12*R+R+1)*(180*4^2))

theorem Param.core_bound (ht : 1/4 ≤ p.t) (hR : 0 ≤ R) (j : ℕ) :
    R * budget p.t + jetCost L p.t R j ≤ coreCost R j := by
  have hk : 1 ≤ 4*p.t := by linarith only [ht]
  have hb := p.budget_bounded hk
  have hi := (p.inv_scale hk).2.2.2
  have hc : cost L p.t R ≤ (12*R+R+1)*(180*4^2) := by
    have ht' := budget_nn p.t
    have h₀ := p.Lpos
    have h : R/L ≤ 12*R := by
      rw [div_eq_mul_one_div,mul_comm 12]
      exact mul_le_mul_of_nonneg_left (by linarith only [hi]) hR
    unfold cost
    gcongr
  rw [coreCost, show jetCost L p.t R j = factorJet p.t j * cost L p.t R by
    unfold jetCost factorJet; ring]
  exact add_le_add (mul_le_mul_of_nonneg_left hb hR) (mul_le_mul (p.factor_control hk j)
    hc (p.cost_nn hR) (by have := jetScale_pos j; positivity))

theorem core_polynomial (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^j ≤ exp (1/4)^(n+1) := by
  have hp := one_lt_exp_iff.mpr (show (0:ℝ)<1/4 by norm_num)
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one j
    (by positivity : 0 ≤ 1/exp (1/4)) ((div_lt_one (exp_pos _)).mpr hp)
  have ha := ((tendsto_add_atTop_iff_nat 1).mpr ht).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [ha] with n hn
  simp only [Nat.cast_add_one,one_div,inv_pow,← div_eq_mul_inv] at hn
  simpa only [one_div] using ((div_lt_one (pow_pos (exp_pos _) _)).mp hn).le

theorem Param.core_estimate (ht : 1/4 ≤ p.t) (hR : 0 ≤ R) (j : ℕ)
    (hn : ((n:ℝ)+1)^j ≤ exp (1/4)^(n+1)) (hj : j ≤ n)
    (hd : Cap L R d) (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDerivWithin j d.raw.value (Icc 0 1) x -
        iteratedDerivWithin j p.speed (Icc 0 1) x| ≤ coreCost R j / (n+1) := by
  have hn' : ((n:ℝ)+1)^j ≤ scaleTop p.t n :=
    (hn.trans (pow_le_pow_left₀ (exp_pos _).le (exp_le_exp.mpr ht) _)).trans
      (le_mul_of_one_le_left (by positivity) (p.weight_one _))
  have h : ((n+1).descFactorial (j+1):ℝ) ≤ ((n:ℝ)+1) * scaleTop p.t n := by
    have he : ((n+1).descFactorial (j+1):ℝ) ≤ (((n+1:ℕ):ℝ))^(j+1) := by
      exact_mod_cast Nat.descFactorial_le_pow (n+1) (j+1)
    rw [Nat.cast_add_one,pow_succ'] at he
    exact he.trans (mul_le_mul_of_nonneg_left hn' (by positivity))
  have hv := (jet_remainder_le d hx hj).trans
    (mul_le_mul h (tail_le_density hd.1) (norm_nonneg _) (by have := p.top_pos n; positivity))
  rw [mul_assoc] at hv
  refine le_trans ?_ (div_le_div_of_nonneg_right (p.core_bound ht hR j)
    (by positivity : (0:ℝ) ≤ (n:ℝ)+1))
  rw [add_div]
  exact (abs_sub_le _ (iteratedDeriv j d.left x) _).trans
    (add_le_add (hv.trans (p.cap_top hR hd)) (p.left_jet hR hd j hx))

end TetrationEnergy.Single.RealFixed
