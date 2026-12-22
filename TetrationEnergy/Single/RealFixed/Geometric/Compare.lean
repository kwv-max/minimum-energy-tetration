import TetrationEnergy.Single.RealFixed.Geometric.Terminal
import TetrationEnergy.Single.RealFixed.Geometric.Tail

/-! A single exponential estimate for the original energy data and their coefficient errors. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Filter Topology
variable {L R s : ℝ} (p : Param L) {n m : ℕ} {d : Data n}

def expError (L t s R : ℝ) := (R/L+R) * expCost t s + expoBudget t s/(s-1)

theorem Param.expError_nn (hs : 1 < s) (hR : 0 ≤ R) : 0 ≤ expError L p.t s R := by
  have := p.Lpos
  have h := p.expCost_nn hs
  have h' := expoBudget_nn p.t (zero_le_one.trans hs.le)
  have hj := sub_pos.mpr hs
  unfold expError
  positivity

theorem Param.density_exp (ht : p.t < 1) (hs : 1 < s) (he : p.F s = s)
    (hR : 0 ≤ R) (hd : Cap L R d) (hn : 1 ≤ n) :
    ((n:ℝ)+1) * (scaleTop p.t n * ‖d.density‖) ≤ R * expCost p.t s * profile s n := by
  have h0 := zero_lt_one.trans hs
  have hp := p.top_pos n
  rw [profile,← mul_div_assoc,le_div_iff₀ (by positivity)]
  calc
    _ ≤ ((n:ℝ)+1) * (scaleTop p.t n * (R * |lead n L|)) * s^n := by
      gcongr
      exact hd.2
    _ = R * (s^n * (scaleTop p.t n * |lead n L|)) * (n+1:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (p.terminal_bound ht hs he hn) hR) (by positivity)

theorem Param.compare_exp_at (ht : p.t < 1) (hs : 1 < s) (he : p.F s = s)
    (hR : 0 ≤ R) (hn : 1 ≤ n) (hp : ∀ j ≥ n, profile s j ≤ profile s n)
    (hd : Cap L R d) (hm : n ≤ m) :
    distSum (coord p.t d - coeffs L p.t m) m ≤ expError L p.t s R * profile s n := by
  have hf := p.geometric_tail_at hs he hp
  have h0 := p.top_pos n
  have hb := p.density_exp ht hs he hR hd hn
  have h₁ := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_le_density hd.1) h0.le)
      (by positivity : 0 ≤ (n:ℝ)+1)).trans hb
  have h₂ := ((mul_le_mul_of_nonneg_left hd.lower h0.le).trans
    (le_mul_of_one_le_left (by positivity) (by simp : 1 ≤ (n:ℝ)+1))).trans hb
  refine (p.compare_dist hd.1 hm).trans ?_
  rw [div_mul_eq_mul_div]
  refine (add_le_add (div_le_div_of_nonneg_right h₁ p.Lpos.le)
    (add_le_add h₂ (hf m))).trans_eq ?_
  unfold expError
  ring

theorem Param.compare_exp (ht : p.t < 1) (hs : 1 < s) (he : p.F s = s)
    (hR : 0 ≤ R) :
    ∀ᶠ n in atTop, ∀ d : Data n, Cap L R d → ∀ m ≥ n,
    distSum (coord p.t d - coeffs L p.t m) m ≤ expError L p.t s R * profile s n := by
  filter_upwards [profile_tail hs,eventually_ge_atTop 1] with n hp hn d hd m hm
  exact p.compare_exp_at ht hs he hR hn hp hd hm

theorem Param.approx_exp_at (ht : p.t < 1) (hs : 1 < s) (he : p.F s = s) (hR : 0 ≤ R)
    (hn : 1 ≤ n) (hp : ∀ j ≥ n, profile s j ≤ profile s n) (hd : Cap L R d) (j : ℕ) :
    |coord p.t d j - p.lim j| ≤ ((j:ℝ)+2)^2 * (expError L p.t s R * profile s n) := by
  apply le_of_tendsto ((tendsto_const_nhds.sub (p.coeff_tendsto j)).abs)
  filter_upwards [eventually_ge_atTop n,eventually_ge_atTop j] with m hm hj
  have hv : toll j * |coord p.t d j - coeffs L p.t m j| ≤ expError L p.t s R * profile s n :=
    (single_le_sum (f:=fun i => toll i * |(coord p.t d - coeffs L p.t m) i|)
      (fun i _ => mul_nonneg (toll_pos i).le (abs_nonneg _))
      (mem_range.mpr (Nat.lt_succ_of_le hj))).trans (p.compare_exp_at ht hs he hR hn hp hd hm)
  rw [toll,one_div,inv_mul_le_iff₀ (by positivity)] at hv
  exact hv

theorem Param.approx_exp (ht : p.t < 1) (hs : 1 < s) (he : p.F s = s) (hR : 0 ≤ R) :
    ∀ᶠ n in atTop, ∀ d : Data n, Cap L R d → ∀ j : ℕ,
    |coord p.t d j - p.lim j| ≤ ((j:ℝ)+2)^2 * (expError L p.t s R * profile s n) := by
  filter_upwards [profile_tail hs,eventually_ge_atTop 1] with n hp hn d hd
  exact p.approx_exp_at ht hs he hR hn hp hd

end TetrationEnergy.Single.RealFixed
