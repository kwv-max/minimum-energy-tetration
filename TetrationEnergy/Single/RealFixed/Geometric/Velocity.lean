import TetrationEnergy.Single.RealFixed.Geometric.Compare
import TetrationEnergy.Single.RealFixed.Jets

/-! From a geometric coefficient envelope to arbitrary fixed derivatives of the speed. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Set Filter Topology Rate
variable {L R s x r D : ℝ} (b : Param L) {n : ℕ} {d : Data n} {z : ℂ}

theorem Param.A_scaled (hD : 0 ≤ D)
    (hc : ∀ j : ℕ, |coord b.t d j - b.lim j| ≤ ((j:ℝ)+2)^2 * D)
    (hz : ‖z‖ / exp b.t ≤ r) (hr : r < 1) :
    ‖d.A z - b.holo z‖ ≤ total r * D := by
  have h₀ := (by positivity : 0 ≤ ‖z‖ / exp b.t).trans hz
  have h := (b.A_sum d z).sub (b.holo_sum ((div_le_one (exp_pos _)).mp (hz.trans hr.le)))
  rw [sub_sub_sub_cancel_right] at h
  refine h.norm_le_of_bounded ((geom_sum (by rwa [abs_of_nonneg h₀] : |r| < 1)).mul_right _)
    fun j => ?_
  rw [← sub_mul,← Complex.ofReal_sub,Param.a,← sub_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_div,abs_of_pos (b.weight_pos _),norm_pow,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  refine (mul_le_mul ((div_le_self (abs_nonneg _) (b.weight_one _)).trans
    (hc j)) (pow_le_pow_left₀ (by positivity) hz _) (by positivity)
      (by positivity)).trans_eq ?_
  unfold geom
  ring

def factorJet (t : ℝ) (j : ℕ) :=
  (j.factorial:ℝ) * total (fraction t) / width t ^ j

theorem Param.left_scaled (hD : 0 ≤ D)
    (hc : ∀ j : ℕ, |coord b.t d j - b.lim j| ≤ ((j:ℝ)+2)^2 * D)
    (j : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j d.left x - iteratedDerivWithin j b.speed (Icc 0 1) x| ≤
      factorJet b.t j * D := by
  have ha : DifferentiableOn ℂ d.A b.disk := by unfold Data.A; fun_prop
  have hb : Metric.closedBall (x:ℂ) (width b.t) ⊆ b.disk :=
    fun _ hz => (div_lt_one (exp_pos _)).mp ((b.tube hx hz).trans_lt b.fraction_lt)
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j b.width_pos
    ((ha.sub b.diff).diffContOnCl_ball hb)
    (fun z hz => b.A_scaled hD hc (b.tube hx (Metric.sphere_subset_closedBall hz)) b.fraction_lt)
  change ‖iteratedDeriv j (fun z => d.A z - b.holo z) (x:ℂ)‖ ≤ _ at he
  rw [iteratedDeriv_fun_sub (by unfold Data.A; fun_prop)
    (b.analytic _ (b.disk_unit hx)).contDiffAt] at he
  have hleft : iteratedDeriv j d.left x = (iteratedDeriv j d.A x).re := by
    rw [← iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc zero_lt_one)
      (by unfold Data.left; fun_prop) hx]
    exact real_interval_jet b.disk_open b.disk_unit ha (g:=d.left)
      (fun t _ => by simp [real_A]) j hx
  have hs := real_interval_jet b.disk_open b.disk_unit b.diff (g:=b.speed)
    (fun t _ => by simp [b.holo_real]) j hx
  rw [hleft,hs,← Complex.sub_re]
  refine (Complex.abs_re_le_norm _).trans (he.trans_eq ?_)
  unfold factorJet
  ring

theorem Param.jet_exp (ht : b.t < 1) (hs : 1 < s) (he : b.F s = s)
    (hR : 0 ≤ R) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ d : Data n, Cap L R d → ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j d.raw.value (Icc 0 1) x -
        iteratedDerivWithin j b.speed (Icc 0 1) x| ≤
          (R * expCost b.t s + factorJet b.t j * expError L b.t s R) * profile s n := by
  filter_upwards [b.polynomial_le j,eventually_ge_atTop j,eventually_ge_atTop 1,
    b.approx_exp ht hs he hR] with n hn hj h1 ha d hd x hx
  have h : ((n+1).descFactorial (j+1):ℝ) ≤ ((n:ℝ)+1) * scaleTop b.t n := by
    have he : ((n+1).descFactorial (j+1):ℝ) ≤ (((n+1:ℕ):ℝ))^(j+1) := by
      exact_mod_cast Nat.descFactorial_le_pow (n+1) (j+1)
    rw [Nat.cast_add_one,pow_succ'] at he
    exact he.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hv := (jet_remainder_le d hx hj).trans
    (mul_le_mul h (tail_le_density hd.1) (norm_nonneg _) (by have := b.top_pos n; positivity))
  rw [mul_assoc] at hv
  have h0 := mul_nonneg (b.expError_nn hs hR)
    (profile_pos (zero_lt_one.trans hs) n).le
  rw [add_mul,mul_assoc (factorJet b.t j)]
  exact (abs_sub_le _ (iteratedDeriv j d.left x) _).trans
    (add_le_add (hv.trans (b.density_exp ht hs he hR hd h1)) (b.left_scaled h0 (ha d hd) j hx))

end TetrationEnergy.Single.RealFixed
