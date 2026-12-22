import TetrationEnergy.Single.RealFixed.Cauchy
import TetrationEnergy.Single.Rate.Near.Family

/-! Uniform bounds for arbitrary fixed derivative order, including the weak-derivative remainder. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Set Filter Topology Rate
variable {L M R x : ℝ} (b : Param L) {n : ℕ} {d : Data n} {g : ℝ → ℝ}

theorem Param.polynomial_le (j : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^j ≤ scaleTop b.t n := by
  have ht := tendsto_pow_const_mul_const_pow_of_lt_one j
    (by positivity : 0 ≤ 1/exp b.t) ((div_lt_one (exp_pos _)).mpr b.p_gt)
  have ha := ((tendsto_add_atTop_iff_nat 1).mpr ht).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [ha] with n hn
  simp only [Nat.cast_add_one,one_div,inv_pow,← div_eq_mul_inv] at hn
  exact ((div_lt_one (pow_pos (exp_pos _) _)).mp hn).le.trans
    (le_mul_of_one_le_left (by positivity) (b.weight_one _))

theorem Param.jet_bound (hR : 0 ≤ R) (j : ℕ) :
    ∀ᶠ n in atTop, ∀ d : Data n, Cap L R d → ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j d.raw.value (Icc 0 1) x -
        iteratedDerivWithin j b.speed (Icc 0 1) x| ≤
          (R * budget b.t + jetCost L b.t R j) / (n+1) := by
  filter_upwards [b.polynomial_le j,eventually_ge_atTop j] with n hn hj d hd x hx
  have h : ((n+1).descFactorial (j+1):ℝ) ≤ ((n:ℝ)+1) * scaleTop b.t n := by
    have he : ((n+1).descFactorial (j+1):ℝ) ≤ (((n+1:ℕ):ℝ))^(j+1) := by
      exact_mod_cast Nat.descFactorial_le_pow (n+1) (j+1)
    rw [Nat.cast_add_one,pow_succ'] at he
    exact he.trans (mul_le_mul_of_nonneg_left hn (by positivity))
  have hv := (jet_remainder_le d hx hj).trans
    (mul_le_mul h (tail_le_density hd.1) (norm_nonneg _) (by have := b.top_pos n; positivity))
  rw [mul_assoc] at hv
  rw [add_div]
  exact (abs_sub_le _ (iteratedDeriv j d.left x) _).trans
    (add_le_add (hv.trans (b.cap_top hR hd)) (b.left_jet hR hd j hx))

theorem Param.speed_rate (hM : 0 ≤ M) {v : ℕ → ℝ → ℝ}
    (hv : ∀ n, WithinFactor L M n (v n)) (j : ℕ) :
    UniformRate 1 (fun n => iteratedDerivWithin j (v n) (Icc 0 1))
      (iteratedDerivWithin j b.speed (Icc 0 1)) (Icc 0 1) := by
  let C := √M * budget b.t + jetCost L b.t (√M) j
  refine ⟨|C|+1,by positivity,?_⟩
  filter_upwards [b.jet_bound (sqrt_nonneg M) j] with n hn x hx
  have ht : Trial L (n+1) (v n) := (trial_iff b.Lpos (Nat.succ_pos n)).mpr (hv n).1
  obtain ⟨d,hd,he⟩ := trial_pack b.Lpos hM ht (hv n).2
  have he' : EqOn (v n) d.raw.value (Icc 0 1) := fun y hy =>
    (he hy).trans (raw_value d hy).symm
  rw [iteratedDerivWithin_congr he' hx,decay,Real.rpow_neg (by positivity),
    Real.rpow_one,← div_eq_mul_inv]
  exact (hn d hd x hx).trans (div_le_div_of_nonneg_right
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))

variable {F v : ℕ → ℝ → ℝ}

/-- Any smooth extensions of the interval representatives may be used. -/
theorem Param.extension_rate (hM : 0 ≤ M) (hf : ∀ n, WithinFactor L M n (F n))
    (hc : ∀ n : ℕ, ContDiff ℝ n (v n))
    (he : ∀ n, EqOn (F n) (v n) (Icc 0 1)) :
    AllRates 1 v b.speed (Icc 0 1) := by
  have hr (j : ℕ) : ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, ContDiffAt ℝ j (v n) x :=
    (eventually_ge_atTop j).mono fun n hn _ _ => (hc n).contDiffAt.of_le (by exact_mod_cast hn)
  have hp := b.speed_analytic
  intro j
  refine ⟨zero_lt_one,hp,hr j,fun i _ => ?_⟩
  have hd := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ) < 1)
  apply (b.speed_rate hM hf i).congr
    (fun _ hx => iteratedDerivWithin_eq_iteratedDeriv hd (hp _ hx).contDiffAt hx)
  filter_upwards [hr i] with n hn x hx
  exact (iteratedDerivWithin_congr (he n) hx).trans
    (iteratedDerivWithin_eq_iteratedDeriv hd (hn x hx) hx)

end TetrationEnergy.Single.RealFixed
