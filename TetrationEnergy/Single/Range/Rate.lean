import TetrationEnergy.Single.Range.Conclusion

/-! # One conservative power valid throughout [2,e]

The exponent in the original upper bound is strictly decreasing with
the base. This does not claim the power is sharp, or that the implied
constant is independent of the base.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Real Set Filter Fixed Topology

theorem Rate.exponent_strictAnti :
    StrictAntiOn (fun a : ℝ => Rate.exponent (log a)) (Ioi (exp (1/exp 1))) := by
  intro a ha b hb hab
  have h := nu_strictAntiOn (root_log_supercritical ha).supercritical
    (root_log_supercritical hb).supercritical (log_lt_log ((exp_pos _).trans ha) hab)
  simp only [Rate.exponent]
  linarith only [h]

theorem Rate.exponent_interval {a : ℝ} (hl : 2 ≤ a) (hu : a ≤ exp 1) :
    Rate.exponent (log a) ∈ Ioo 6.8939014395 9.1682848728 := by
  have h := certificate_log_interval hl hu
  have ha := nu_strictAntiOn.antitoneOn Fixed.two.root.supercritical h.root.supercritical
    (log_le_log (by norm_num) hl)
  have hb := nu_strictAntiOn.antitoneOn h.root.supercritical Fixed.e.root.supercritical
    ((log_le_iff_le_exp (lt_of_lt_of_le (by norm_num) hl)).mpr hu)
  have hlo := Rate.exponent_e.1
  have hhi := Rate.exponent_two.2
  simp only [mem_Ioo,Rate.exponent] at hlo hhi ⊢
  constructor <;> linarith only [hlo,hhi,ha,hb]

theorem AtRate.weaken {s t : ℝ} {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {K : Set ℝ}
    (h : AtRate t F g K) (hs : s ≤ t) : AtRate s F g K := by
  obtain ⟨C,hC,hf⟩ := h
  refine ⟨C,hC,?_⟩
  filter_upwards [hf,eventually_ge_atTop 1] with k hk h1 x hx
  have hk' : 1 ≤ (k:ℝ) := by exact_mod_cast h1
  exact (hk x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le hk' (neg_le_neg hs)) hC.le)

variable {a : ℝ} (hl : 2 ≤ a) (hu : a ≤ exp 1)
include hl hu

theorem minimumAt_rate_interval (j : ℕ) :
    AtRate 6.8939014395
      (fun k => iteratedDerivWithin j (minimumAt (log a) k) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed (log a)) (Icc 0 1)) (Icc 0 1) := by
  have r := single_order_interval hl hu
  exact (r.jets _ ((eventually_gt_atTop 0).mono r.minimum) j).weaken
    (Rate.exponent_interval hl hu).1.le

theorem speed_error_interval :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |minimumAt (log a) k x - kneserSpeed (log a) x| ≤ C * (k:ℝ)^(-(6.8939014395:ℝ)) := by
  simpa only [iteratedDerivWithin_zero,AtRate] using minimumAt_rate_interval hl hu 0

theorem height_uniform_interval {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    TendstoUniformlyOn
      (fun k x => Complex.ofReal
        (heightExtension (log a) (recoveredInverse (minimumAt (log a) k)) x))
      (fun x : ℝ => kneserTower (log a) x) atTop K := by
  have r := single_order_interval hl hu
  obtain ⟨C,hC,hf⟩ := r.heights _ ((eventually_gt_atTop 0).mono r.minimum) 0 K hK hs
  simp only [iteratedDeriv_zero] at hf
  have ht : Tendsto (fun k : ℕ => C*(k:ℝ)^(-Rate.exponent (log a))) atTop (𝓝 0) := by
    simpa using (((tendsto_rpow_neg_atTop (lt_trans (by norm_num) r.exponent)).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C)
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [hf,ht.eventually (gt_mem_nhds hε)] with k hk hke x hx
  rw [dist_comm,dist_eq_norm]
  exact (hk x hx).trans_lt hke

end TetrationEnergy.Single
