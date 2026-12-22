import TetrationEnergy.Single.RealFixed.Uniform.Edge

/-! The quantifier over bases comes after the uniform degree threshold and constant. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Filter Set Topology Rate
variable {L s R M x : ℝ} (p : Param L) {n : ℕ} {d : Data n} {g : ℝ → ℝ}

theorem edgeJet_nn (hR : 0 ≤ R) (j : ℕ) : 0 ≤ edgeJet R j := by
  have := jetScale_pos j
  unfold edgeJet edgeCost
  positivity

theorem coreCost_nn (hR : 0 ≤ R) (j : ℕ) : 0 ≤ coreCost R j := by
  have := jetScale_pos j
  unfold coreCost
  positivity

theorem Param.invL_le : 1/L ≤ 3*(1/p.t) := by
  have ht := p.pos
  exact (p.inv_scale (show 1 ≤ 1/p.t*p.t by rw [div_mul_cancel₀ _ ht.ne'])).2.2.2

theorem uniform_data (hR : 0 ≤ R) (j D : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ {L : ℝ} (p : Param L),
      ∀ d : Data n, Cap L R d → ∀ x ∈ Icc (0:ℝ) 1,
      (1/L)^D * |iteratedDerivWithin j d.raw.value (Icc 0 1) x -
        iteratedDerivWithin j p.speed (Icc 0 1) x| ≤ C / (n+1) := by
  have hc := coreCost_nn hR j
  have hd := edgeJet_nn hR j
  refine ⟨12^D * coreCost R j + 3^D * edgeJet R j + 1, by positivity, ?_⟩
  filter_upwards [edge_all hR j D,core_polynomial j,half_exp_le_order,
    eventually_ge_atTop j] with n hu hn ha hj L p d h x hx
  have hl := p.Lpos
  have ht := p.pos
  rcases le_total p.t (1/4) with hh|hh
  · have hv := hu p hh d h x hx
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) p.invL_le D)
      (abs_nonneg _)).trans ?_
    rw [mul_pow,mul_assoc]
    have hb := hv.trans (mul_le_mul_of_nonneg_left ha hd)
    refine (mul_le_mul_of_nonneg_left hb (by positivity : (0:ℝ) ≤ 3^D)).trans ?_
    rw [mul_one_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg (by positivity : (0:ℝ) ≤ 12^D) hc]) (by positivity)
  · have h₀ : 1/L ≤ 12 := by
      have hv := (p.inv_scale (show 1 ≤ 4*p.t by linarith)).2.2.2
      linarith only [hv]
    refine (mul_le_mul (pow_le_pow_left₀ (by positivity) h₀ D)
      (p.core_estimate hh hR j hn hj h hx) (abs_nonneg _) (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith only [mul_nonneg (by positivity : (0:ℝ) ≤ 3^D) hd]) (by positivity)

theorem uniform_trial (hM : 0 ≤ M) (j D : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L : ℝ} (p : Param L),
      ∀ g, Trial L k g → energyAt k g ≤ M * energyAt k (minimumAt L k) →
      ∀ x ∈ Icc (0:ℝ) 1,
      (1/L)^D * |iteratedDerivWithin j g (Icc 0 1) x -
        iteratedDerivWithin j p.speed (Icc 0 1) x| ≤ C / k := by
  obtain ⟨C,hC,hb⟩ := uniform_data (sqrt_nonneg M) j D
  refine ⟨C,hC,eventually_order ?_⟩
  filter_upwards [hb] with n hn L p g hg he x hx
  obtain ⟨d,hd,heq⟩ := trial_pack p.Lpos hM hg he
  have hh : EqOn g d.raw.value (Icc 0 1) := fun y hy =>
    (heq hy).trans (raw_value d hy).symm
  rw [iteratedDerivWithin_congr hh hx,Nat.cast_add_one]
  exact hn p d hd x hx

theorem uniform_jets (hM : 0 ≤ M) (J D : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ k : ℕ in atTop, J < k ∧ ∀ {L : ℝ} (p : Param L),
      ∀ g, Trial L k g → energyAt k g ≤ M * energyAt k (minimumAt L k) →
      ∀ j ≤ J, ∀ x ∈ Icc (0:ℝ) 1,
      (1/L)^D * |iteratedDerivWithin j g (Icc 0 1) x -
        iteratedDerivWithin j p.speed (Icc 0 1) x| ≤ C / k := by
  choose C hC hb using fun j => uniform_trial hM j D
  obtain ⟨B,hB⟩ := ((finite_Iic J).image C).bddAbove
  have hle {j : ℕ} (hj : j ≤ J) : C j ≤ B := hB (mem_image_of_mem _ hj)
  have hall := (eventually_all_finite (finite_Iic J)).mpr fun j _ => hb j
  refine ⟨B,(hC J).trans_le (hle le_rfl),?_⟩
  filter_upwards [eventually_gt_atTop J,hall] with k hk h'
  exact ⟨hk, fun p g hg he j hj x hx => (h' j hj p g hg he x hx).trans
    (div_le_div_of_nonneg_right (hle hj) (by positivity))⟩

end TetrationEnergy.Single.RealFixed
