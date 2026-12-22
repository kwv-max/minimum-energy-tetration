import TetrationEnergy.Single.RealFixed.Uniform.Trial
import TetrationEnergy.Single.RealFixed.Uniform.Monotone

/-! Joint error for all bases and the full, noncompact, real height domain. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Set Filter Topology Welding Recover
variable {L x M : ℝ} (p : Param L)

include p in
theorem Param.log_le_one : L ≤ 1 :=
  (le_mul_of_one_le_right p.Lpos.le p.p_gt.le).trans (p.fixed.le.trans p.small)

include p in
theorem Param.transfer_bound :
    heightFactor L (L/2) 2 * L^4 ≤ 48 := by
  have hL := p.Lpos
  have hb := p.log_le_one
  rw [show heightFactor L (L/2) 2 * L^4 = 8*L^2+8*L+32 by
    unfold heightFactor sensitivity; field_simp; ring]
  nlinarith only [hb,mul_le_mul_of_nonneg_left hb hL.le]

theorem Param.lifted {g : ℝ → ℝ} {k : ℕ} {ε : ℝ} (hk : 0 < k)
    (hε : 0 ≤ ε) (he : ε ≤ 1/2) (hg : Trial L k g)
    (hv : ∀ x ∈ Icc (0:ℝ) 1, (1/L)^4 * |g x - p.speed x| ≤ ε) :
    Recovers L k g ∧ ∀ h ∈ Ioi (-2:ℝ),
      |recoveredTower L g h - recoveredTower L p.speed h| ≤ 48 * ε := by
  have hL := p.Lpos
  have hl := p.log_le_one
  have hw := p.unit_speed
  have hq : Speed (L/2) 2 p.speed :=
    ⟨by positivity,hw.cont,fun x hx => (half_le_self hL.le).trans (hw.lower x hx),
      fun x hx => (hw.upper x hx).trans (by norm_num)⟩
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |g x - p.speed x| ≤ L^4*ε := by
    have ha := hv x hx
    rwa [one_div,inv_pow,inv_mul_le_iff₀ (by positivity)] at ha
  have hu : L^4*ε ≤ L/2 := by
    have ht : L^4 ≤ L^1 := pow_le_pow_of_le_one hL.le hl (by norm_num)
    rw [pow_one] at ht
    exact (mul_le_mul ht he hε hL.le).trans_eq (by ring)
  have hq' : Speed (L/2) 2 g := by
    refine ⟨by positivity,hg.2.1,fun x hx => ?_,fun x hx => ?_⟩
    · linarith only [(abs_le.mp (hd x hx)).1,hw.lower x hx,hu]
    · linarith only [(abs_le.mp (hd x hx)).2,hw.upper x hx,hu,hl]
  refine ⟨hg.recovers hL hk (fun x hx => hq'.pos.trans_le (hq'.lower x hx)),fun _ hh => ?_⟩
  refine (p.tower_error hq' hq hd hh).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right p.transfer_bound hε

theorem uniform_heights (hM : 0 ≤ M) :
    ∃ C > (0:ℝ), ∀ᶠ k : ℕ in atTop, ∀ {L : ℝ} (p : Param L),
      ∀ g, Trial L k g → energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ ∀ h ∈ Ioi (-2:ℝ),
        |recoveredTower L g h - recoveredTower L p.speed h| ≤ C/k := by
  obtain ⟨C,hC,hb⟩ := uniform_trial hM 0 4
  refine ⟨48*C,by positivity,?_⟩
  filter_upwards [hb,eventually_gt_atTop 0,
    (div_nat_zero C).eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2))]
    with k hu hk he L p g hg hg'
  have hv := hu p g hg hg'
  simp only [iteratedDerivWithin_zero] at hv
  simpa only [mul_div_assoc] using p.lifted hk (by positivity) he.le hg hv

end TetrationEnergy.Single.RealFixed
