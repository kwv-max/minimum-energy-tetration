import TetrationEnergy.Single.RealFixed.Relative
import TetrationEnergy.Single.RealFixed.Jets
import TetrationEnergy.Single.ActualRate

/-! One common absolute error bound on the noncompact height domain (-2,∞). -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real

open Set Welding Recover Filter Topology
variable {L a b h x y ε : ℝ} (p : Param L) {v w : ℝ → ℝ}

theorem Param.unit_pos : ∀ x ∈ Icc (0:ℝ) 1, 0 < p.speed x :=
  fun _ hx => p.speed_pos ⟨hx.1,hx.2.trans_lt p.p_gt⟩

def step (L x : ℝ) := exp (L*x)

theorem Param.step_mem (hx : x ≤ exp p.t) : step L x ≤ exp p.t :=
  (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx p.Lpos.le)).trans_eq p.p_fixed

theorem Param.step_lip (hy : y ≤ exp p.t) : step L y - step L x ≤ |y-x| := by
  have h₁ : step L x = step L y * exp (L*(x-y)) := by
    unfold step
    rw [← exp_add]
    congr 1
    ring
  have h₂ : 0 ≤ L*step L y := mul_nonneg p.Lpos.le (exp_pos _).le
  have h₃ : L*step L y ≤ 1 :=
    (mul_le_mul_of_nonneg_left (p.step_mem hy) p.Lpos.le).trans (p.fixed.le.trans p.small)
  calc
    _ ≤ L*step L y*(y-x) := by
      have hh := mul_le_mul_of_nonneg_left (add_one_le_exp (L*(x-y)))
        (show 0 ≤ step L y from (exp_pos _).le)
      rw [h₁]
      linarith only [hh]
    _ ≤ L*step L y*|y-x| := mul_le_mul_of_nonneg_left (le_abs_self _) h₂
    _ ≤ _ := mul_le_of_le_one_left (abs_nonneg _) h₃

theorem Param.step_iter (hx : x ≤ exp p.t) (hy : y ≤ exp p.t) (n : ℕ) :
    (step L)^[n] x ≤ exp p.t ∧ (step L)^[n] y ≤ exp p.t ∧
    |(step L)^[n] x - (step L)^[n] y| ≤ |x-y| := by
  induction n with
  | zero => exact ⟨hx,hy,le_rfl⟩
  | succ n ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact ⟨p.step_mem ih.1,p.step_mem ih.2.1,abs_sub_le_iff.mpr
      ⟨(p.step_lip ih.1).trans ih.2.2,(p.step_lip ih.2.1).trans
        ((abs_sub_comm _ _).trans_le ih.2.2)⟩⟩

def heightFactor (L a b : ℝ) := b / a^2 + sensitivity a b / L

include p in
theorem Param.tower_error (hv : Speed a b v) (hw : Speed a b w)
    (hd : ∀ t ∈ Icc (0:ℝ) 1, |v t - w t| ≤ ε) (hh : -2 < h) :
    |recoveredTower L v h - recoveredTower L w h| ≤ heightFactor L a b * ε := by
  have ha := hv.pos
  have hb := Recover.top_pos hv
  have hL := p.Lpos
  have he : 0 ≤ ε := (abs_nonneg _).trans (hd 0 (left_mem_Icc.mpr zero_le_one))
  have h₁ := HeightSeed.of_speed hv
  have h₂ := HeightSeed.of_speed hw
  unfold recoveredTower heightFactor
  rw [add_mul]
  rcases lt_or_ge h (-1) with hh'|hh'
  · have h₀ : h ∈ Ioc (-2:ℝ) (-1) := ⟨hh,hh'.le⟩
    rw [heightExtension_backward L h₁.neg_one h₁.zero h₀,
      heightExtension_backward L h₂.neg_one h₂.zero h₀,← sub_div,abs_div,abs_of_pos hL,
      div_mul_eq_mul_div (sensitivity a b)]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    exact div_le_div_of_nonneg_right (log_inverse hv hw hd ⟨by linarith,by linarith⟩) hL.le
  · have h₀ := height_cell hh'
    have hi : h-⌈h⌉₊ ∈ Icc (-1:ℝ) 0 :=
      ⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩
    rw [heightExtension_forward L h₁.neg_one h₁.zero _ h₀,
      heightExtension_forward L h₂.neg_one h₂.zero _ h₀]
    have h₃ := p.step_iter (((inverse_bijective hv).mapsTo hi).2.trans p.p_gt.le)
      (((inverse_bijective hw).mapsTo hi).2.trans p.p_gt.le) ⌈h⌉₊
    refine (h₃.2.2.trans (inverse_error hv hw hd hi)).trans
      (le_add_of_le_of_nonneg (by apply le_of_eq; ring) ?_)
    unfold sensitivity
    positivity

theorem Param.global_bound {M : ℝ} (hM : 0 ≤ M) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ ∀ h ∈ Ioi (-2:ℝ),
      |recoveredTower L g h - recoveredTower L p.speed h| ≤ C/k := by
  obtain ⟨a,b,hv⟩ := speed_of_continuous p.speed_analytic.continuousOn p.unit_pos
  let D := |errorConstant L p.t (√M)| + 1
  have hD : 0 < D := by unfold D; positivity
  have ha := hv.pos
  have hb := Recover.top_pos hv
  have hL := p.Lpos
  have hw : Speed (a/2) (b+a) p.speed :=
    ⟨by positivity,hv.cont,fun x hx => (half_le_self ha.le).trans (hv.lower x hx),
      fun x hx => (hv.upper x hx).trans (le_add_of_nonneg_right ha.le)⟩
  refine ⟨heightFactor L (a/2) (b+a) * D,by unfold heightFactor sensitivity; positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,
    (div_nat_zero D).eventually (gt_mem_nhds (half_pos ha))] with k hk he g hg he'
  have hd (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |g x - p.speed x| ≤ D/k :=
    (p.trial_rate hM hk hg he' x hx).trans (div_le_div_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)) (by positivity))
  have hq : Speed (a/2) (b+a) g := by
    refine ⟨by positivity,hg.2.1,fun x hx => ?_,fun x hx => ?_⟩
    · linarith only [(abs_le.mp (hd x hx)).1,hv.lower x hx,he]
    · linarith only [(abs_le.mp (hd x hx)).2,hv.upper x hx,he,ha]
  exact ⟨hg.recovers hL hk (fun x hx => hq.pos.trans_le (hq.lower x hx)),
    fun _ hh => (p.tower_error hq hw hd hh).trans_eq (mul_div_assoc _ _ _).symm⟩

end TetrationEnergy.Single.RealFixed
