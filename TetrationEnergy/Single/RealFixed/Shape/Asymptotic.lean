import TetrationEnergy.Single.RealFixed.Shape.Flow

/-! A common limit for the logarithmic derivative of height speed, even at a double fixed point. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y : ℝ} (p : Param L)

theorem Param.log_rule (hx : -2 < x) :
    logSpeed p.tower (x+1) = log L + L*p.tower x + logSpeed p.tower x :=
  logSpeed_step p.Lpos p.real_tower.1 hx (p.tower_diff hx)
    (p.tower_diff (by linarith)) (p.tower_deriv_pos hx)

theorem Param.deriv_anti : StrictAntiOn (deriv p.tower) (Ioi (-2:ℝ)) := by
  intro x hx y hy hxy
  have ha : -1 < x+1 := by linarith [show -2 < x from hx]
  have hb : -1 < y+1 := by linarith [show -2 < y from hy]
  have hd : deriv p.tower (y+1) < deriv p.tower (x+1) := by
    rw [p.tower_ode ha,p.tower_ode hb]
    exact mul_lt_mul_of_pos_left (p.decreases
      (Ioo_subset_Icc_self (p.tower_range ha)) (Ioo_subset_Icc_self (p.tower_range hb))
      (p.real_tower.1.strict (show -2 < x+1 by linarith)
        (show -2 < y+1 by linarith) (add_lt_add_left hxy 1))) (time_pos p.unit_speed)
  have hh : logSpeed p.tower (y+1) < logSpeed p.tower (x+1) :=
    log_lt_log (p.tower_deriv_pos (by linarith)) hd
  rw [p.log_rule hx,p.log_rule hy] at hh
  have hu := mul_lt_mul_of_pos_left (p.real_tower.1.strict hx hy hxy) p.Lpos
  apply (log_lt_log_iff (p.tower_deriv_pos hy) (p.tower_deriv_pos hx)).mp
  change logSpeed p.tower y < logSpeed p.tower x
  linarith only [hh,hu]

theorem Param.log_rule_deriv (hx : -2 < x) :
    deriv (logSpeed p.tower) (x+1) = L*deriv p.tower x + deriv (logSpeed p.tower) x := by
  have ha := (p.logSpeed_diff (show -2 < x+1 by linarith)).hasDerivAt.comp x
    ((hasDerivAt_id' x).add_const 1)
  have hb := (((p.tower_diff hx).hasDerivAt.const_mul L).const_add (log L)).add
    (p.logSpeed_diff hx).hasDerivAt
  have he : (fun y => log L + L*p.tower y + logSpeed p.tower y) =ᶠ[𝓝 x]
      logSpeed p.tower ∘ (fun y => y+1) := (lt_mem_nhds hx).mono fun _ h => (p.log_rule h).symm
  simpa only [mul_one] using (ha.congr_of_eventuallyEq he).unique hb

theorem Param.log_rule_flow (hx : -1 < x) :
    deriv (logSpeed p.tower) x =
      time p.speed 1 * derivWithin p.speed (Icc 0 (exp p.t)) (p.tower x) := by
  have hh : -2 < x := by linarith
  have he := p.tower_range hx
  have hd := p.speed_analytic_at (show |p.tower x| < exp p.t by
    rw [abs_of_pos he.1]; exact he.2)
  have h := (hd.differentiableAt.hasDerivAt.comp x
    (p.tower_diff hh).hasDerivAt).const_mul (time p.speed 1)
  have hg : deriv p.tower =ᶠ[𝓝 x] fun y => time p.speed 1 * p.speed (p.tower y) :=
    (lt_mem_nhds hx).mono fun _ ht => p.tower_ode ht
  have hu := ((h.congr_of_eventuallyEq hg).log (p.tower_deriv_pos hh).ne').deriv
  unfold logSpeed
  rw [hu,derivWithin_of_mem_nhds (Icc_mem_nhds he.1 he.2)]
  have := p.tower_deriv_pos hh
  field_simp

def Param.asymptoticSlope : ℝ :=
  time p.speed 1 * derivWithin p.speed (Icc 0 (exp p.t)) (exp p.t)

theorem Param.log_rule_limit :
    Tendsto (deriv (logSpeed p.tower)) atTop (𝓝 p.asymptoticSlope) := by
  have hd := (contDiffOn_one_iff_derivWithin
    (uniqueDiffOn_Icc (exp_pos p.t))).mp p.speed_regular.1
  have ht : Tendsto p.tower atTop (𝓝[Icc 0 (exp p.t)] (exp p.t)) :=
    tendsto_nhdsWithin_iff.mpr ⟨p.real_tower.2.2,(eventually_gt_atTop (-1:ℝ)).mono
      fun _ hh => Ioo_subset_Icc_self (p.tower_range hh)⟩
  have hc := (hd.2 _ (right_mem_Icc.mpr (exp_pos _).le)).tendsto.comp ht
  exact (hc.const_mul (time p.speed 1)).congr'
    ((eventually_gt_atTop (-1:ℝ)).mono fun _ hh => (p.log_rule_flow hh).symm)

end TetrationEnergy.Single.RealFixed
