import TetrationEnergy.Single.RealFixed.Shape.LogSpeed

/-! The real flow identity persists on the entire positive branch by analytic continuation. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x : ℝ} (p : Param L)

abbrev Param.tower : ℝ → ℝ := recoveredTower L p.speed

theorem Param.tower_range (hx : -1 < x) : p.tower x ∈ Ioo (0:ℝ) (exp p.t) :=
  ⟨p.real_tower.1.neg_one.symm.trans_lt
    (p.real_tower.1.strict (by norm_num) (show -2 < x by linarith) hx),
    (p.height_range p.unit_speed hx.le).2⟩

theorem Param.tower_diff (hx : -2 < x) : DifferentiableAt ℝ p.tower x :=
  (p.real_tower.2.1 _ hx).differentiableAt

theorem Param.tower_ode : EqOn (deriv p.tower)
    (fun h => time p.speed 1 * p.speed (p.tower h)) (Ioi (-1:ℝ)) := by
  have ha (h : ℝ) (hh : -1 < h) : AnalyticAt ℝ p.tower h :=
    p.real_tower.2.1 h (show -2 < h by linarith)
  have ha' : AnalyticOnNhd ℝ (deriv p.tower) (Ioi (-1)) := fun h hh => (ha h hh).deriv
  have hb : AnalyticOnNhd ℝ (fun h => time p.speed 1 * p.speed (p.tower h))
      (Ioi (-1)) := by
    intro h hh
    have hd := p.tower_range hh
    have hc := p.speed_analytic_at (show |p.tower h| < exp p.t by
      rw [abs_of_pos hd.1]; exact hd.2)
    exact analyticAt_const.mul (hc.comp (ha h hh))
  have hu := flowSeed_spec p.unit_speed p.speed_analytic
  have he : p.tower =ᶠ[𝓝 (-1/2:ℝ)] flowSeed p.speed := by
    filter_upwards [Icc_mem_nhds (by norm_num : (-1:ℝ) < -1/2)
      (by norm_num : (-1/2:ℝ)<0)] with t ht
    exact (heightExtension_base L ht).trans (hu.same ht).symm
  refine ha'.eqOn_of_preconnected_of_eventuallyEq hb (convex_Ioi _).isPreconnected
    (show (-1/2:ℝ) ∈ Ioi (-1) by norm_num) ?_
  filter_upwards [he.deriv,he,hu.ode (-1/2) (by norm_num)] with t ht hu' hv
  rw [ht,hv,hu']

theorem Param.tower_deriv_pos (hx : -2 < x) : 0 < deriv p.tower x := by
  have hy : -1 < x+1 := by linarith
  have he : 0 < deriv p.tower (x+1) := by
    rw [p.tower_ode hy]
    exact mul_pos (Recover.time_pos p.unit_speed)
      (p.speed_pos (Ioo_subset_Ico_self (p.tower_range hy)))
  rw [deriv_step (T:=p.tower) p.real_tower.1 hx (p.tower_diff hx)
    (p.tower_diff (by linarith))] at he
  exact pos_of_mul_pos_right he (mul_pos p.Lpos (p.tower_range hy).1).le

theorem Param.logSpeed_diff (hx : -2 < x) : DifferentiableAt ℝ (logSpeed p.tower) x :=
  (p.real_tower.2.1 x hx).deriv.differentiableAt.log (p.tower_deriv_pos hx).ne'

end TetrationEnergy.Single.RealFixed
