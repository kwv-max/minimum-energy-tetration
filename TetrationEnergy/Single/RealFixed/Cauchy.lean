import TetrationEnergy.Single.RealFixed.Disk
import TetrationEnergy.Single.Jets.JetsAnalytic
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Analytic.IsolatedZeros

/-! Cauchy estimates on a fixed tube around the real unit interval. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Set Filter Topology
variable {L R x : ℝ} (b : Param L) {n : ℕ} {d : Data n}

theorem Param.germ : ∀ᶠ x in 𝓝 (0:ℝ),
    b.speed (exp (L*x)) = L * exp (L*x) * b.speed x := by
  have h₀ := b.speed_analytic 0 (left_mem_Icc.mpr zero_le_one)
  have h₁ := b.speed_analytic 1 (right_mem_Icc.mpr zero_le_one)
  have h : AnalyticAt ℝ (fun x => exp (L*x)) 0 :=
    (analyticAt_const.mul analyticAt_id).rexp
  have hc : AnalyticAt ℝ (fun x => b.speed (exp (L*x))) 0 :=
    (show AnalyticAt ℝ b.speed ((fun x => exp (L*x)) 0) by simpa using h₁).comp (f:=fun x => exp (L*x)) (x:=0) h
  have hd : AnalyticAt ℝ (fun x => L * exp (L*x) * b.speed x) 0 :=
    ((analyticAt_const (v:=L)).mul h).mul h₀
  apply (hc.frequently_eq_iff_eventually_eq hd).mp
  refine Frequently.filter_mono (Eventually.frequently ?_) (nhdsGT_le_nhdsNE 0)
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (exp_pos b.t))] with x hx hx'
  exact b.speed_regular.2.2 x ⟨le_of_lt hx,le_of_lt hx'⟩

def width (t : ℝ) := (exp t-1)/2
def fraction (t : ℝ) := (1+width t)/exp t
def jetCost (L t R : ℝ) (j : ℕ) :=
  (j.factorial:ℝ) * (total (fraction t) * cost L t R) / width t ^ j

theorem Param.width_pos : 0 < width b.t := half_pos (sub_pos.mpr b.p_gt)

theorem Param.fraction_lt : fraction b.t < 1 := by
  rw [fraction,div_lt_one (exp_pos _),width]
  linarith [b.p_gt]

theorem Param.tube (hx : x ∈ Icc (0:ℝ) 1) {z : ℂ}
    (hz : z ∈ Metric.closedBall (x:ℂ) (width b.t)) :
    ‖z‖ / exp b.t ≤ fraction b.t := by
  have h : ‖(x:ℂ)‖ ≤ 1 := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hx.1]; exact hx.2
  have hh : ‖z‖ ≤ ‖(x:ℂ)‖ + dist z (x:ℂ) := by
    rw [add_comm]
    simpa only [dist_zero_right] using dist_triangle z (x:ℂ) 0
  exact div_le_div_of_nonneg_right
    (hh.trans (add_le_add h (Metric.mem_closedBall.mp hz))) (exp_pos _).le

theorem Param.left_jet (hR : 0 ≤ R) (hd : Cap L R d) (j : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDeriv j d.left x - iteratedDerivWithin j b.speed (Icc 0 1) x| ≤
      jetCost L b.t R j / (n+1) := by
  have ha : DifferentiableOn ℂ d.A b.disk := by unfold Data.A; fun_prop
  have hb : Metric.closedBall (x:ℂ) (width b.t) ⊆ b.disk :=
    fun _ hz => (div_lt_one (exp_pos _)).mp ((b.tube hx hz).trans_lt b.fraction_lt)
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j b.width_pos
    ((ha.sub b.diff).diffContOnCl_ball hb)
    (fun z hz => b.A_rate hR hd (b.tube hx (Metric.sphere_subset_closedBall hz)) b.fraction_lt)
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
  unfold jetCost
  ring

end TetrationEnergy.Single.RealFixed
