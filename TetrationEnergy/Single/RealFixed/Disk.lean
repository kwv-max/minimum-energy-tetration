import TetrationEnergy.Single.RealFixed.Character
import TetrationEnergy.Single.RealFixed.Trial
import TetrationEnergy.Single.ComplexSeam
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-! The disk estimate comes directly from the coefficient estimate, including for Sobolev competitors. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Set Filter Topology
variable {L R r : ℝ} (b : Param L) {n : ℕ} {d : Data n} {z : ℂ}

def Param.holo (z : ℂ) : ℂ :=
  1 + ∑' j, (b.a j:ℂ) * (z / (exp b.t:ℂ))^(j+1)

theorem Param.holo_real (x : ℝ) : b.holo x = (b.speed x : ℂ) := by
  simp [Param.speed,Param.u,Param.holo,Complex.ofReal_tsum]

theorem Param.holo_sum (hz : ‖z‖ ≤ exp b.t) :
    HasSum (fun j => (b.a j:ℂ) * (z / (exp b.t:ℂ))^(j+1)) (b.holo z - 1) := by
  rw [Param.holo,add_sub_cancel_left]
  apply Summable.hasSum
  refine Summable.of_norm_bounded b.a_sum fun j => ?_
  rw [norm_mul,norm_pow,norm_div,Complex.norm_real,Complex.norm_real,
    Real.norm_eq_abs,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (by positivity)
    ((div_le_one (exp_pos _)).mpr hz))

theorem Param.A_sum (d : Data n) (z : ℂ) :
    HasSum (fun j => ((coord b.t d j / weight b.t (j+1) : ℝ):ℂ) *
      (z / (exp b.t:ℂ))^(j+1)) (d.A z - 1) := by
  rw [Data.A,add_sub_cancel_left]
  have he : (∑ j : Fin (n+1), (d.coeff j:ℂ) * z^(j.val+1)) =
      ∑ j ∈ Finset.range (n+1), ((coord b.t d j / weight b.t (j+1) : ℝ):ℂ) *
        (z / (exp b.t:ℂ))^(j+1) := by
    rw [Finset.sum_range]
    refine sum_congr rfl fun j _ => ?_
    have hw := b.weight_pos (j.val+1)
    have hf : (exp b.t:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (exp_pos _).ne'
    rw [coord_fin,mul_assoc,mul_div_cancel_left₀ _ hw.ne',div_pow]
    push_cast
    field_simp
  rw [he]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  simp [coord_out b.t d (show n < j from Nat.le_of_not_lt (mt mem_range.mpr hj))]

theorem Param.A_rate (hR : 0 ≤ R) (hd : Cap L R d)
    (hz : ‖z‖ / exp b.t ≤ r) (hr : r < 1) :
    ‖d.A z - b.holo z‖ ≤ total r * cost L b.t R / (n+1) := by
  have h₀ := (by positivity : 0 ≤ ‖z‖ / exp b.t).trans hz
  have h := (b.A_sum d z).sub (b.holo_sum ((div_le_one (exp_pos _)).mp (hz.trans hr.le)))
  rw [sub_sub_sub_cancel_right] at h
  rw [mul_div_assoc]
  refine h.norm_le_of_bounded ((geom_sum (by rwa [abs_of_nonneg h₀] : |r| < 1)).mul_right _)
    fun j => ?_
  rw [← sub_mul,← Complex.ofReal_sub,Param.a,← sub_div,norm_mul,Complex.norm_real,
    Real.norm_eq_abs,abs_div,abs_of_pos (b.weight_pos _),norm_pow,norm_div,Complex.norm_real,
    Real.norm_eq_abs,abs_of_pos (exp_pos _)]
  refine (mul_le_mul ((div_le_self (abs_nonneg _) (b.weight_one _)).trans
    (b.approx hR hd j)) (pow_le_pow_left₀ (by positivity) hz _) (by positivity)
      (by have := b.cost_nn hR; positivity)).trans_eq ?_
  unfold geom
  ring

def Param.disk := {z : ℂ | ‖z‖ < exp b.t}

theorem Param.disk_open : IsOpen b.disk := isOpen_lt continuous_norm continuous_const

theorem Param.disk_real {x : ℝ} (hx : |x| < exp b.t) : (x:ℂ) ∈ b.disk := by
  change ‖(x:ℂ)‖ < _
  rwa [Complex.norm_real,Real.norm_eq_abs]

theorem Param.disk_unit : MapsTo Complex.ofReal (Icc 0 1) b.disk := fun _ hx =>
  b.disk_real (by rw [abs_of_nonneg hx.1]; exact hx.2.trans_lt b.p_gt)

theorem Param.poly_local :
    TendstoLocallyUniformlyOn (fun n => (polyData n L).A) b.holo atTop b.disk := by
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x hx
  obtain ⟨q,hq,hq'⟩ := exists_between ((div_lt_one (exp_pos b.t)).mpr
    (show ‖x‖ < exp b.t from hx))
  have hu : IsOpen {z : ℂ | ‖z‖ / exp b.t < q} :=
    isOpen_lt (continuous_norm.div_const _) continuous_const
  refine ⟨_,mem_nhdsWithin_of_mem_nhds (hu.mem_nhds hq),?_⟩
  filter_upwards [(div_order_zero (total q * cost L b.t 1)).eventually (gt_mem_nhds hε)]
    with n hn y hy
  rw [dist_comm,dist_eq_norm]
  exact (b.A_rate zero_le_one (Cap.poly b.Lpos n)
    (show ‖y‖ / exp b.t < q from hy).le hq').trans_lt hn

theorem Param.diff : DifferentiableOn ℂ b.holo b.disk := by
  refine b.poly_local.differentiableOn (Eventually.of_forall fun n => ?_) b.disk_open
  unfold Data.A
  fun_prop

theorem Param.analytic : AnalyticOnNhd ℂ b.holo b.disk :=
  b.diff.analyticOnNhd b.disk_open

theorem Param.speed_analytic_at {x : ℝ} (hx : |x| < exp b.t) :
    AnalyticAt ℝ b.speed x := by
  have ha : AnalyticAt ℝ b.holo (x:ℂ) := (b.analytic _ (b.disk_real hx)).restrictScalars
  have he := (Complex.reCLM.analyticAt _).comp (ha.comp (Complex.ofRealCLM.analyticAt x))
  change AnalyticAt ℝ (fun y : ℝ => (b.holo y).re) x at he
  simpa only [b.holo_real,Complex.ofReal_re] using he

theorem Param.speed_analytic : AnalyticOnNhd ℝ b.speed (Icc 0 1) :=
  fun _ hx => b.speed_analytic_at (by rw [abs_of_nonneg hx.1]; exact hx.2.trans_lt b.p_gt)

end TetrationEnergy.Single.RealFixed
