import TetrationEnergy.Single.RealFixed.Shape.LogSpeed
import TetrationEnergy.Single.RealFixed.Shape.Unique

/-! Eventual convexity of the logarithm of the derivative implies the derivative-free chord condition. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y h : ℝ} (p : Param L) {T : ℝ → ℝ}

def rateAt (μ x : ℝ) := pieceSlope μ * exp (log μ * x)

theorem Param.rateAt_pos (x : ℝ) : 0 < rateAt p.t x :=
  mul_pos p.pieceSlope_pos (exp_pos _)

theorem Param.deriv_ratio {u v : ℝ}
    (hu : 0 < deriv T (h+u)) (hv : 0 < deriv T (h+v))
    (hh : logSpeed T (h+v) - logSpeed T (h+u) ≤ log p.t * ((h+v)-(h+u))) :
    deriv T (h+v) / rateAt p.t v ≤ deriv T (h+u) / rateAt p.t u := by
  apply (Real.log_le_log_iff (div_pos hv (p.rateAt_pos _))
    (div_pos hu (p.rateAt_pos _))).mp
  rw [log_div hv.ne' (p.rateAt_pos _).ne',log_div hu.ne' (p.rateAt_pos _).ne',
    rateAt,rateAt,log_mul p.pieceSlope_pos.ne' (exp_pos _).ne',
    log_mul p.pieceSlope_pos.ne' (exp_pos _).ne',log_exp,log_exp]
  unfold logSpeed at hh
  linarith only [hh]

theorem Param.chord_of_ratio
    (hd : ∀ t ∈ Icc (0:ℝ) 1, DifferentiableAt ℝ T (h+t))
    (hr : ∀ u v : ℝ, 0 < u → u < v → v < 1 →
      deriv T (h+v) / rateAt p.t v ≤ deriv T (h+u) / rateAt p.t u)
    (hx : x ∈ Ioo (0:ℝ) 1) :
    piece p.t x * (T (h+1) - T h) ≤ T (h+x) - T h := by
  have hm {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 1) (hab : a < b) :
      ∃ t ∈ Ioo a b, T (h+b) - T (h+a) =
        (piece p.t b - piece p.t a) * (deriv T (h+t) / rateAt p.t t) := by
    have hd' (t : ℝ) (ht : t ∈ Icc a b) :
        HasDerivAt (fun y => T (h+y)) (deriv T (h+t)) t := by
      have hh := (hd t (Icc_subset_Icc ha hb ht)).hasDerivAt
      simpa only [Function.comp_def,mul_one] using hh.comp t ((hasDerivAt_id' t).const_add h)
    obtain ⟨t,ht,he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope (fun y => T (h+y))
      (fun t => deriv T (h+t)) hab
      (fun t ht => (hd' t ht).continuousAt.continuousWithinAt)
      (fun t ht => hd' t (Ioo_subset_Icc_self ht)) (piece p.t) (rateAt p.t)
      (fun t _ => (p.piece_deriv t).continuousAt.continuousWithinAt)
      (fun t _ => p.piece_deriv t)
    refine ⟨t,ht,?_⟩
    rw [← mul_div_assoc]
    exact (eq_div_iff (p.rateAt_pos t).ne').mpr he.symm
  obtain ⟨u,hu,he⟩ := hm le_rfl hx.2.le hx.1
  obtain ⟨v,hv,hf⟩ := hm hx.1.le le_rfl hx.2
  rw [add_zero,piece_zero,sub_zero] at he
  rw [p.piece_one] at hf
  have h₀ := p.piece_mem hx
  have hh := mul_le_mul_of_nonneg_left (hr u v hu.1 (hu.2.trans hv.1) hv.2)
    (mul_nonneg h₀.1.le (sub_nonneg.mpr h₀.2.le))
  linear_combination hh + (piece p.t x) * hf - (1-piece p.t x) * he

theorem Param.lower_of_convex (ht : HeightSolution L T) (hc : TailConvex T) :
    LowerChords p.t T := by
  obtain ⟨a,hv,hh⟩ := hc
  filter_upwards [eventually_gt_atTop a,eventually_gt_atTop (-2:ℝ)] with h ha hb x hx
  refine p.chord_of_ratio (fun t ht => (hv _ (by linarith only [ha,ht.1])).1) ?_ hx
  intro u v hu hv' h₁
  exact p.deriv_ratio (hv _ (by linarith)).2 (hv _ (by linarith)).2
    (p.logSpeed_bound ht (by linarith) hv hh (by linarith) (by linarith) (by linarith))

end TetrationEnergy.Single.RealFixed
