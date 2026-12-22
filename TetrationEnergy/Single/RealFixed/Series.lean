import TetrationEnergy.Single.RealFixed.Limit

/-! Power series on the normalized disk and uniform error bounds on smaller real intervals. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Filter Topology
variable {L R z r x : ℝ} (b : Param L) {n : ℕ} {d : Data n}

def Param.u (z : ℝ) := 1 + ∑' j, b.a j * z^(j+1)

theorem Param.u_zero : b.u 0 = 1 := by simp [Param.u]

theorem Param.u_sum (hz : |z| ≤ 1) :
    HasSum (fun j => b.a j * z^(j+1)) (b.u z - 1) := by
  rw [Param.u,add_sub_cancel_left]
  apply Summable.hasSum
  refine Summable.of_norm_bounded b.a_sum fun j => ?_
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hz)

theorem Param.poly_sum (d : Data n) (z : ℝ) :
    HasSum (fun j => coord b.t d j / weight b.t (j+1) * z^(j+1))
      (d.left (exp b.t * z) - 1) := by
  rw [Data.left,add_sub_cancel_left]
  have he : (∑ j : Fin (n+1), d.coeff j * (exp b.t*z)^(j.val+1)) =
      ∑ j ∈ range (n+1), coord b.t d j / weight b.t (j+1) * z^(j+1) := by
    rw [sum_range]
    refine sum_congr rfl fun j _ => ?_
    rw [coord_fin,mul_pow]
    have hw := b.weight_pos (j.val+1)
    field_simp
  rw [he]
  refine hasSum_sum_of_ne_finset_zero fun j hj => ?_
  simp [coord_out b.t d (show n < j from Nat.le_of_not_lt (mt mem_range.mpr hj))]

def geom (r : ℝ) (j : ℕ) := ((j:ℝ)+2)^2 * r^(j+1)
def total (r : ℝ) := ∑' j, geom r j

theorem geom_sum (hr : |r| < 1) : HasSum (geom r) (total r) := by
  have h (k : ℕ) := summable_pow_mul_geometric_of_norm_lt_one k (show ‖r‖ < 1 by
    rwa [Real.norm_eq_abs])
  apply Summable.hasSum
  refine (((h 2).add ((h 1).mul_left 4)).add ((h 0).mul_left 4) |>.mul_right r).congr ?_
  intro j
  simp only [geom,pow_succ]
  ring

theorem Param.left_rate (hR : 0 ≤ R) (hd : Cap L R d) (hz : |z| ≤ r) (hr : r < 1) :
    |d.left (exp b.t * z) - b.u z| ≤ total r * cost L b.t R / (n+1) := by
  have h₀ := (abs_nonneg _).trans hz
  have h := (b.poly_sum d z).sub (b.u_sum (hz.trans hr.le))
  rw [sub_sub_sub_cancel_right] at h
  rw [← Real.norm_eq_abs,mul_div_assoc]
  refine h.norm_le_of_bounded ((geom_sum (by rwa [abs_of_nonneg h₀] : |r| < 1)).mul_right _)
    fun j => ?_
  rw [Real.norm_eq_abs,Param.a,← sub_mul,← sub_div,abs_mul,abs_div,abs_pow,
    abs_of_pos (b.weight_pos _)]
  refine (mul_le_mul ((div_le_self (abs_nonneg _) (b.weight_one _)).trans
    (b.approx hR hd j)) (pow_le_pow_left₀ (abs_nonneg _) hz _) (by positivity)
      (by have := b.cost_nn hR; positivity)).trans_eq ?_
  unfold geom
  ring

theorem Param.poly_tendsto (hz : z ∈ Set.Ico (0:ℝ) 1) :
    Tendsto (fun n => (polyData n L).left (exp b.t*z)) atTop (𝓝 (b.u z)) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun n => norm_nonneg _)
    (Eventually.of_forall fun n => ?_) (div_order_zero (total z * cost L b.t 1))
  rw [Real.norm_eq_abs]
  exact b.left_rate zero_le_one (Cap.poly b.Lpos n) (abs_of_nonneg hz.1).le hz.2

def Param.speed (x : ℝ) := b.u (x / exp b.t)
def errorConstant (L t R : ℝ) := R * budget t + total (1/exp t) * cost L t R

theorem Param.value_rate (hR : 0 ≤ R) (hd : Cap L R d) (hx : x ∈ Set.Icc (0:ℝ) 1) :
    |d.value x - b.speed x| ≤ errorConstant L b.t R / (n+1) := by
  have h₁ : |x / exp b.t| ≤ 1 / exp b.t := by
    rw [abs_div,abs_of_nonneg hx.1,abs_of_pos (exp_pos _)]
    exact div_le_div_of_nonneg_right hx.2 (exp_pos _).le
  have h₂ := b.left_rate hR hd h₁
    ((div_lt_one (exp_pos _)).mpr (one_lt_exp_iff.mpr b.pos))
  rw [mul_div_cancel₀ _ (exp_pos _).ne'] at h₂
  rw [errorConstant,add_div]
  exact (abs_sub_le _ (d.left x) _).trans
    (add_le_add ((remainder_le d hx).trans (b.cap_tail hR hd)) h₂)

end TetrationEnergy.Single.RealFixed
