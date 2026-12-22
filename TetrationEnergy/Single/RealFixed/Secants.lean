import TetrationEnergy.Single.RealFixed.Series
import Mathlib.Analysis.Normed.Group.FunctionSeries

/-! A summable first moment gives a continuous divided difference on the closed square. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Filter Topology Set
variable {L x y : ℝ} (b : Param L)

def square := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1

def monoSec (j : ℕ) (p : ℝ × ℝ) :=
  ∑ i ∈ range (j+1), p.2^i * p.1^(j-i)

theorem monoSec_bound (j : ℕ) (p : ℝ × ℝ) (hp : p ∈ square) :
    |b.a j * monoSec j p| ≤ ((j:ℝ)+1)*|b.a j| := by
  have ht : |monoSec j p| ≤ (j:ℝ)+1 := by
    unfold monoSec
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have h : (∑ _i ∈ range (j+1), (1:ℝ)) = (j:ℝ)+1 := by simp
    refine le_trans (sum_le_sum ?_) h.le
    intro i _
    rw [abs_mul,abs_pow,abs_pow,abs_of_nonneg hp.1.1,abs_of_nonneg hp.2.1]
    exact mul_le_one₀ (pow_le_one₀ hp.2.1 hp.2.2) (pow_nonneg hp.1.1 _)
      (pow_le_one₀ hp.1.1 hp.1.2)
  rw [abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right ht (abs_nonneg _)

def Param.secant (p : ℝ × ℝ) := ∑' j, b.a j * monoSec j p

theorem Param.secant_cont : ContinuousOn b.secant square := by
  unfold Param.secant
  refine continuousOn_tsum (fun j => ?_) b.a_moment fun j p hp => ?_
  · unfold monoSec
    fun_prop
  · rw [Real.norm_eq_abs]; exact monoSec_bound b j p hp

theorem Param.secant_eq (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) :
    b.secant (x,y) * (y-x) = b.u y - b.u x := by
  have h : Summable fun j => b.a j * monoSec j (x,y) :=
    Summable.of_norm_bounded b.a_moment fun j => by
      rw [Real.norm_eq_abs]; exact monoSec_bound b j _ ⟨hx,hy⟩
  have hu := (b.u_sum (by rw [abs_of_nonneg hy.1]; exact hy.2 : |y| ≤ 1)).sub
    (b.u_sum (by rw [abs_of_nonneg hx.1]; exact hx.2 : |x| ≤ 1))
  rw [sub_sub_sub_cancel_right] at hu
  apply HasSum.unique ((h.hasSum).mul_right (y-x))
  refine hu.congr_fun fun j => ?_
  rw [mul_assoc,← mul_sub]
  exact congrArg (b.a j * ·) (geom_sum₂_mul y x (j+1))

theorem Param.secant_deriv (hx : x ∈ Icc (0:ℝ) 1) :
    HasDerivWithinAt b.u (b.secant (x,x)) (Icc 0 1) x := by
  rw [hasDerivWithinAt_iff_tendsto_slope]
  have hc : ContinuousOn (fun y => b.secant (x,y)) (Icc 0 1) :=
    b.secant_cont.comp (continuousOn_const.prodMk continuousOn_id)
      (fun _ hy => ⟨hx,hy⟩)
  apply ((hc x hx).mono (sdiff_subset : Icc (0:ℝ) 1 \ {x} ⊆ _)).tendsto.congr'
  filter_upwards [self_mem_nhdsWithin] with y hy
  have hn : y ≠ x := hy.2
  rw [slope_def_field,← b.secant_eq hx hy.1,mul_div_cancel_right₀ _ (sub_ne_zero.mpr hn)]

theorem Param.u_c1 : ContDiffOn ℝ 1 b.u (Icc 0 1) := by
  have hu := uniqueDiffOn_Icc (zero_lt_one : (0:ℝ)<1)
  rw [contDiffOn_one_iff_derivWithin hu]
  refine ⟨fun x hx => (b.secant_deriv hx).differentiableWithinAt,?_⟩
  have hc : ContinuousOn (fun x => b.secant (x,x)) (Icc 0 1) :=
    b.secant_cont.comp (continuousOn_id.prodMk continuousOn_id) fun _ hx => ⟨hx,hx⟩
  exact hc.congr fun x hx => (b.secant_deriv hx).derivWithin (hu _ hx)

end TetrationEnergy.Single.RealFixed
