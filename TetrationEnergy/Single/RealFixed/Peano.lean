import TetrationEnergy.Single.Taylor
import Mathlib.Data.Nat.Choose.Sum

/-! The alternating binomial kernel is dominated without losing a factor 2^n. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Jets MeasureTheory
open scoped RealInnerProductSpace

def kernel (n i : ℕ) (x : ℝ) :=
  ∑ j ∈ range (n+1), (n.choose j : ℝ) * ((-x)^(n-j) * ((j:ℝ)-1)^i)

private theorem shifted (i : ℕ) (x : ℝ) :
    x^i = ((x-1)^i + ∑ l ∈ range i, (i.choose l : ℝ) * (x-1)^l) := by
  have h := add_pow (x-1) 1 i
  rw [sub_add_cancel,sum_range_succ] at h
  simp only [one_pow,mul_one,Nat.choose_self,Nat.cast_one] at h
  rw [h,add_comm]
  congr 1
  exact sum_congr rfl fun l _ => mul_comm _ _

theorem kernel_step (n i : ℕ) (x : ℝ) :
    kernel (n+1) i x = (1-x) * kernel n i x +
      ∑ l ∈ range i, (i.choose l : ℝ) * kernel n l x := by
  unfold kernel
  rw [sum_choose_succ_mul (fun j k => (-x)^k * ((j:ℝ)-1)^i) n]
  rw [← sum_add_distrib,mul_sum]
  simp only [mul_sum]
  rw [sum_comm (s:=range i) (t:=range (n+1)),← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have hu : n + 1 - j = n - j + 1 := by have := mem_range.mp hj; omega
  rw [hu,pow_succ,Nat.cast_add_one,add_sub_cancel_right, shifted i (j:ℝ)]
  have he : (∑ l ∈ range i, (i.choose l:ℝ) *
      ((n.choose j:ℝ) * ((-x)^(n-j)*((j:ℝ)-1)^l))) =
      (n.choose j:ℝ) * (-x)^(n-j) * ∑ l ∈ range i, (i.choose l:ℝ) * ((j:ℝ)-1)^l := by
    rw [mul_sum]
    exact sum_congr rfl fun l _ => by ring
  rw [he]
  ring

theorem kernel_bound {x : ℝ} (hx : x ∈ Set.Icc (0:ℝ) 1) (n i : ℕ) :
    |kernel n i x| ≤ ((n:ℝ)+1)^i := by
  induction n generalizing i with
  | zero => simp [kernel,abs_pow]
  | succ n ih =>
    rw [kernel_step]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hx.2)]
    have h : (1-x)*|kernel n i x| ≤ ((n:ℝ)+1)^i :=
      (mul_le_of_le_one_left (abs_nonneg _) (sub_le_self _ hx.1)).trans (ih i)
    have hu := shifted i (((n+1:ℕ):ℝ)+1)
    rw [add_sub_cancel_right,Nat.cast_add_one] at hu
    rw [Nat.cast_add_one,hu]
    refine add_le_add h ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun l _ => ?_))
    rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact mul_le_mul_of_nonneg_left (ih l) (Nat.cast_nonneg _)

theorem kRow_ae (n : ℕ) (i : Fin (n+1)) :
    ∀ᵐ x ∂μ, kRow n i x = ((n:ℝ)+1)*kernel n i.val x := by
  let c (j : Fin (n+1)) := ((n:ℝ)+1) * (n.choose j.val:ℝ) * (-1:ℝ)^(n-j.val) *
    ((j.val:ℝ)-1)^i.val
  have ha : ∀ᵐ x ∂μ, ∀ j : Fin (n+1), (c j • mon (n-j.val) : H) x = c j * x^(n-j.val) := by
    refine ae_all_iff.mpr fun j => ?_
    filter_upwards [Lp.coeFn_smul (c j) (mon (n-j.val)),mon_ae (n-j.val)] with x h h'
    rw [h,Pi.smul_apply,h',smul_eq_mul]
  filter_upwards [Lp.coeFn_finsetSum univ (fun j : Fin (n+1) => c j • mon (n-j.val)),ha]
    with x he hh
  change (∑ j, c j • mon (n-j.val) : H) x = _
  rw [he,Finset.sum_apply,kernel,sum_range,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hh j,show -x = (-1)*x by ring,mul_pow]
  unfold c
  ring

theorem kRow_norm (n : ℕ) (i : Fin (n+1)) :
    ‖kRow n i‖ ≤ ((n:ℝ)+1)*((n:ℝ)+1)^i.val := by
  have he : measureUnivNNReal μ = 1 := by simp [measureUnivNNReal,μ,Real.volume_Icc]
  have ha : ∀ᵐ x ∂μ, ‖kRow n i x‖ ≤ ((n:ℝ)+1)*((n:ℝ)+1)^i.val := by
    filter_upwards [kRow_ae n i,show ∀ᵐ x ∂μ, x ∈ Set.Icc (0:ℝ) 1 from
      ae_restrict_mem measurableSet_Icc] with x h hx
    rw [h,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1)]
    exact mul_le_mul_of_nonneg_left (kernel_bound hx n i.val) (by positivity)
  simpa [he] using Lp.norm_le_of_ae_bound (by positivity) ha

theorem perturb_bound {n : ℕ} (v : H) (i : Fin (n+1)) :
    |perturb v i| ≤ ((n:ℝ)+1)*((n:ℝ)+1)^i.val * ‖v‖ :=
  (abs_real_inner_le_norm _ _).trans
    (mul_le_mul_of_nonneg_right (kRow_norm n i) (norm_nonneg _))

end TetrationEnergy.Single.RealFixed
