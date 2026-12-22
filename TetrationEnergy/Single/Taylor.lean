import TetrationEnergy.Single.Seam


noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set
open scoped RealInnerProductSpace
variable {n : ℕ} {L x : ℝ}

def cut (n : ℕ) (x t : ℝ) := (Icc 0 x).indicator (fun u => (x-u)^n) t

theorem cut_bound (n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) (t : ℝ) : ‖cut n x t‖ ≤ 1 := by
  unfold cut
  by_cases h : t ∈ Icc 0 x
  · rw [indicator_of_mem h,Real.norm_eq_abs,abs_pow,abs_of_nonneg (sub_nonneg.mpr h.2)]
    exact pow_le_one₀ (sub_nonneg.mpr h.2) (by linarith [h.1,hx.2])
  · simp [indicator_of_notMem h]

theorem cut_mem (n : ℕ) (hx : x ∈ Icc (0:ℝ) 1) : MemLp (cut n x) 2 μ := by
  have hm : Measurable (cut n x) :=
    (show Measurable (fun t : ℝ => (x-t)^n) by fun_prop).indicator measurableSet_Icc
  exact MemLp.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall (cut_bound n hx))

def integralPart (n : ℕ) (v : H) (x : ℝ) : ℝ :=
  ∫ t in (0:ℝ)..x, (x-t)^n * v t

theorem integralPart_eq (n : ℕ) (v : H) (hx : x ∈ Icc (0:ℝ) 1) :
    integralPart n v x = ⟪(cut_mem n hx).toLp _,v⟫ := by
  rw [integralPart,intervalIntegral.integral_of_le hx.1, ← integral_Icc_eq_integral_Ioc,
    L2.inner_def]
  have h : μ.restrict (Icc (0:ℝ) x) = volume.restrict (Icc 0 x) := by
    rw [μ, Measure.restrict_restrict_of_subset (Icc_subset_Icc_right hx.2)]
  rw [← h, ← integral_indicator measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards [(cut_mem n hx).coeFn_toLp] with t ht
  rw [Real.inner_apply, ht, cut, indicator_mul_left]

theorem abs_integralPart_le (n : ℕ) (v : H) (hx : x ∈ Icc (0:ℝ) 1) :
    |integralPart n v x| ≤ ‖v‖ := by
  have he : measureUnivNNReal μ = 1 := by simp [measureUnivNNReal, μ, Real.volume_Icc]
  have hb : ‖(cut_mem n hx).toLp _‖ ≤ 1 := by
    have ha : ∀ᵐ t ∂μ, ‖(cut_mem n hx).toLp _ t‖ ≤ 1 := by
      filter_upwards [(cut_mem n hx).coeFn_toLp] with t ht
      rw [ht]
      exact cut_bound n hx t
    simpa [he] using Lp.norm_le_of_ae_bound zero_le_one ha
  rw [integralPart_eq n v hx]
  exact (abs_real_inner_le_norm _ _).trans (mul_le_of_le_one_left (norm_nonneg v) hb)

theorem tail_le_density {d : Data n} (hd : d.Fits L) : ‖d.tail‖ ≤ ‖d.density‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change _ ≤ d.energy
  rw [Data.energy_eq hd]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem remainder_le (d : Data n) (hx : x ∈ Icc (0:ℝ) 1) :
    |d.value x - d.left x| ≤ ((n:ℝ)+1)*‖d.tail‖ := by
  rw [Data.value,add_sub_cancel_left,Data.rem,abs_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ n+1)]
  exact mul_le_mul_of_nonneg_left (abs_integralPart_le n d.tail hx) (by positivity)

theorem best_remainder (n : ℕ) (hL : 0 < L) (hx : x ∈ Icc (0:ℝ) 1) :
    |(best n L).value x - (best n L).left x| ≤ ((n:ℝ)+1)*|lead n L| :=
  (remainder_le _ hx).trans (mul_le_mul_of_nonneg_left
    ((tail_le_density (best_fits n hL)).trans (competitor_bound n hL)) (by positivity))

open Polynomial

theorem integralPart_mon (n j : ℕ) (hx : x ∈ Icc (0:ℝ) 1) :
    integralPart n (mon j) x = (∫ t in (0:ℝ)..1, (1-t)^n*t^j)*x^(n+j+1) := by
  have h : integralPart n (mon j) x = ∫ t in (0:ℝ)..x, (x-t)^n*t^j := by
    rw [integralPart, intervalIntegral.integral_of_le hx.1,intervalIntegral.integral_of_le hx.1,
      ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2) (mon_ae j)] with t ht
    rw [ht]
  rw [h]
  by_cases hz : x = 0
  · simp [hz]
  have he := intervalIntegral.integral_comp_mul_left (a := (0:ℝ)) (b := 1)
    (fun t => (x-t)^n*t^j) hz
  rw [mul_zero,mul_one,smul_eq_mul, ← div_eq_inv_mul,eq_div_iff hz] at he
  rw [← he, pow_succ, pow_add, ← mul_assoc, mul_comm _ (x^n*x^j), ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show x - x*t = x*(1-t) by ring,mul_pow,mul_pow]
  ring

theorem integralPart_poly {v : H} (hv : v ∈ powers n) :
    ∃ p : ℝ[X], p.natDegree ≤ 2*n+1 ∧
      ∀ x ∈ Icc (0:ℝ) 1, integralPart n v x = p.eval x := by
  induction hv using Submodule.span_induction with
  | mem v h =>
    obtain ⟨j,hj,rfl⟩ := h
    change j ≤ n at hj
    refine ⟨C (∫ t in (0:ℝ)..1, (1-t)^n*t^j)*X^(n+j+1),?_,?_⟩
    · exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
    · intro x hx
      simp [integralPart_mon n j hx]
  | zero =>
    exact ⟨0,by simp,fun x hx => by simp [integralPart_eq n _ hx]⟩
  | add a b _ _ ha hb =>
    obtain ⟨p,hp,ep⟩ := ha
    obtain ⟨q,hq,eq⟩ := hb
    refine ⟨p+q,natDegree_add_le _ _ |>.trans (max_le hp hq),?_⟩
    intro x hx
    rw [eval_add, ← ep x hx, ← eq x hx]
    simp only [integralPart_eq n _ hx,inner_add_right]
  | smul a v _ hv =>
    obtain ⟨p,hp,ep⟩ := hv
    refine ⟨C a*p,(natDegree_C_mul_le _ _).trans hp,?_⟩
    intro x hx
    rw [eval_mul,eval_C, ← ep x hx]
    simp only [integralPart_eq n _ hx,real_inner_smul_right]

theorem best_degree (n : ℕ) (L : ℝ) :
    ∃ p : ℝ[X], p.natDegree ≤ 2*n+1 ∧
      ∀ x ∈ Icc (0:ℝ) 1, (best n L).value x = p.eval x := by
  let d := best n L
  have hv : d.tail ∈ powers n := by
    have ht := (powers n).sub_mem (best_polynomial n L)
      ((powers n).smul_mem (d.coeff (Fin.last n)) (mon_mem (Nat.zero_le n)))
    change d.density - _ ∈ _ at ht
    simpa only [Data.density,add_sub_cancel_left] using ht
  obtain ⟨p,hp,ep⟩ := integralPart_poly hv
  refine ⟨1 + (∑ j : Fin (n+1), C (d.coeff j)*X^(j.val+1)) + C ((n:ℝ)+1)*p,?_,?_⟩
  · refine (natDegree_add_le _ _).trans (max_le ?_ ((natDegree_C_mul_le _ _).trans hp))
    refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
    apply natDegree_sum_le_of_forall_le
    intro j _
    exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)
  · intro x hx
    simp only [eval_add,eval_one,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X, ← ep x hx]
    rfl

end TetrationEnergy.Single
