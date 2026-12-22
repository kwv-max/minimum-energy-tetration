import TetrationEnergy.SmoothJets

/-! 한 매끄러운 함수로 모든 유한 차수의 접합을 만족시킨다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Filter Topology
open scoped ContDiff

def witness (L x : ℝ) := 1 + (L*x-1)*Real.smoothTransition (3*x-1)

theorem witness_smooth (L : ℝ) : ContDiff ℝ ∞ (witness L) := by
  unfold witness
  exact contDiff_const.add (((contDiff_const.mul contDiff_id).sub contDiff_const).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)))

theorem left_germ (L : ℝ) : witness L =ᶠ[𝓝 0] (fun _ => 1) := by
  filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)] with x hx
  simp [witness,Real.smoothTransition.zero_of_nonpos (by linarith : 3*x-1 ≤ 0)]

theorem right_germ (L : ℝ) : witness L =ᶠ[𝓝 1] (fun x => L*x) := by
  filter_upwards [lt_mem_nhds (by norm_num : (2:ℝ)/3 < 1)] with x hx
  unfold witness
  rw [Real.smoothTransition.one_of_one_le (by linarith : 1 ≤ 3*x-1)]
  ring

theorem exact_germ (L : ℝ) : (fun x => witness L (Real.exp (L*x))) =ᶠ[𝓝 0]
    (fun x => L * Real.exp (L*x) * witness L x) := by
  have ht : Tendsto (fun x => Real.exp (L*x)) (𝓝 0) (𝓝 1) := by
    simpa using (show Continuous (fun x => Real.exp (L*x)) by fun_prop).tendsto 0
  filter_upwards [ht.eventually (right_germ L), left_germ L] with x hx h
  rw [h,mul_one]
  exact hx

theorem jet_zero (L : ℝ) (i : ℕ) : iteratedDeriv (i+1) (witness L) 0 = 0 := by
  rw [(left_germ L).iteratedDeriv_eq, iteratedDeriv_const]
  simp

theorem jet_one (L : ℝ) (i : ℕ) :
    iteratedDeriv (i+1) (witness L) 1 = if i = 0 then L else 0 := by
  have he : deriv (fun x : ℝ => L*x) = (fun _ => L) := by
    funext x
    simp
  rw [(right_germ L).iteratedDeriv_eq, iteratedDeriv_succ', he, iteratedDeriv_const]

private theorem exponential_jet (L : ℝ) (n : ℕ) (hn : 0 < n) :
    iteratedDeriv n (fun x : ℝ => (Real.exp (L*x)-1)^((0:ℕ)+1)) 0 = L^n := by
  simp only [Nat.zero_add, pow_one]
  have he : iteratedDeriv n (fun x : ℝ => Real.exp (L*x)-1) =
      iteratedDeriv n (fun x : ℝ => Real.exp (L*x)) := by
    cases n with
    | zero => omega
    | succ n => rw [iteratedDeriv_succ',deriv_sub_const_fun,← iteratedDeriv_succ']
  rw [he,iteratedDeriv_exp_const_mul]
  simp

theorem admissible_witness (L : ℝ) {k : ℕ} (hk : 2 ≤ k) :
    smoothJets k (witness_smooth L) ∈ Admissible k L := by
  refine ⟨smooth_weak _ _, ?_, ?_, ?_⟩
  · rw [smooth_mean _ (by omega : 0 < k), iteratedDeriv_zero,
        (right_germ L).eq_of_nhds, (left_germ L).eq_of_nhds, mul_one]
  · rw [smooth_mean _ (by omega : 1 < k),jet_zero L 0,jet_one L 0]
    simp
  intro n hn hnk
  rw [jetRow,sum_apply,Finset.sum_eq_single_of_mem 0
    (Finset.mem_range.mpr (by omega : 0 < n))]
  · simp only [sub_apply,smul_apply,smul_eq_mul]
    rw [smooth_left _ (by omega : 0+1 < k),smooth_right _ (by omega : 0+1 < k),
        jet_zero,jet_one,exponential_jet L n (by omega)]
    simp [pow_succ]
  · intro i hi hne
    have hi' := Finset.mem_range.mp hi
    simp only [sub_apply,smul_apply,smul_eq_mul]
    rw [smooth_left _ (by omega : i+1 < k),smooth_right _ (by omega : i+1 < k),
        jet_zero,jet_one,if_neg hne]
    ring

/-- 모든 k≥3에서 실수 미분 튜플 모형의 최소 스케일이 달성되고 그때의 튜플은 유일하다. -/
theorem real_minimum (L : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    ∃ (r : ℝ) (u : Space k), Fits L r u ∧
      (∀ (s : ℝ) (v : Space k), Fits L s v → r ≤ s) ∧
      ∀ v : Space k, Fits L r v → u = v :=
  unique_minimum hk ⟨_,admissible_witness L (by omega)⟩

end TetrationEnergy.Jets
