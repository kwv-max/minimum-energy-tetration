import TetrationEnergy.Single.RealFixed.Balance

/-! Stability on initial rows. The unresolved columns enter only by their total mass. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

variable {L : ℝ} (b : Param L) {n m : ℕ}

def toll (j : ℕ) := 1 / ((j:ℝ)+2)^2

theorem toll_pos (j : ℕ) : 0 < toll j := by unfold toll; positivity

theorem Param.psi_drift (n j : ℕ) :
    ∑ i ∈ range n, psi (i+1) * col b.t j (i+1) ≤ psi (j+1) - toll j := by
  let a (i : ℕ) := psi (j+1) * col b.t j i +
      ((i:ℝ)*col b.t j i - ((j:ℝ)+1)*col b.t j i) * (((j:ℝ)+2)^2)⁻¹
  have h (i : ℕ) : psi i * col b.t j i ≤ a i := by
    have hu := psi_tangent i (j+1)
    rw [Nat.cast_add_one,add_assoc,one_add_one_eq_two] at hu
    refine (mul_le_mul_of_nonneg_right hu (b.col_nonneg _ _)).trans_eq ?_
    unfold a
    rw [div_eq_mul_inv]
    ring
  have hsum : HasSum a (psi (j+1)*1 +
      (first b.t j - ((j:ℝ)+1)*1) * (((j:ℝ)+2)^2)⁻¹) :=
    ((b.col_sum j).mul_left (psi (j+1))).add
      (((b.first_sum j).sub ((b.col_sum j).mul_left ((j:ℝ)+1))).mul_right _)
  have ht := HasSum.nonneg (fun i => (mul_nonneg (psi_nn _) (b.col_nonneg _ _)).trans
    (h (i+(n+1)))) ((hasSum_nat_add_iff' (n+1)).mpr hsum)
  have hp : (∑ i ∈ range (n+1), psi i * col b.t j i) ≤ _ :=
    (sum_le_sum (s:=range (n+1)) fun i _ => h i).trans (sub_nonneg.mp ht)
  rw [sum_range_succ', show psi 0 = 0 by simp [psi],zero_mul,add_zero] at hp
  refine hp.trans ?_
  unfold toll
  have hu := mul_le_mul_of_nonneg_right (b.first_le j)
    (by positivity : (0:ℝ) ≤ (((j:ℝ)+2)^2)⁻¹)
  rw [div_eq_mul_inv]
  linarith only [hu]

def distSum (v : ℕ → ℝ) (m : ℕ) := ∑ j ∈ range (m+1), toll j * |v j|

theorem Param.stable (hn : n ≤ m+1) (v e : ℕ → ℝ)
    (hv : ∀ i < n, v i = (∑ j ∈ range (m+1), col b.t j (i+1) * v j) + e i) :
    distSum v m ≤ (∑ i ∈ range n, |e i|) + ∑ i ∈ Ico n (m+1), |v i| := by
  have ha : (∑ i ∈ range n, psi (i+1) * |v i|) ≤
      (∑ i ∈ range n, ∑ j ∈ range (m+1), (psi (i+1) * col b.t j (i+1)) * |v j|) +
        ∑ i ∈ range n, |e i| := by
    rw [← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have h₁ := (congrArg abs (hv i (mem_range.mp hi))).le.trans (abs_add_le _ _)
    have h₂ := h₁.trans (add_le_add_left (abs_sum_le_sum_abs _ _) _)
    simp only [abs_mul,abs_of_nonneg (b.col_nonneg _ _)] at h₂
    simp only [mul_assoc,← mul_sum]
    refine (mul_le_mul_of_nonneg_left h₂ (psi_nn _)).trans ?_
    rw [mul_add]
    exact add_le_add le_rfl (mul_le_of_le_one_left (abs_nonneg _) (psi_le _))
  rw [sum_comm (s:=range n) (t:=range (m+1))] at ha
  have hb : (∑ j ∈ range (m+1), ∑ i ∈ range n, (psi (i+1) * col b.t j (i+1)) * |v j|)
      ≤ ∑ j ∈ range (m+1), (psi (j+1)-toll j) * |v j| := by
    refine sum_le_sum fun j _ => ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (b.psi_drift n j) (abs_nonneg _)
  simp only [sub_mul,sum_sub_distrib] at hb
  have hc : (∑ j ∈ Ico n (m+1), psi (j+1)*|v j|) ≤ ∑ j ∈ Ico n (m+1), |v j| :=
    sum_le_sum fun j _ => mul_le_of_le_one_left (abs_nonneg _) (psi_le _)
  have he := sum_range_add_sum_Ico (fun j => psi (j+1)*|v j|) hn
  unfold distSum
  linarith only [ha,hb,hc,he]

end TetrationEnergy.Single.RealFixed
