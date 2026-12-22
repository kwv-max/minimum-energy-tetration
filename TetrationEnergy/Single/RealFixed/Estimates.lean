import TetrationEnergy.Single.RealFixed.Residual

/-! Finite estimates for all orders and all functions under the same energy cap. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

variable {L R : ℝ} (b : Param L) {n m : ℕ} {d : Data n}

def Cap (L R : ℝ) (d : Data n) : Prop :=
  d.Fits L ∧ ‖d.density‖ ≤ R * |lead n L|

theorem Cap.lower (h : Cap L R d) : |d.coeff (Fin.last n)| ≤ ‖d.density‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  change _ ≤ d.energy
  rw [Data.energy_eq h.1,sq_abs]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem Cap.poly (hL : 0 < L) (n : ℕ) : Cap L 1 (polyData n L) := by
  refine ⟨poly_fits n hL,?_⟩
  apply le_of_sq_le_sq _ (by positivity)
  change (polyData n L).energy ≤ _
  rw [Data.energy_eq (poly_fits n hL),one_mul,sq_abs]
  simp [polyData,lead]

theorem Cap.best (hL : 0 < L) (n : ℕ) : Cap L 1 (Single.best n L) :=
  ⟨best_fits n hL,by rw [one_mul]; exact competitor_bound n hL⟩

theorem Param.cap_top (hR : 0 ≤ R) (hd : Cap L R d) :
    ((n:ℝ)+1) * (scaleTop b.t n * ‖d.density‖) ≤ R * budget b.t / (n+1) := by
  have hs := b.top_pos n
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n+1)]
  calc
    _ ≤ ((n:ℝ)+1) * (scaleTop b.t n * (R * |lead n L|)) * (n+1) := by
      gcongr
      exact hd.2
    _ = R * (((n:ℝ)+1)^2 * (scaleTop b.t n * |lead n L|)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (b.lead_bound n) hR

theorem Param.cap_tail (hR : 0 ≤ R) (hd : Cap L R d) :
    ((n:ℝ)+1) * ‖d.tail‖ ≤ R * budget b.t / (n+1) :=
  (mul_le_mul_of_nonneg_left ((tail_le_density hd.1).trans
    (le_mul_of_one_le_left (norm_nonneg _) (b.one_top n))) (by positivity)).trans
      (b.cap_top hR hd)

theorem Param.cap_end (hR : 0 ≤ R) (hd : Cap L R d) :
    scaleTop b.t n * |d.coeff (Fin.last n)| ≤ R * budget b.t / (n+1) :=
  ((mul_le_mul_of_nonneg_left hd.lower (b.top_pos n).le).trans
    (le_mul_of_one_le_left (mul_nonneg (b.top_pos n).le (norm_nonneg _))
      (le_add_of_nonneg_left (Nat.cast_nonneg n)))).trans (b.cap_top hR hd)

theorem Param.coef_tail (n m : ℕ) :
    (∑ j ∈ Ico n (m+1), |coeffs L b.t m j|) ≤ budget b.t / (n+1) := by
  rw [le_div_iff₀ (by positivity : (0:ℝ) < n+1),sum_mul]
  refine le_trans (sum_le_sum (g:=fun j : ℕ => ((j:ℝ)+1)*|coeffs L b.t m j|) fun j hj => ?_) (le_trans ?_ (b.coeff_bound (b.poly_rows m)))
  · change _ ≤ ((j:ℝ)+1)*|coeffs L b.t m j|
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right
      (add_le_add_left (Nat.cast_le.mpr (mem_Ico.mp hj).1) _) (abs_nonneg _)
  · exact sum_le_sum_of_subset_of_nonneg (fun j hj => mem_range.mpr (mem_Ico.mp hj).2)
      fun j _ _ => by positivity

def cost (L t R : ℝ) := (R/L + R + 1)*budget t

theorem Param.cost_nn (hR : 0 ≤ R) : 0 ≤ cost L b.t R := by
  have := b.Lpos
  have := budget_nn b.t
  unfold cost
  positivity

theorem Param.cap_dist (hR : 0 ≤ R) (hd : Cap L R d) (hn : n ≤ m) :
    distSum (coord b.t d - coeffs L b.t m) m ≤ cost L b.t R / (n+1) := by
  have hs := b.top_pos n
  have hL := b.Lpos
  have ht := (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (tail_le_density hd.1) hs.le)
      (by positivity : (0:ℝ) ≤ n+1)).trans (b.cap_top hR hd)
  refine (b.compare_dist hd.1 hn).trans ?_
  rw [div_mul_eq_mul_div]
  refine (add_le_add (div_le_div_of_nonneg_right ht hL.le)
    (add_le_add (b.cap_end hR hd) (b.coef_tail n m))).trans_eq ?_
  unfold cost
  ring

theorem Param.cap_coeff (hR : 0 ≤ R) (hd : Cap L R d) (hn : n ≤ m) (j : ℕ) :
    |coord b.t d j - coeffs L b.t m j| ≤
      ((j:ℝ)+2)^2 * (cost L b.t R / (n+1)) := by
  by_cases hj : j < m+1
  · have hv : toll j * |coord b.t d j - coeffs L b.t m j| ≤ cost L b.t R / (n+1) :=
      (single_le_sum (f:=fun j => toll j * |(coord b.t d - coeffs L b.t m) j|)
        (fun i _ => mul_nonneg (toll_pos i).le (abs_nonneg _)) (mem_range.mpr hj)).trans
        (b.cap_dist hR hd hn)
    rw [toll,one_div,inv_mul_le_iff₀ (by positivity)] at hv
    exact hv
  · rw [coord_out _ _ (show n < j by omega),coeffs,coord_out _ _ (show m < j by omega),
      sub_self,abs_zero]
    have := b.cost_nn hR
    positivity

end TetrationEnergy.Single.RealFixed
