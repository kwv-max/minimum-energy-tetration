import TetrationEnergy.Single.RealFixed.Rows
import TetrationEnergy.Single.RealFixed.Peano
import TetrationEnergy.Single.RealFixed.Stability

/-! Control the effect of the L² tail on every scaled seam equation. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

variable {L : ℝ} (b : Param L) {n m : ℕ}

def scaleTop (t : ℝ) (n : ℕ) := weight t (n+1) * exp t ^ (n+1)

theorem Param.one_top (n : ℕ) : 1 ≤ scaleTop b.t n :=
  one_le_mul_of_one_le_of_one_le (b.weight_one _)
    (one_le_pow₀ (one_le_exp_iff.mpr b.pos.le))

theorem Param.top_pos (n : ℕ) : 0 < scaleTop b.t n := zero_lt_one.trans_le (b.one_top n)

def err (L t : ℝ) (d : Data n) (i : ℕ) : ℝ :=
  if hi : i < n+1 then rowScale L t i * perturb d.tail ⟨i,hi⟩ else 0

theorem Param.err_sum (d : Data n) :
    ∑ i ∈ range n, |err L b.t d (i+1)| ≤
      ((n:ℝ)+1) / L * (scaleTop b.t n * ‖d.tail‖) := by
  let r := ((n:ℝ)+1) * b.t
  let c := ((n:ℝ)+1) / L * weight b.t (n+1) * ‖d.tail‖
  have ht := b.pos
  have hL := b.Lpos
  have hw := b.weight_pos (n+1)
  have hc : 0 ≤ c := by unfold c; positivity
  have hr : 0 < r := by unfold r; positivity
  have h := (exp_series r).mul_left c
  have hu := h.summable.sum_le_tsum (range (n+1)) (fun i _ => by positivity)
  rw [h.tsum_eq] at hu
  have he : c * exp r = ((n:ℝ)+1) / L * (scaleTop b.t n * ‖d.tail‖) := by
    unfold scaleTop c r
    rw [← Nat.cast_add_one,exp_nat_mul]
    ring
  refine le_trans ?_ (hu.trans_eq he)
  rw [sum_range_succ']
  refine le_add_of_le_of_nonneg (sum_le_sum fun i hi => ?_) (by positivity)
  have hii : i+1 < n+1 := Nat.succ_lt_succ (mem_range.mp hi)
  rw [err,dif_pos hii,abs_mul,abs_of_pos (b.scale_pos _)]
  refine (mul_le_mul_of_nonneg_left (perturb_bound d.tail ⟨i+1,hii⟩)
    (b.scale_pos _).le).trans ?_
  let v := ((n:ℝ)+1) / L * ‖d.tail‖ * (r^(i+1) / ((i+1).factorial:ℝ))
  calc
    _ = weight b.t (i+1) * v := by
      simp only [rowScale,v,r,mul_pow]
      ring
    _ ≤ weight b.t (n+1) * v :=
      mul_le_mul_of_nonneg_right (b.weight_mono hii.le) (by unfold v; positivity)
    _ = _ := by unfold v c; ring

theorem param_pad (t : ℝ) (d : Data n) (hn : n ≤ m) (r : ℕ → ℝ) :
    (∑ j ∈ range (m+1), r j * coord t d j) =
    ∑ j ∈ range (n+1), r j * coord t d j := by
  rw [← sum_range_add_sum_Ico _ (Nat.succ_le_succ hn)]
  rw [sum_eq_zero (s:=Ico (n+1) (m+1)) (fun j hj => by
    rw [coord_out _ _ (mem_Ico.mp hj).1,mul_zero]), add_zero]

theorem Param.compare_dist {d : Data n} (hd : d.Fits L) (hn : n ≤ m) :
    distSum (coord b.t d - coeffs L b.t m) m ≤
    ((n:ℝ)+1) / L * (scaleTop b.t n * ‖d.tail‖) +
      (scaleTop b.t n * |d.coeff (Fin.last n)| +
        ∑ j ∈ Ico n (m+1), |coeffs L b.t m j|) := by
  let v := coord b.t d - coeffs L b.t m
  have hv : ∀ i < n, v i = (∑ j ∈ range (m+1), col b.t j (i+1) * v j) +
      err L b.t d (i+1) := by
    intro i hi
    have hi' := Nat.succ_lt_succ hi
    have ht := b.rows hd (i+1) hi'
    have hu := b.poly_rows m (i+1) (Nat.succ_lt_succ (hi.trans_le hn))
    simp only [unitRow] at ht hu
    simp only [v,Pi.sub_apply,err,dif_pos hi',mul_sub,sum_sub_distrib]
    rw [param_pad b.t d hn (fun j => col b.t j (i+1))]
    linarith only [hu,ht]
  refine (b.stable (Nat.le_succ_of_le hn) v (fun i => err L b.t d (i+1)) hv).trans
    (add_le_add (b.err_sum d) ?_)
  have ht : (∑ j ∈ Ico n (m+1), |coord b.t d j|) =
      scaleTop b.t n * |d.coeff (Fin.last n)| := by
    rw [sum_eq_single n,b.top_coord]
    · rfl
    · intro j hj hjn
      have := (mem_Ico.mp hj).1
      rw [coord_out _ _ (show n < j by omega),abs_zero]
    · simp [hn]
  rw [← ht,← sum_add_distrib]
  exact sum_le_sum fun j _ => abs_sub _ _

end TetrationEnergy.Single.RealFixed
