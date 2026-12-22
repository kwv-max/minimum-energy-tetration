import TetrationEnergy.Single.RealFixed.Series

/-! Generating functions for the finite rows and for the full positive columns. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

variable {L : ℝ} (b : Param L) {n : ℕ}

def Param.F (x : ℝ) := exp (b.t * (x-1))

theorem Param.F_pos (x : ℝ) : 0 < b.F x := exp_pos _

theorem Param.F_mem {x : ℝ} (hx : x < 1) : b.F x ∈ Set.Ico (0:ℝ) 1 :=
  ⟨(b.F_pos x).le,exp_lt_one_iff.mpr (mul_neg_of_pos_of_neg b.pos (sub_neg.mpr hx))⟩

theorem mass_eval (x z : ℝ) :
    HasSum (fun i => mass x i * z^i) (exp (x*(z-1))) := by
  have he : exp (x*(z-1)) = exp (-x)*exp (x*z) := by rw [← exp_add]; congr 1; ring
  rw [he]
  refine ((exp_series (x*z)).mul_left (exp (-x))).congr_fun fun i => ?_
  rw [mass,mul_pow]
  ring

theorem Param.source_eval (z : ℝ) :
    HasSum (fun i => source b.t i / weight b.t i * z^i) (1 / (b.t * b.F z)) := by
  have h := (mass_eval (-b.t) z).div_const b.t
  rw [neg_mul,exp_neg,← one_div,div_div, mul_comm (exp _) b.t] at h
  refine h.congr_fun fun i => ?_
  have hw := b.weight_pos i
  unfold source
  field_simp

theorem Param.col_eval (j : ℕ) (x z : ℝ) :
    HasSum (fun i => (col b.t j i * x) / weight b.t i * z^i)
      ((x / weight b.t (j+1) * (b.F z)^(j+1)) / (b.t*b.F z)) := by
  have hp := b.F_pos z
  have h := ((mass_eval (b.t*j) z).mul_right x).div_const (b.t * weight b.t (j+1))
  rw [show exp (b.t*j*(z-1)) = b.F z ^ j by
    rw [Param.F,← exp_nat_mul]; congr 1; ring] at h
  have hw := b.weight_pos (j+1)
  have ht := b.pos
  rw [show x / weight b.t (j+1) * b.F z ^ (j+1) / (b.t*b.F z) =
    b.F z ^ j * x / (b.t * weight b.t (j+1)) by rw [pow_succ]; field_simp]
  refine h.congr_fun fun i => ?_
  have hi := b.weight_pos i
  rw [col]
  field_simp

def feed (t : ℝ) (n : ℕ) (v : ℕ → ℝ) (i : ℕ) :=
  source t i + ∑ j ∈ range (n+1), col t j i * v j

theorem Param.feed_eval (d : Data n) (z : ℝ) :
    HasSum (fun i => feed b.t n (coord b.t d) i / weight b.t i * z^i)
      (d.left (exp b.t * b.F z) / (b.t*b.F z)) := by
  have h := (b.source_eval z).add
    (hasSum_sum (s:=range (n+1)) fun j _ => b.col_eval j (coord b.t d j) z)
  have he : (∑ j ∈ range (n+1), coord b.t d j / weight b.t (j+1) * (b.F z)^(j+1)) =
      d.left (exp b.t * b.F z) - 1 := by
    refine HasSum.unique (hasSum_sum_of_ne_finset_zero ?_) (b.poly_sum d (b.F z))
    intro j hj
    simp [coord_out b.t d (show n < j from Nat.le_of_not_lt (mt mem_range.mpr hj))]
  rw [← sum_div,he,← add_div,add_sub_cancel] at h
  refine h.congr_fun fun i => ?_
  simp only [feed, add_div,sum_div,add_mul,sum_mul]

theorem Param.unit_eval (d : Data n) (z : ℝ) :
    HasSum (fun i => unitRow (coord b.t d) i / weight b.t i * z^i)
      (d.left (exp b.t * z)) := by
  rw [← hasSum_nat_add_iff' 1]
  simpa [unitRow,weight] using b.poly_sum d z

end TetrationEnergy.Single.RealFixed
