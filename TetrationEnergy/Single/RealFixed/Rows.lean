import TetrationEnergy.Single.RealFixed.Balance

/-! Exact change of coordinates from the Sobolev seam matrix to the positive columns. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Matrix
variable {L : ℝ} (b : Param L) {n : ℕ}

def coord (t : ℝ) (d : Data n) (j : ℕ) : ℝ :=
  if h : j < n+1 then weight t (j+1) * (exp t)^(j+1) * d.coeff ⟨j,h⟩ else 0

def rowScale (L t : ℝ) (i : ℕ) := weight t i * t^i / ((i.factorial:ℝ)*L)

theorem coord_fin (t : ℝ) (d : Data n) (j : Fin (n+1)) :
    coord t d j.val = weight t (j.val+1) * (exp t)^(j.val+1) * d.coeff j := by
  simp [coord,j.isLt]

theorem coord_out (t : ℝ) (d : Data n) {j : ℕ} (hj : n < j) : coord t d j = 0 :=
  dif_neg (by omega)

theorem Param.scale_pos (i : ℕ) : 0 < rowScale L b.t i := by
  have := b.pos
  have := b.Lpos
  have := b.weight_pos i
  unfold rowScale
  positivity

theorem Param.scale_source (i : ℕ) :
    source b.t i = rowScale L b.t i * (-1:ℝ)^i := by
  have ht := b.pos
  have hL := b.Lpos
  unfold source mass rowScale
  rw [neg_neg,show -b.t = (-1)*b.t by ring,mul_pow]
  field_simp
  linear_combination weight b.t i * b.fixed

theorem Param.scale_col (d : Data n) (i : ℕ) (j : Fin (n+1)) :
    col b.t j.val i * coord b.t d j.val =
    rowScale L b.t i * ((j.val:ℝ)^i * d.coeff j) := by
  have ht := b.pos
  have hL := b.Lpos
  have hw := b.weight_pos (j.val+1)
  rw [coord_fin,col,mass,rowScale,exp_neg,pow_succ, mul_pow,
    show exp (b.t * (j.val:ℝ)) = exp b.t ^ j.val by rw [mul_comm,exp_nat_mul]]
  field_simp
  linear_combination weight b.t i * (j.val:ℝ)^i * d.coeff j * b.fixed

theorem Param.scale_diag (d : Data n) (i : ℕ) (hi : i < n+1) :
    unitRow (coord b.t d) i = rowScale L b.t i *
      ((if i = 0 then L else 0) +
       ∑ j : Fin (n+1), (if i = j.val+1 then (i.factorial:ℝ)/L^j.val else 0) *
          d.coeff j) := by
  have hL := b.Lpos
  cases i with
  | zero => simp [unitRow,rowScale,weight,hL.ne']
  | succ i =>
    let a : Fin (n+1) := ⟨i,by omega⟩
    rw [sum_eq_single a]
    · simp only [a,unitRow,coord,dif_pos (show i < n+1 by omega),
        Nat.succ_ne_zero, if_false, zero_add,if_true,rowScale]
      rw [show b.t ^ (i+1) = (L * exp b.t)^(i+1) from congrArg (·^(i+1)) b.fixed.symm,
        mul_pow,pow_succ L]
      field_simp
    · intro j _ h
      have hn : i+1 ≠ j.val+1 := by
        intro he
        apply h
        apply Fin.ext
        dsimp [a]
        omega
      rw [if_neg hn,zero_mul]
    · simp

theorem Param.rows {d : Data n} (hd : d.Fits L) (i : ℕ) (hi : i < n+1) :
    unitRow (coord b.t d) i =
      source b.t i + (∑ j ∈ range (n+1), col b.t j i * coord b.t d j) +
      rowScale L b.t i * perturb d.tail ⟨i,hi⟩ := by
  have h := congrFun hd.2 ⟨i,hi⟩
  simp only [mulVec,dotProduct,system,rhs,Pi.sub_apply, sub_mul,sum_sub_distrib] at h
  rw [b.scale_diag d i hi,b.scale_source,
    ← Fin.sum_univ_eq_sum_range (fun j => col b.t j i * coord b.t d j) (n+1)]
  simp only [b.scale_col, ← mul_sum, ← mul_add]
  exact congrArg (fun z => rowScale L b.t i * z) (by linarith only [h])

def coeffs (L t : ℝ) (n : ℕ) := coord t (polyData n L)

theorem Param.poly_rows (n : ℕ) : FitsRows b.t n (coeffs L b.t n) := by
  intro i hi
  simpa only [coeffs,polyData,perturb,inner_zero_right,mul_zero,add_zero] using
    b.rows (poly_fits n b.Lpos) i hi

theorem Param.top_coord (d : Data n) :
    |coord b.t d n| = weight b.t (n+1) * (exp b.t)^(n+1) * |d.coeff (Fin.last n)| := by
  have hw := b.weight_pos (n+1)
  change |coord b.t d (Fin.last n).val| = _
  rw [coord_fin,Fin.val_last,abs_mul,abs_of_pos (mul_pos hw (pow_pos (exp_pos _) _))]

theorem Param.lead_bound (n : ℕ) :
    ((n:ℝ)+1)^2 * (weight b.t (n+1) * (exp b.t)^(n+1) * |lead n L|) ≤ budget b.t := by
  have h := b.last_bound (b.poly_rows n)
  rw [coeffs,b.top_coord] at h
  exact h

end TetrationEnergy.Single.RealFixed
