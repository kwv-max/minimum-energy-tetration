import TetrationEnergy.Single.Energy
import TetrationEnergy.EndpointJets

/-! The matrix rows equal the actual exponential seam derivatives.
    The right polynomial is obtained by integrating the L² tail up to 1. -/
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Matrix
open scoped RealInnerProductSpace
variable {n : ℕ} {L : ℝ}

def Data.left (d : Data n) (x : ℝ) : ℝ :=
  1 + ∑ j : Fin (n+1), d.coeff j * x^(j.val+1)

def Data.rem (d : Data n) (z u : ℝ) : ℝ :=
  ((n:ℝ)+1) * ∫ t in (0:ℝ)..u, (z-t)^n * d.tail t

def Data.right (d : Data n) (x : ℝ) := d.left x + d.rem x 1

def Data.value (d : Data n) (x : ℝ) := d.left x + d.rem x x

def Data.seam (d : Data n) (L u : ℝ) :=
  Real.exp (-u) * d.right (Real.exp u) - L * d.left (u/L)

def moment (v : H) (j : Fin (n+1)) : ℝ :=
  ((n:ℝ)+1) * (n.choose j.val : ℝ) * (-1:ℝ)^(n-j.val) * ⟪mon (n-j.val),v⟫

theorem mono_pair (v : H) (m : ℕ) :
    ⟪mon m,v⟫ = ∫ t in (0:ℝ)..1, t^m * v t := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [mon_ae m] with t ht
  rw [Real.inner_apply,ht,mul_comm]

theorem moment_sum (d : Data n) (z : ℝ) :
    d.rem z 1 = ∑ j : Fin (n+1), moment d.tail j * z^j.val := by
  let f := fun j : Fin (n+1) => fun t : ℝ =>
    (((n:ℝ)+1) * (n.choose j.val : ℝ) * (-1:ℝ)^(n-j.val) * z^j.val) *
      (t^(n-j.val) * d.tail t)
  have hi (j : Fin (n+1)) (_ : j ∈ Finset.univ) : IntervalIntegrable (f j) volume 0 1 := by
    apply IntervalIntegrable.const_mul
    apply IntervalIntegrable.continuousOn_mul _ (by fun_prop)
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
      ((Lp.memLp d.tail).integrable (by norm_num))
  calc
    _ = ∫ t in (0:ℝ)..1, ∑ j : Fin (n+1), f j t := by
      rw [Data.rem, ← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_congr
      intro t _
      dsimp only
      rw [sub_eq_add_neg,add_pow,Finset.sum_range,Finset.sum_mul,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, neg_eq_neg_one_mul t, mul_pow]
      ring
    _ = _ := by
      rw [intervalIntegral.integral_finsetSum hi]
      apply Finset.sum_congr rfl
      intro j _
      unfold f moment
      rw [intervalIntegral.integral_const_mul,mono_pair]
      ring

private def block (a b L : ℝ) (j : ℕ) (u : ℝ) :=
  a * Real.exp ((j:ℝ)*u) - a / L^j * u^(j+1) + b * Real.exp (((j:ℝ)-1)*u)

private theorem blocks (d : Data n) (hL : 0 < L) : d.seam L = fun u =>
    Real.exp ((-1:ℝ)*u) - L + ∑ j : Fin (n+1), block (d.coeff j) (moment d.tail j) L j.val u := by
  funext u
  rw [Data.seam, Data.right, moment_sum, Data.left,Data.left, mul_add, mul_add, mul_add,
    mul_one,mul_one,neg_one_mul]
  simp only [Finset.mul_sum, block, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have h1 (j : Fin (n+1)) : Real.exp (-u) * (d.coeff j * Real.exp u^(j.val+1)) =
      d.coeff j * Real.exp (j.val*u) := by
    rw [Real.exp_nat_mul,pow_succ,Real.exp_neg]
    field_simp
  have h2 (j : Fin (n+1)) : L * (d.coeff j * (u/L)^(j.val+1)) =
      d.coeff j / L^j.val * u^(j.val+1) := by
    rw [div_pow,pow_succ L]
    field_simp
  have h3 (j : Fin (n+1)) : Real.exp (-u) * (moment d.tail j * Real.exp u^j.val) =
      moment d.tail j * Real.exp ((j.val-1:ℝ)*u) := by
    rw [sub_mul,one_mul,sub_eq_add_neg,Real.exp_add,Real.exp_nat_mul]
    ring
  simp_rw [h1,h2,h3]
  ring


private theorem deriv_block (d : Data n) (L : ℝ) (i j : Fin (n+1)) :
    iteratedDeriv i.val (block (d.coeff j) (moment d.tail j) L j.val) 0 =
      system n L i j * d.coeff j +
      (((n:ℝ)+1) * (n.choose j.val : ℝ) * (-1:ℝ)^(n-j.val) *
        ((j.val : ℝ)-1)^i.val) * ⟪mon (n-j.val),d.tail⟫ := by
  unfold block
  rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_sub (by fun_prop) (by fun_prop)]
  simp only [iteratedDeriv_const_mul_field, iteratedDeriv_exp_const_mul,
    iteratedDeriv_fun_pow_zero, mul_zero, Real.exp_zero, mul_one,system,moment]
  by_cases h : i.val = j.val+1
  · rw [if_pos h,if_pos h,h]
    ring
  · rw [if_neg h,if_neg h,Nat.cast_zero]
    ring

theorem derivative_row (hL : 0 < L) (d : Data n) (i : Fin (n+1)) :
    iteratedDeriv i.val (d.seam L) 0 =
      (system n L *ᵥ d.coeff) i - (rhs n L - perturb (n := n) d.tail : Vec n) i := by
  rw [blocks d hL,iteratedDeriv_fun_add (by fun_prop) (by unfold block; fun_prop),
    iteratedDeriv_fun_sub (by fun_prop) (by fun_prop),
    iteratedDeriv_fun_sum (fun j _ => by unfold block; fun_prop)]
  simp only [iteratedDeriv_exp_const_mul, iteratedDeriv_const, mul_zero, Real.exp_zero,
    mul_one,deriv_block, Finset.sum_add_distrib,mulVec,dotProduct,Pi.sub_apply,rhs,
    perturb,kRow,sum_inner,real_inner_smul_left]
  ring

def Data.Glued (d : Data n) (L : ℝ) : Prop :=
  ⟪mon 0,d.tail⟫ = 0 ∧ ∀ i : ℕ, i ≤ n → iteratedDeriv i (d.seam L) 0 = 0

theorem glued_iff (hL : 0 < L) (d : Data n) : d.Glued L ↔ d.Fits L := by
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · intro h
    funext i
    exact sub_eq_zero.mp ((derivative_row hL d i).symm.trans (h _ (by omega)))
  · intro h i hi
    exact (derivative_row hL d ⟨i,by omega⟩).trans (by rw [h,sub_self])

theorem value_zero (d : Data n) : d.value 0 = 1 := by
  simp [Data.value,Data.left,Data.rem]

theorem value_one {d : Data n} (h : d.Glued L) : d.value 1 = L := by
  have he := h.2 0 (Nat.zero_le _)
  simp only [iteratedDeriv_zero,Data.seam,neg_zero,Real.exp_zero,one_mul,zero_div] at he
  have hz : d.left 0 = 1 := by simp [Data.left]
  rw [hz,mul_one] at he
  exact sub_eq_zero.mp he

theorem single_minimum (n : ℕ) (hL : 0 < L) :
    ∃! d : Data n, d.Glued L ∧ ∀ u : Data n, u.Glued L → d.energy ≤ u.energy := by
  simp_rw [glued_iff hL]
  exact unique_minimum n hL

end TetrationEnergy.Single
