import TetrationEnergy.Single.Signs
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Positivity

noncomputable section
namespace TetrationEnergy.Single
open Polynomial Matrix

variable {n : ℕ}
abbrev Vec (n : ℕ) := Fin (n+1) → ℝ
def system (n : ℕ) (L : ℝ) : Matrix (Fin (n+1)) (Fin (n+1)) ℝ :=
  fun i j => (j.val : ℝ)^i.val -
    if i.val = j.val+1 then (i.val.factorial : ℝ) / L^j.val else 0

def dualPoly (v : Vec n) : ℝ[X] :=
  ∑ i : Fin (n+1), monomial i.val (v i)

theorem dual_coeff (v : Vec n) (i : Fin (n+1)) :
    (dualPoly v).coeff i.val = v i := by
  simp only [dualPoly, finsetSum_coeff, coeff_monomial, Fin.val_inj]
  simp

private theorem dual_bound (v : Vec n) : (dualPoly v).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  rw [dualPoly, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro j _
  rw [coeff_monomial, if_neg (by omega)]

private theorem dual_row {L : ℝ} {v : Vec n} (h : (system n L)ᵀ *ᵥ v = 0)
    (j : Fin (n+1)) :
    (dualPoly v).eval (j.val : ℝ) =
      ∑ i : Fin (n+1), if i.val = j.val + 1 then
        ((i.val.factorial : ℝ) / L^j.val) * v i else 0 := by
  have e := congrFun h j
  simp only [mulVec, dotProduct, transpose_apply, system, sub_mul, ite_mul, zero_mul,
    Finset.sum_sub_distrib, Pi.zero_apply, sub_eq_zero] at e
  rw [← e, dualPoly, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_monomial, mul_comm]

theorem dual_kernel {L : ℝ} (hL : 0 < L) {v : Vec n}
    (h : (system n L)ᵀ *ᵥ v = 0) : v = 0 := by
  have hn := dual_bound v
  have hz : (dualPoly v).eval (n : ℝ) = 0 := by
    change (dualPoly v).eval ((Fin.last n).val : ℝ) = 0
    rw [dual_row h (Fin.last n)]
    exact Finset.sum_eq_zero fun i _ => if_neg (by simp only [Fin.val_last]; omega)
  have hp : dualPoly v = 0 := by
    apply no_extra_root (dualPoly v) (fun i => ((i-1 : ℕ) : ℝ)) _ _ _ _ hz
    · intro i j hij
      exact Nat.cast_le.mpr (Nat.sub_le_sub_right hij 1)
    · intro i
      exact Nat.cast_nonneg _
    · intro i hi
      cases i with
      | zero => simp [coeff_zero_eq_eval_zero]
      | succ r =>
        have hi' := hi.trans hn
        let j : Fin (n+1) := ⟨r,by omega⟩
        let l : Fin (n+1) := ⟨r+1,by omega⟩
        change SignType.sign ((dualPoly v).eval (j.val : ℝ)) =
          SignType.sign ((dualPoly v).coeff l.val)
        rw [dual_row h j, dual_coeff, Finset.sum_eq_single l]
        · rw [if_pos (show l.val = j.val+1 from rfl), sign_mul,
            sign_eq_one_iff.mpr (by positivity : 0 < (l.val.factorial : ℝ) / L^j.val), one_mul]
        · intro i _ hne
          exact if_neg (fun he => hne (Fin.ext he))
        · simp
    · exact Nat.cast_le.mpr (by omega)
  funext i
  rw [← dual_coeff v i,hp]
  simp

/-- The row-scaled seam matrix is invertible at every order n+1. -/
theorem system_unit (n : ℕ) {L : ℝ} (hL : 0 < L) : IsUnit (system n L) := by
  apply (Matrix.isUnit_transpose _).mp
  apply Matrix.mulVec_injective_iff_isUnit.mp
  intro u v huv
  exact sub_eq_zero.mp (dual_kernel hL (by rw [mulVec_sub,huv,sub_self]))

theorem solve_unique (n : ℕ) {L : ℝ} (hL : 0 < L) (b : Vec n) :
    ∃! v, system n L *ᵥ v = b := by
  refine ⟨(system n L)⁻¹ *ᵥ b, ?_, ?_⟩
  · dsimp only
    rw [mulVec_mulVec, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (system_unit n hL)), one_mulVec]
  · intro y hy
    rw [← hy, mulVec_mulVec, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (system_unit n hL)),
      one_mulVec]

end TetrationEnergy.Single
