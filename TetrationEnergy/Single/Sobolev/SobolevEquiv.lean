import TetrationEnergy.Single.Sobolev.SobolevSpace
import TetrationEnergy.Single.Primal

/-! Coordinates on the normalized Sobolev space. Given the jets at zero and
the top derivative we integrate successively. Conversely, the weak equations
force each integration constant to be the corresponding endpoint trace. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace
variable {n i : ℕ}

/-- The coefficients of the left Taylor polynomial and the rescaled top derivative. -/
def Sobolev.toPrimal (u : Sobolev n) : Primal n :=
  ⟨fun j => u.jet (j.val+1) 0 / ((j.val+1).factorial : ℝ),
   ((n+1).factorial : ℝ)⁻¹ • u.row n⟩

namespace Primal

private def initial (u : Primal n) (i : ℕ) : ℝ :=
  if h : i < n then ((i+1).factorial : ℝ) * u.jet ⟨i,h⟩ else 0

private def chain (u : Primal n) : ℕ → H
  | 0 => ((n+1).factorial : ℝ) • u.p
  | m+1 => Sobolev.integrated (u.initial (n-(m+1))) (chain u m)

private def rows (u : Primal n) : Space (n+1) :=
  WithLp.toLp 2 (fun j : Fin (n+1) => u.chain (n-j.val))

private lemma entry_rows (u : Primal n) (hi : i ≤ n) :
    entry (n+1) i u.rows = u.chain (n-i) := by
  rw [entry,dif_pos (Nat.lt_succ_of_le hi)]
  rfl

private lemma entry_succ (u : Primal n) (hi : i < n) :
    entry (n+1) i u.rows = Sobolev.integrated (((i+1).factorial : ℝ)*u.jet ⟨i,hi⟩)
      (entry (n+1) (i+1) u.rows) := by
  rw [entry_rows u hi.le,entry_rows u hi,show n-i = n-(i+1)+1 by omega,chain,
    show n-(n-(i+1)+1) = i by omega,initial,dif_pos hi]

def toSobolev (u : Primal n) : Sobolev n where
  rows := u.rows
  weak := by
    intro i hi q
    change ⟪q.mem'.toLp _, entry (n+1) i u.rows⟫ +
      ⟪q.mem.toLp _, entry (n+1) (i+1) u.rows⟫ = 0
    rw [entry_succ u (by omega)]
    exact Sobolev.integrated_weak _ _ q

theorem top_row (u : Primal n) :
    u.toSobolev.row n = ((n+1).factorial : ℝ) • u.p := by
  rw [Sobolev.row,toSobolev,entry_rows u le_rfl,Nat.sub_self,chain]

theorem left_jet (u : Primal n) (j : Fin n) :
    u.toSobolev.jet (j.val+1) 0 = ((j.val+1).factorial : ℝ)*u.jet j := by
  change ⟪oneH,entry (n+1) j.val u.rows⟫ + ⟪K 0,entry (n+1) (j.val+1) u.rows⟫ = _
  rw [entry_succ u j.isLt,Sobolev.integrated_trace]

@[simp] theorem toPrimal_toSobolev (u : Primal n) : u.toSobolev.toPrimal = u := by
  have h : (fun j : Fin n =>
      u.toSobolev.jet (j.val+1) 0 / ((j.val+1).factorial : ℝ)) = u.jet := by
    funext j
    rw [left_jet,mul_div_cancel_left₀ _ (by positivity)]
  rw [Sobolev.toPrimal,h,top_row,inv_smul_smul₀ (by positivity)]

end Primal

namespace Sobolev

theorem top_row (u : Sobolev n) :
    ((n+1).factorial : ℝ) • u.toPrimal.p = u.row n :=
  smul_inv_smul₀ (by positivity : ((n+1).factorial : ℝ) ≠ 0) _

theorem left_jet (u : Sobolev n) (hi : i < n) :
    ((i+1).factorial : ℝ) * u.toPrimal.jet ⟨i,hi⟩ = u.jet (i+1) 0 := by
  simp only [toPrimal]
  exact mul_div_cancel₀ _ (by positivity)

@[simp] theorem toSobolev_toPrimal (u : Sobolev n) : u.toPrimal.toSobolev = u := by
  apply rows_ext
  intro i hi
  induction hi using Nat.decreasingInduction with
  | self => rw [Primal.top_row,top_row]
  | of_succ j hj ih =>
    rw [row_integrated _ hj, row_integrated u hj,
      Primal.left_jet u.toPrimal ⟨j,hj⟩,left_jet u hj,ih]

def equivPrimal (n : ℕ) : Sobolev n ≃ Primal n where
  toFun := toPrimal
  invFun := Primal.toSobolev
  left_inv := toSobolev_toPrimal
  right_inv := Primal.toPrimal_toSobolev

/-- A bijection involving only L² functions and the weak derivative condition on the left. -/
def normalizedEquivPrimal (n : ℕ) : {f : H // Normalized n f} ≃ Primal n :=
  (equivFunction n).symm.trans (equivPrimal n)

def energy (u : Sobolev n) : ℝ := ‖u.row n‖ ^ 2

theorem energy_eq_primal (u : Sobolev n) : u.energy = u.toPrimal.energy := by
  rw [energy,← u.top_row,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  rfl

theorem energy_integral (u : Sobolev n) :
    u.energy = ∫ x in (0:ℝ)..1, (iteratedDeriv (n+1) u.value x)^2 := by
  rw [energy,← real_inner_self_eq_norm_sq,L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [u.deriv_ae (le_refl n)] with x hx
  rw [Real.inner_apply,hx,pow_two]

end Sobolev
end TetrationEnergy.Single
