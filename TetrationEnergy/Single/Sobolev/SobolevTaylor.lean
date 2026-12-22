import TetrationEnergy.Single.Sobolev.SobolevEquiv

/-! Taylor's formula on the entire closed unit interval, including both
one-sided endpoint jets. All identities hold for arbitrary L² densities. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology Sector
variable {n i : ℕ} {x : ℝ}

/-- The ordinary Taylor polynomial using one-sided derivatives at the endpoints. -/
def intervalTaylor (n : ℕ) (f : ℝ → ℝ) (t z : ℝ) :=
  f t + ∑ j ∈ Finset.range n, iteratedDerivWithin (j+1) f (Icc 0 1) t /
    ((j+1).factorial : ℝ) * (z-t)^(j+1)

namespace Sobolev

def polynomial (u : Sobolev n) (t z : ℝ) :=
  u.value t + ∑ j ∈ Finset.range n, u.jet (j+1) t / ((j+1).factorial : ℝ) * (z-t)^(j+1)

theorem polynomial_eq (u : Sobolev n) (hx : x ∈ Icc (0:ℝ) 1) :
    u.polynomial x = intervalTaylor n u.value x := by
  funext z
  unfold polynomial intervalTaylor
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [u.derivWithin_eq_jet (Finset.mem_range.mp hj) hx]

theorem polynomial_complex (u : Sobolev n) (t z : ℝ) :
    poly (n+1) t (taylor u.rows t) z = ↑(u.polynomial t z) := by
  unfold poly polynomial
  rw [Finset.sum_range_succ',add_comm]
  simp only [taylor,pow_zero,mul_one,jet,jetValue,value,Complex.ofReal_add,Complex.ofReal_sum,
    Complex.ofReal_mul,Complex.ofReal_pow,Complex.ofReal_sub]

theorem polynomial_left (u : Sobolev n) : u.polynomial 0 = u.toPrimal.left := by
  funext z
  simp only [polynomial,value_zero,sub_zero,Finset.sum_range,Primal.left,toPrimal]

theorem top_ae (u : Sobolev n) :
    ⇑(u.row n) =ᵐ[μ] (fun t => ((n+1).factorial : ℝ) * u.toPrimal.p t) := by
  have h := Lp.coeFn_smul ((n+1).factorial : ℝ) u.toPrimal.p
  rw [u.top_row] at h
  exact h

theorem moment_remainder (u : Sobolev n) (z : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    Jets.moment u.rows n (Jets.factor z n) 0 x = ↑(u.toPrimal.remainder z x) := by
  rw [Primal.remainder, ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_ofReal,
    Jets.moment, intervalIntegral.integral_of_le hx.1, intervalIntegral.integral_of_le hx.1,
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hx.2) u.top_ae]
    with t ht
  unfold row at ht
  rw [ht,Jets.factor,Nat.factorial_succ]
  push_cast
  have h : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

/-- Transport the Taylor polynomial from zero to any point of the unit interval. -/
theorem taylor (u : Sobolev n) (z : ℝ) (hx : x ∈ Icc (0:ℝ) 1) :
    u.polynomial x z = u.toPrimal.left z + u.toPrimal.remainder z x := by
  have h := transport partsOnUnit u.weak (left_mem_Icc.mpr zero_le_one) hx (z:ℂ)
    (Nat.succ_pos _)
  rw [shiftError, polynomial_complex, polynomial_complex, u.polynomial_left,
    Nat.add_sub_cancel, u.moment_remainder z hx, ← Complex.ofReal_sub] at h
  exact (sub_eq_iff_eq_add'.mp (Complex.ofReal_injective h))

theorem value_eq (u : Sobolev n) : EqOn u.value u.toPrimal.value (Icc 0 1) := by
  intro t ht
  simpa [polynomial,Primal.value] using u.taylor t ht

theorem polynomial_right (u : Sobolev n) : u.polynomial 1 = u.toPrimal.right := by
  funext z
  exact u.taylor z (right_mem_Icc.mpr zero_le_one)

end Sobolev

namespace Primal

theorem value_eq (u : Primal n) : EqOn u.value u.toSobolev.value (Icc 0 1) := by
  simpa only [toPrimal_toSobolev] using u.toSobolev.value_eq.symm

theorem function_ae (u : Primal n) : ⇑u.toSobolev.function =ᵐ[μ] u.value := by
  filter_upwards [u.toSobolev.function_ae, ae_restrict_mem measurableSet_Icc] with x he hx
  exact he.trans (u.value_eq hx).symm

theorem derivWithin_eq (u : Primal n) (hi : i ≤ n) :
    EqOn (iteratedDerivWithin i u.value (Icc 0 1)) (u.toSobolev.jet i) (Icc 0 1) :=
  (iteratedDerivWithin_congr (n := i) u.value_eq).trans (u.toSobolev.derivWithin_eq_jet hi)

theorem contDiff (u : Primal n) : ContDiffOn ℝ n u.value (Icc 0 1) :=
  u.toSobolev.contDiff.congr u.value_eq

theorem derivWithin_ac (u : Primal n) (hi : i ≤ n) :
    AbsolutelyContinuousOnInterval (iteratedDerivWithin i u.value (Icc 0 1)) 0 1 :=
  Sobolev.ac_congr (iteratedDerivWithin_congr (n := i) u.value_eq)
    (u.toSobolev.derivWithin_ac hi)

theorem rows_ae (u : Primal n) (hi : i ≤ n) :
    iteratedDeriv (i+1) u.value =ᵐ[μ] ⇑(u.toSobolev.row i) := by
  filter_upwards [Sobolev.ae_inside,u.toSobolev.deriv_ae hi] with x hx he
  have h : u.value =ᶠ[𝓝 x] u.toSobolev.value := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact u.value_eq hy
  exact (h.iteratedDeriv _).eq_of_nhds.trans he

theorem deriv_ae (u : Primal n) :
    iteratedDeriv (n+1) u.value =ᵐ[μ] fun x => ((n+1).factorial : ℝ) * u.p x := by
  have h := u.rows_ae le_rfl
  rw [u.top_row] at h
  exact h.trans (Lp.coeFn_smul _ _)

theorem deriv_mem (u : Primal n) (hi : i ≤ n) :
    MemLp (iteratedDeriv (i+1) u.value) 2 μ :=
  (Lp.memLp _).ae_eq (u.rows_ae hi).symm

theorem value_mem (u : Primal n) : MemLp u.value 2 μ :=
  (Lp.memLp _).ae_eq u.function_ae

theorem energy_integral (u : Primal n) :
    u.energy = ∫ x in (0:ℝ)..1, (iteratedDeriv (n+1) u.value x)^2 := by
  have h := u.toSobolev.energy_eq_primal
  rw [toPrimal_toSobolev] at h
  rw [← h,Sobolev.energy,← real_inner_self_eq_norm_sq,L2.inner_def,
    intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc]
  apply integral_congr_ae
  filter_upwards [u.rows_ae le_rfl] with x hx
  rw [Real.inner_apply,hx,pow_two]

theorem intervalTaylor_eq (u : Primal n) (hx : x ∈ Icc (0:ℝ) 1) :
    intervalTaylor n u.value x = u.toSobolev.polynomial x := by
  funext z
  unfold intervalTaylor Sobolev.polynomial
  rw [u.value_eq hx]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [u.derivWithin_eq (Finset.mem_range.mp hj) hx]

theorem left_taylor (u : Primal n) : intervalTaylor n u.value 0 = u.left := by
  rw [u.intervalTaylor_eq (by simp),Sobolev.polynomial_left,toPrimal_toSobolev]

theorem right_taylor (u : Primal n) : intervalTaylor n u.value 1 = u.right := by
  rw [u.intervalTaylor_eq (by simp),Sobolev.polynomial_right,toPrimal_toSobolev]

end Primal

/-- The integral formula parametrizes exactly the normalized weak Sobolev functions,
with equality understood in L². -/
theorem Sobolev.normalized_iff_unique (f : H) :
    Sobolev.Normalized n f ↔ ∃! u : Primal n, ⇑f =ᵐ[μ] u.value := by
  rw [Sobolev.normalized_iff]
  constructor
  · rintro ⟨u,rfl⟩
    refine ⟨u.toPrimal,by simpa only [Sobolev.toSobolev_toPrimal] using
      u.toPrimal.function_ae,?_⟩
    intro v hv
    have he : v.toSobolev.function = u.function :=
      Lp.ext (v.function_ae.trans hv.symm)
    rw [← Sobolev.function_injective he,Primal.toPrimal_toSobolev]
  · rintro ⟨u,hu,_⟩
    exact ⟨u.toSobolev,Lp.ext (u.function_ae.trans hu.symm)⟩

end TetrationEnergy.Single
