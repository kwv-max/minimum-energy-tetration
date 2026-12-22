import TetrationEnergy.Single.Sobolev.SobolevTaylor
import TetrationEnergy.Single.Sobolev.SobolevDistribution
import Mathlib.Analysis.Calculus.Deriv.Support

/-! The distributional Sobolev space on the open interval, without any
boundary condition or choice of representative in its definition. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology
open scoped ContDiff
variable {n i : ℕ} {f : ℝ → ℝ}

/-- The usual weak-derivative definition of Hᵏ(0,1). -/
def InSobolev (k : ℕ) (f : ℝ → ℝ) : Prop :=
  ∃ D : ℕ → ℝ → ℝ, D 0 = f ∧ (∀ i ≤ k, MemLp (D i) 2 μ) ∧
    ∀ i < k, WeakDerivative (D i) (D (i+1))

namespace Primal

theorem weak_derivative (u : Primal n) (hi : i ≤ n) :
    WeakDerivative (iteratedDeriv i u.value) (iteratedDeriv (i+1) u.value) := by
  cases i with
  | zero =>
    rw [iteratedDeriv_zero]
    exact ((Sobolev.weakStep_iff_distribution _ _).mp u.toSobolev.weak_first).congr
      u.function_ae (u.rows_ae hi).symm
  | succ i =>
    exact ((Sobolev.weakStep_iff_distribution _ _).mp
      (u.toSobolev.weak_next hi)).congr (u.rows_ae (by omega)).symm (u.rows_ae hi).symm

theorem inSobolev (u : Primal n) : InSobolev (n+1) u.value := by
  refine ⟨fun j => iteratedDeriv j u.value,iteratedDeriv_zero,?_,fun _ hj =>
    u.weak_derivative (Nat.le_of_lt_succ hj)⟩
  intro i hi
  cases i with
  | zero => simpa using u.value_mem
  | succ i => exact u.deriv_mem (by omega)

/-- The direct distributional formula at any order up to k. -/
theorem distribution_identity (u : Primal n) (hi : i ≤ n+1) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo 0 1) :
    (∫ x, φ x * iteratedDeriv i u.value x ∂μ) =
      (-1:ℝ)^i * ∫ x, iteratedDeriv i φ x * u.value x ∂μ := by
  induction i generalizing φ with
  | zero => simp
  | succ i ih =>
    have he := u.weak_derivative (show i ≤ n by omega) φ hφ hc hs
    have hd := ih (by omega) (contDiff_infty_iff_deriv.mp hφ).2 hc.deriv
      (tsupport_deriv_subset.trans hs)
    rw [iteratedDeriv_succ' (f := φ),pow_succ]
    rw [hd] at he
    linarith

theorem density_identity (u : Primal n) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ Ioo 0 1) :
    (∫ x, φ x * (((n+1).factorial : ℝ) * u.p x) ∂μ) =
      (-1:ℝ)^(n+1) * ∫ x, iteratedDeriv (n+1) φ x * u.value x ∂μ := by
  rw [← u.distribution_identity le_rfl hφ hc hs]
  apply integral_congr_ae
  filter_upwards [u.deriv_ae] with x hx
  rw [hx]

def shifted (u : Primal n) (c x : ℝ) := c - 1 + u.value x

theorem shifted_zero (u : Primal n) (c : ℝ) : u.shifted c 0 = c := by
  rw [shifted,u.value_eq (left_mem_Icc.mpr zero_le_one),Sobolev.value_zero]
  ring

theorem shifted_continuous (u : Primal n) (c : ℝ) :
    ContinuousOn (u.shifted c) (Icc 0 1) :=
  continuousOn_const.add u.contDiff.continuousOn

theorem shifted_ae (u : Primal n) (c : ℝ) :
    ⇑(Sobolev.integrated c (u.toSobolev.row 0)) =ᵐ[μ] u.shifted c := by
  filter_upwards [u.function_ae,Sobolev.integrated_ae 1 (u.toSobolev.row 0),
    Sobolev.integrated_ae c (u.toSobolev.row 0)] with x hx hv hc
  rw [shifted,← hx,Sobolev.function,hv,hc,Sobolev.anti,Sobolev.anti]
  ring

theorem eq_of_value_ae {u v : Primal n} (h : u.value =ᵐ[μ] v.value) : u = v := by
  have he : u.toSobolev.function = v.toSobolev.function :=
    Lp.ext (u.function_ae.trans (h.trans v.function_ae.symm))
  exact (Sobolev.equivPrimal n).symm.injective (Sobolev.function_injective he)

end Primal

namespace InSobolev

/-- Introduce a free constant before the normalized primitive. -/
theorem iff_integrated :
    InSobolev (n+1) f ↔ ∃ (c : ℝ) (u : Sobolev n),
      f =ᵐ[μ] ⇑(Sobolev.integrated c (u.row 0)) := by
  constructor
  · rintro ⟨D,hD,hm,hd⟩
    let v : Space (n+1) := WithLp.toLp 2 (fun j : Fin (n+1) =>
      (hm (j.val+1) j.isLt).toLp _)
    have hv (j : ℕ) (hj : j ≤ n) : ⇑(entry (n+1) j v) =ᵐ[μ] D (j+1) := by
      rw [entry,dif_pos (Nat.lt_succ_of_le hj)]
      exact (hm (j+1) (by omega)).coeFn_toLp
    have hw : Weak v := by
      intro j hj
      have h := (hd (j+1) hj).congr (hv j (by omega)).symm (hv (j+1) (by omega)).symm
      exact (Sobolev.weakStep_iff_distribution _ _).mpr h
    have h := (hd 0 (Nat.succ_pos _)).congr
      (hm 0 (Nat.zero_le _)).coeFn_toLp.symm (hv 0 (Nat.zero_le _)).symm
    obtain ⟨c,hc⟩ := (Sobolev.weakStep_iff _ _).mp
      ((Sobolev.weakStep_iff_distribution _ _).mpr h)
    refine ⟨c,⟨v,hw⟩,?_⟩
    have he := (hm 0 (Nat.zero_le _)).coeFn_toLp
    rw [hc,hD] at he
    exact he.symm
  · rintro ⟨c,u,h⟩
    let D : ℕ → ℝ → ℝ
      | 0 => f
      | j+1 => ⇑(u.row j)
    refine ⟨D,rfl,?_,?_⟩
    · intro j hj
      cases j with
      | zero => exact (Lp.memLp _).ae_eq h.symm
      | succ j => exact Lp.memLp (u.row j)
    · intro j hj
      cases j with
      | zero =>
        exact ((Sobolev.weakStep_iff_distribution _ _).mp
          (Sobolev.integrated_weak c (u.row 0))).congr h.symm Filter.EventuallyEq.rfl
      | succ j =>
        exact (Sobolev.weakStep_iff_distribution _ _).mp (u.weak_next (by omega))

/-- Every distributional Sobolev function has exactly one left trace and
one set of normalized integral coordinates, up to almost-everywhere equality. -/
theorem iff_unique :
    InSobolev (n+1) f ↔ ∃! p : ℝ × Primal n, f =ᵐ[μ] p.2.shifted p.1 := by
  rw [iff_integrated]
  constructor
  · rintro ⟨c,u,h⟩
    have hu : f =ᵐ[μ] u.toPrimal.shifted c := by
      have he := u.toPrimal.shifted_ae c
      rw [Sobolev.toSobolev_toPrimal] at he
      exact h.trans he
    refine ⟨(c,u.toPrimal),hu,?_⟩
    rintro ⟨d,v⟩ hv
    have e := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one (hv.symm.trans hu)
      (v.shifted_continuous d) (u.toPrimal.shifted_continuous c)
    have hdc : d = c := by
      simpa only [Primal.shifted_zero] using e (left_mem_Icc.mpr zero_le_one)
    subst d
    refine Prod.ext rfl ?_
    apply Primal.eq_of_value_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact add_left_cancel (e ht)
  · rintro ⟨⟨c,v⟩,hv,_⟩
    exact ⟨c,v.toSobolev,hv.trans (v.shifted_ae c).symm⟩

/-- With a continuous representative and f(0)=1 the representation is
pointwise on the entire closed interval. -/
theorem iff_unique_of_left (hc : ContinuousOn f (Icc 0 1)) (h₀ : f 0 = 1) :
    InSobolev (n+1) f ↔ ∃! u : Primal n, EqOn f u.value (Icc 0 1) := by
  constructor
  · intro h
    obtain ⟨⟨c,u⟩,hu,_⟩ := iff_unique.mp h
    have e : EqOn f (u.shifted c) (Icc 0 1) :=
      Measure.eqOn_Icc_of_ae_eq volume zero_ne_one hu hc (u.shifted_continuous c)
    have h₁ := e (left_mem_Icc.mpr zero_le_one)
    rw [Primal.shifted_zero,h₀] at h₁
    have he : EqOn f u.value (Icc 0 1) := by
      intro x hx
      simpa [← h₁,Primal.shifted] using e hx
    refine ⟨u,he,fun v hv => Primal.eq_of_value_ae ?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact (hv ht).symm.trans (he ht)
  · rintro ⟨u,hu,_⟩
    refine iff_integrated.mpr ⟨1,u.toSobolev,?_⟩
    filter_upwards [ae_restrict_mem measurableSet_Icc,u.function_ae] with t ht he
    exact (hu ht).trans he.symm

end InSobolev
end TetrationEnergy.Single
