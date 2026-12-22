import TetrationEnergy.Single.Height.RecoverHeight
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A Cⁿ speed on the line yields a Cⁿ⁺¹ inverse on an open interval
containing both endpoints. No analyticity of competitors is needed. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Recover
open Set Filter Topology MeasureTheory Welding
variable {a b x : ℝ} {v t : ℝ → ℝ} {n : ℕ}

theorem contDiff_primitive {w : ℝ → ℝ} (hw : ContDiffAt ℝ n w x)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt t (w y) y) : ContDiffAt ℝ (n+1 : ℕ) t x := by
  rw [Nat.cast_succ]
  exact contDiffAt_succ_iff_hasFDerivAt.mpr
    ⟨fun y => ContinuousLinearMap.toSpanSingleton ℝ (w y),
      eventually_iff_exists_mem.mp (hd.mono fun _ h => h.hasFDerivAt),
      (contDiffAt_const (c := ContinuousLinearMap.id ℝ ℝ)).smulRight hw⟩

theorem contDiff_flow {c : ℝ} (hv : ContDiff ℝ n v)
    (hd : ∀ᶠ y in 𝓝 x, HasDerivAt t (c * v (t y)) y) :
    ContDiffAt ℝ (n+1 : ℕ) t x := by
  have h : ContDiffAt ℝ n t x := by
    induction n with
    | zero =>
      rw [Nat.cast_zero,contDiffAt_zero]
      exact ⟨_,hd,fun y hy => (HasDerivAt.continuousAt hy).continuousWithinAt⟩
    | succ n ih =>
      have he : ContDiff ℝ n v := hv.of_le (by exact_mod_cast Nat.le_succ n)
      exact contDiff_primitive (w := fun y => c * v (t y))
        (contDiffAt_const.mul (he.contDiffAt.comp x (ih he))) hd
  exact contDiff_primitive (w := fun y => c * v (t y))
    (contDiffAt_const.mul (hv.contDiffAt.comp x h)) hd

theorem finite_abel_interval (hv : Speed a b v) (ha : ContDiff ℝ n v) :
    ∃ l r : ℝ, Icc 0 1 ⊆ Ioo l r ∧ StrictMonoOn (recoveredAbel v) (Ioo l r) ∧
      ∀ y ∈ Ioo l r, ContDiffAt ℝ (n+1 : ℕ) (recoveredAbel v) y ∧
        0 < v y ∧ HasDerivAt (recoveredAbel v) ((v y)⁻¹ / time v 1) y := by
  have hp (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : 0 < v y := hv.pos.trans_le (hv.lower y hy)
  have hs (y : ℝ) (hy : y ∈ Icc (0:ℝ) 1) : {z | 0 < v z} ∈ 𝓝 y :=
    ha.continuous.continuousAt.eventually (lt_mem_nhds (hp y hy))
  obtain ⟨l,r₀,⟨hl,hr₀⟩,h₀⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hs 0 (left_mem_Icc.mpr zero_le_one))
  obtain ⟨l₁,r,⟨hl₁,hr⟩,h₁⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (hs 1 (right_mem_Icc.mpr zero_le_one))
  have hpos (y : ℝ) (hy : y ∈ Ioo l r) : 0 < v y := by
    rcases lt_or_ge y 0 with h|h
    · exact h₀ ⟨hy.1,h.trans hr₀⟩
    rcases le_or_gt y 1 with k|k
    · exact hp y ⟨h,k⟩
    exact h₁ ⟨hl₁.trans k,hy.2⟩
  have hsub := Icc_subset_Ioo hl hr
  have hin (y : ℝ) (hy : y ∈ Ioo l r) :
      ContDiffAt ℝ n (fun y => (v y)⁻¹) y := ha.contDiffAt.inv (hpos y hy).ne'
  have hc : ContinuousOn (fun y => (v y)⁻¹) (Ioo l r) :=
    fun y hy => (hin y hy).continuousAt.continuousWithinAt
  have hd (y : ℝ) (hy : y ∈ Ioo l r) : HasDerivAt (time v) ((v y)⁻¹) y :=
    intervalIntegral.integral_hasDerivAt_right
      (hc.mono (ordConnected_Ioo.uIcc_subset (hsub (left_mem_Icc.mpr zero_le_one)) hy)).intervalIntegrable
      (ContinuousOn.stronglyMeasurableAtFilter isOpen_Ioo hc y hy) (hin y hy).continuousAt
  have he (y : ℝ) (hy : y ∈ Ioo l r) :
      HasDerivAt (recoveredAbel v) ((v y)⁻¹ / time v 1) y :=
    ((hd y hy).div_const (time v 1)).sub_const 1
  have hA (y : ℝ) (hy : y ∈ Ioo l r) : ContDiffAt ℝ (n+1 : ℕ) (recoveredAbel v) y :=
    contDiff_primitive (w := fun z => (v z)⁻¹ / time v 1)
      ((hin y hy).div_const _) ((isOpen_Ioo.eventually_mem hy).mono he)
  refine ⟨l,r,hsub,?_,fun y hy => ⟨hA y hy,hpos y hy,he y hy⟩⟩
  apply strictMonoOn_of_deriv_pos (convex_Ioo _ _)
    (fun y hy => (he _ hy).continuousAt.continuousWithinAt)
  intro y hy
  have hy' := interior_subset hy
  rw [(he y hy').deriv]
  exact div_pos (inv_pos.mpr (hpos y hy')) (time_pos hv)

theorem finite_flow (hv : Speed a b v) (ha : ContDiff ℝ n v) :
    ∃ t : ℝ → ℝ, EqOn t (recoveredInverse v) (Icc (-1) 0) ∧
      (∀ x ∈ Icc (-1:ℝ) 0, ContDiffAt ℝ (n+1 : ℕ) t x) ∧
      (∀ x ∈ Icc (-1:ℝ) 0, ∀ᶠ y in 𝓝 x, deriv t y = time v 1 * v (t y)) := by
  obtain ⟨l,r,hs,hm,hd⟩ := finite_abel_interval hv ha
  let t := Function.invFunOn (recoveredAbel v) (Ioo l r)
  have hl (y : ℝ) (hy : y ∈ Ioo l r) : t (recoveredAbel v y) = y :=
    hm.injOn.leftInvOn_invFunOn hy
  have hn (y : ℝ) (hy : y ∈ Ioo l r) : deriv (recoveredAbel v) y ≠ 0 := by
    rw [(hd y hy).2.2.deriv]
    exact (div_pos (inv_pos.mpr (hd y hy).2.1) (time_pos hv)).ne'
  have ho : IsOpen (recoveredAbel v '' Ioo l r) := by
    apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [← ((hd y hy).1.hasStrictDerivAt (by simp)).map_nhds_eq (hn y hy)]
    exact image_mem_map (isOpen_Ioo.mem_nhds hy)
  have hg : Icc (-1) 0 ⊆ recoveredAbel v '' Ioo l r :=
    (abel_bijective hv).surjOn.trans (image_mono hs)
  have ht (x : ℝ) (hx : x ∈ Icc (-1:ℝ) 0) :
      ∀ᶠ z in 𝓝 x, HasDerivAt t (time v 1 * v (t z)) z := by
    filter_upwards [ho.eventually_mem (hg hx)] with z hz
    obtain ⟨y,hy,rfl⟩ := hz
    rw [hl y hy]
    have hi := ((hd y hy).1.hasStrictDerivAt (by simp)).to_local_left_inverse (hn y hy)
      (g := t) ((isOpen_Ioo.eventually_mem hy).mono hl)
    rw [(hd y hy).2.2.deriv,inv_div,div_inv_eq_mul] at hi
    exact hi.hasDerivAt
  refine ⟨t,?_,fun x hx => contDiff_flow ha (ht x hx),
    fun x hx => (ht x hx).mono fun _ h => h.deriv⟩
  intro y hy
  have hh := hl _ (hs ((inverse_bijective hv).mapsTo hy))
  rwa [(inverse hv).2 hy] at hh

end TetrationEnergy.Single.Recover
