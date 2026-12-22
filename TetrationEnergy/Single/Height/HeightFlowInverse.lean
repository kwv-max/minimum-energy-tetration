import TetrationEnergy.Single.Height.HeightFlowAbel
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic

/-!
# Analytic height flow through both endpoint heights

Use the inverse on the larger open interval from `abel_interval`. Its
restriction is precisely the recovered inverse. This avoids relying on
the values of an arbitrary set inverse outside the original image.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Recover
open Set Filter Topology Welding
variable {a b x : ℝ} {v : ℝ → ℝ}

theorem inverse_neighborhood (hv : Speed a b v) (ha : AnalyticOnNhd ℝ v (Icc 0 1)) :
    ∃ (t : ℝ → ℝ) (s : Set ℝ), EqOn t (recoveredInverse v) (Icc (-1) 0) ∧
      IsOpen s ∧ Icc (-1) 0 ⊆ s ∧ AnalyticOnNhd ℝ t s ∧ ∀ y ∈ s,
        recoveredAbel v (t y) = y ∧ 0 < v (t y) ∧
          HasDerivAt t (time v 1 * v (t y)) y := by
  obtain ⟨l,r,hs,hA,hm,hd⟩ := abel_interval hv ha
  let t := Function.invFunOn (recoveredAbel v) (Ioo l r)
  have hl (y : ℝ) (hy : y ∈ Ioo l r) : t (recoveredAbel v y) = y :=
    hm.injOn.leftInvOn_invFunOn hy
  have hn (y : ℝ) (hy : y ∈ Ioo l r) : deriv (recoveredAbel v) y ≠ 0 := by
    rw [(hd y hy).2.deriv]
    exact (div_pos (inv_pos.mpr (hd y hy).1) (time_pos hv)).ne'
  refine ⟨t,recoveredAbel v '' Ioo l r,?_,?_,?_,?_,?_⟩
  · intro y hy
    have hh := hl _ (hs ((inverse_bijective hv).mapsTo hy))
    rwa [(inverse hv).2 hy] at hh
  · apply isOpen_iff_mem_nhds.mpr
    rintro _ ⟨y,hy,rfl⟩
    rw [← (hA y hy).hasStrictDerivAt.map_nhds_eq (hn y hy)]
    exact image_mem_map (isOpen_Ioo.mem_nhds hy)
  · exact (abel_bijective hv).surjOn.trans (image_mono hs)
  · rintro _ ⟨y,hy,rfl⟩
    apply (analyticAt_comp_iff_of_deriv_ne_zero (g := t) (hA y hy) (hn y hy)).mp
    exact (analyticAt_id (𝕜 := ℝ) (z := y)).congr
      ((isOpen_Ioo.eventually_mem hy).mono fun z hz => (hl z hz).symm)
  rintro _ ⟨y,hy,rfl⟩
  rw [hl y hy]
  refine ⟨rfl,(hd y hy).1,?_⟩
  have hi := (hA y hy).hasStrictDerivAt.to_local_left_inverse (hn y hy)
    (g := t) ((isOpen_Ioo.eventually_mem hy).mono hl)
  rw [(hd y hy).2.deriv,inv_div,div_inv_eq_mul] at hi
  exact hi.hasDerivAt

/-- The height equation holds as a two-sided germ even at heights −1 and 0. -/
theorem inverse_flow (hv : Speed a b v) (ha : AnalyticOnNhd ℝ v (Icc 0 1)) :
    ∃ t : ℝ → ℝ, EqOn t (recoveredInverse v) (Icc (-1) 0) ∧
      AnalyticOnNhd ℝ t (Icc (-1) 0) ∧ ∀ x ∈ Icc (-1:ℝ) 0,
        ∀ᶠ y in 𝓝 x, deriv t y = time v 1 * v (t y) := by
  obtain ⟨t,_,he,ho,hs,ht,hd⟩ := inverse_neighborhood hv ha
  exact ⟨t,he,ht.mono hs,fun x hx => (ho.eventually_mem (hs hx)).mono
    fun y hy => (hd y hy).2.2.deriv⟩

/-- In the interior the original inverse itself satisfies the flow equation. -/
theorem inverse_interior (hv : Speed a b v) (ha : AnalyticOnNhd ℝ v (Icc 0 1))
    (hx : x ∈ Ioo (-1:ℝ) 0) :
    AnalyticAt ℝ (recoveredInverse v) x ∧
      HasDerivAt (recoveredInverse v) (time v 1 * v (recoveredInverse v x)) x := by
  obtain ⟨t,_,he,_,hs,ht,hd⟩ := inverse_neighborhood hv ha
  have hh : t =ᶠ[𝓝 x] recoveredInverse v :=
    (isOpen_Ioo.eventually_mem hx).mono fun _ hy => he (Ioo_subset_Icc_self hy)
  have hx' := hs (Ioo_subset_Icc_self hx)
  refine ⟨(ht _ hx').congr hh,?_⟩
  rw [← hh.eq_of_nhds]
  exact (hd _ hx').2.2.congr_of_eventuallyEq hh.symm

end TetrationEnergy.Single.Recover
