import TetrationEnergy.Single.RealFixed.Orbit
import Mathlib.Analysis.Calculus.MeanValue

/-! The mean value theorem at the common endpoint forces positivity and uniqueness for both multipliers. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset

open Filter Topology Set
variable {L x y : ℝ} (b : Param L) {h v : ℝ → ℝ}

def chord (h : ℝ → ℝ) (x y : ℝ) : ℝ := (h y - h x)/(y-x)

theorem Param.chord_limit (hc : ContDiffOn ℝ 1 h (Icc 0 1))
    (hx : x ∈ Ico (0:ℝ) 1) (hy : y ∈ Ico (0:ℝ) 1) (hxy : x < y) :
    Tendsto (fun n => chord h ((b.F)^[n] x) ((b.F)^[n] y)) atTop
      (𝓝 (derivWithin h (Icc 0 1) 1)) := by
  have hu := (contDiffOn_one_iff_derivWithin
    (uniqueDiffOn_Icc (show (0:ℝ)<1 from zero_lt_one))).mp hc
  have he (n : ℕ) : ∃ t ∈ Ioo ((b.F)^[n] x) ((b.F)^[n] y),
      derivWithin h (Icc 0 1) t = chord h ((b.F)^[n] x) ((b.F)^[n] y) := by
    have hz : Icc ((b.F)^[n] x) ((b.F)^[n] y) ⊆ Icc (0:ℝ) 1 :=
      Icc_subset_Icc (b.iter_mem hx n).1 (b.iter_mem hy n).2.le
    obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope h (b.F_strict.iterate n hxy)
      (hc.continuousOn.mono hz) (hu.1.mono (Ioo_subset_Icc_self.trans hz))
    have hn : Icc (0:ℝ) 1 ∈ 𝓝 t := Icc_mem_nhds ((b.iter_mem hx n).1.trans_lt ht.1)
      (ht.2.trans (b.iter_mem hy n).2)
    exact ⟨t,ht,(derivWithin_of_mem_nhds hn).trans he⟩
  choose t ht he using he
  have ht₁ := tendsto_of_tendsto_of_tendsto_of_le_of_le (b.iter_tendsto hx)
    (b.iter_tendsto hy) (fun n => (ht n).1.le) (fun n => (ht n).2.le)
  have ht₂ : Tendsto t atTop (𝓝[Icc (0:ℝ) 1] 1) :=
    tendsto_nhdsWithin_iff.mpr ⟨ht₁,Eventually.of_forall fun n =>
      ⟨(b.iter_mem hx n).1.trans (ht n).1.le, (ht n).2.le.trans (b.iter_mem hy n).2.le⟩⟩
  exact ((hu.2 1 (right_mem_Icc.mpr zero_le_one)).tendsto.comp ht₂).congr'
    (Eventually.of_forall he)

theorem Param.positive (hc : ContDiffOn ℝ 1 h (Icc 0 1)) (hh : Law b h)
    (h₀ : h 0 = 1) (hx : x ∈ Ico (0:ℝ) 1) : 0 < h x := by
  by_contra! hneg
  have hz : (0:ℝ) ∈ Ico (0:ℝ) 1 := left_mem_Ico.mpr zero_lt_one
  have hx' := hx.1.lt_of_ne (by rintro rfl; linarith)
  have hn (n : ℕ) : h ((b.F)^[n] x) ≤ 0 := not_lt.mp fun hpos =>
    hneg.not_gt ((b.orbit_sign hh hx n).mp hpos)
  have hs : derivWithin h (Icc 0 1) 1 ≤ 0 := by
    apply le_of_tendsto (b.chord_limit hc hz hx hx')
    filter_upwards with n
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr
      ((hn n).trans ((b.orbit_sign hh hz n).mpr (by rw [h₀]; exact zero_lt_one)).le))
      (sub_nonneg.mpr (b.F_strict.iterate n hx').le)
  obtain ⟨m,hm⟩ := ((b.iter_tendsto hz).eventually (lt_mem_nhds hx.2)).exists
  let y := (b.F)^[m] 0
  have hy := b.iter_mem hz m
  have hp : 0 < h y := (b.orbit_sign hh hz m).mpr (by rw [h₀]; exact zero_lt_one)
  have hc' : h y ≤ derivWithin h (Icc 0 1) 1 := by
    apply ge_of_tendsto (b.chord_limit hc hx hy hm)
    filter_upwards with n
    exact (le_div_iff₀ (sub_pos.mpr (b.F_strict.iterate n hm))).mpr
      ((b.orbit_bound hh hx hy hp n).trans (by linarith only [hn n]))
  exact hp.not_ge (hc'.trans hs)

theorem Param.unique (hc : ContDiffOn ℝ 1 h (Icc 0 1)) (hh : Law b h) (h₀ : h 0 = 1)
    (vc : ContDiffOn ℝ 1 v (Icc 0 1)) (hv : Law b v) (v₀ : v 0 = 1) :
    EqOn h v (Icc (0:ℝ) 1) := by
  have he : EqOn h v (Ico (0:ℝ) 1) := by
    intro x hx
    by_contra hn
    let c := -v x / (h x - v x)
    let w := fun z => v z + c * (h z - v z)
    have wc : ContDiffOn ℝ 1 w (Icc 0 1) :=
      vc.add (contDiffOn_const.mul (hc.sub vc))
    have hw : Law b w := by
      intro z hz
      unfold w
      rw [hv z hz,hh z hz]
      ring
    have w₀ : w 0 = 1 := by simp [w,h₀,v₀]
    have hp := b.positive wc hw w₀ hx
    unfold w c at hp
    rw [div_mul_cancel₀ _ (sub_ne_zero.mpr hn),add_neg_cancel] at hp
    exact lt_irrefl _ hp
  intro x hx
  rcases hx.2.eq_or_lt with h|h
  · subst x
    have hz : (0:ℝ) ∈ Ico (0:ℝ) 1 := left_mem_Ico.mpr zero_lt_one
    have ht : Tendsto (fun n => (b.F)^[n] 0) atTop (𝓝[Icc (0:ℝ) 1] 1) :=
      tendsto_nhdsWithin_iff.mpr ⟨b.iter_tendsto hz,Eventually.of_forall fun n =>
        Ico_subset_Icc_self (b.iter_mem hz n)⟩
    exact tendsto_nhds_unique ((hc.continuousOn 1 hx).tendsto.comp ht)
      (((vc.continuousOn 1 hx).tendsto.comp ht).congr'
        (Eventually.of_forall fun n => (he (b.iter_mem hz n)).symm))
  · exact he ⟨hx.1,h⟩

end TetrationEnergy.Single.RealFixed
