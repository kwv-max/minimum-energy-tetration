import TetrationEnergy.Single.Band.BandIdentity
import TetrationEnergy.Single.Welding.WeldSlopes

/-! Uniform derivative limits of the basic and translated coordinates.
The number of lower steps can tend to infinity along the filter. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Filter Topology Weld Fixed
open Fixed.Gluing (period down up steps)
open scoped Real

namespace Data
variable {L c T A : ℝ} {u : Cb} {l : Filter ℂ} [l.IsCountablyGenerated] (d : Data L u c T A)
include d

theorem basic_left {v : ℂ → ℂ} (hr : Tendsto (fun z => (v z).re) l atBot)
    (hm : ∀ᶠ z in l, v z ∈ base u c) :
    Tendsto (fun z => deriv (Φ L u c) (v z)) l (𝓝 (β L)) := by
  let w := fun z => v z - (c:ℂ)*I
  have hx : Tendsto (fun z => foot u (w z)) l atBot := by
    refine tendsto_atBot.mpr fun b => ?_
    filter_upwards [hr.eventually (eventually_le_atBot (path u b).re)] with z hz
    apply (path_seam d.p.solved.1).re_bijective.1.le_iff_le.mp
    change (path u (Warp.parameter (path u) (w z).re)).re ≤ (path u b).re
    simpa only [(path_seam d.p.solved.1).parameter_spec,w,sub_re,mul_I_re,ofReal_im,
      neg_zero,sub_zero] using hz
  have hy : ∀ᶠ z in l, 1*depth u (w z) ∈ Icc 0 (2*π) := by
    filter_upwards [hm] with z hz
    have hw : w z ∈ Warp.closedBand (Warp.bottom (path u)) (Warp.upper (Warp.bottom (path u))) := by
      rw [show w z = v z - (c:ℂ)*I from rfl,Warp.translate_mem_closed,Warp.move_upper]; exact hz
    simp only [Warp.closedBand,mem_setOf_eq,mem_Icc,depth,foot,Warp.upper,Warp.bottom,one_mul]
      at hw ⊢
    constructor <;> linarith only [hw.1,hw.2]
  have ht := vector_left (h0 := h₀ L) d.cert d.p.solved.1 hx hy
  simp only [recover d.p.solved.1,(outer_slopes d.cert d.p.solved).1] at ht
  apply ht.congr'
  filter_upwards [hm] with z hz
  exact (base_deriv d.cert d.p hz).deriv.symm

theorem lower_left (hr : Tendsto re l atBot)
    (hm : ∀ᶠ z in l, z ∈ larger T ∧ gap u c z < 2*π) :
    Tendsto (deriv (extended L u c)) l (𝓝 (β L)) := by
  let n := index u c
  let v := fun z => shifted (n z) z
  have hb : ∀ᶠ z in l, v z ∈ base u c := hm.mono fun _ h =>
    mem_base.mpr (Ico_subset_Icc_self (index_mem h.2))
  have ht := d.basic_left (v := v) (by simpa only [v,shifted_re] using hr) hb
  have ha : Tendsto (fun z : ℂ => |z.re|) l atTop := tendsto_abs_atBot_atTop.comp hr
  have he : ∀ᶠ z in l, |z.re|/1.41 ≤ |(Φ L u c (v z)).re| ∧ (n z:ℝ) ≤ steps |z.re| := by
    filter_upwards [hm,hb] with z hz hh
    exact ⟨d.lower_entry hh,d.lower_count hz.1 (index_mem hz.2).2⟩
  have hs := d.cert.down_iterate_limits (z := fun z => Φ L u c (v z)) (n := n) ha he
  have h := hs.mul ht
  rw [one_mul] at h
  apply h.congr'
  filter_upwards [ha.eventually (eventually_ge_atTop 8.5),he,hm] with z hx hw hz
  have hd := (d.cert.down_iterate hx hw.1 hw.2).2.1.differentiableAt
  exact (extended_lower_deriv d.cert d.p (index_mem hz.2) hd).deriv.symm

theorem upper_left (hr : Tendsto re l atBot)
    (hm : ∀ᶠ z in l, z ∈ larger T ∧ 2*π < gap u c z) :
    Tendsto (deriv (extended L u c)) l (𝓝 (β L)) := by
  let v := fun z => z-period
  let w := fun z => Φ L u c (v z) - (θ L : ℂ)*I
  have hv : Tendsto (fun z => (v z).re) l atBot := by
    simpa only [v,sub_re,Gluing.period_re,sub_zero] using hr
  have ht := d.basic_left hv (hm.mono fun _ h => (d.upper_ready h.1 h.2).1)
  have ha : Tendsto (fun z : ℂ => |z.re|) l atTop := tendsto_abs_atBot_atTop.comp hr
  have hg : Tendsto (fun z => |(GI L (w z)).re|) l atTop := by
    refine tendsto_atTop.mpr fun b => ?_
    filter_upwards [ha.eventually (eventually_ge_atTop ((b+0.7)*1.41)),hm] with z hx hz
    obtain ⟨hb,hi⟩ := d.upper_ready hz.1 hz.2
    have he : |z.re|/1.41 ≤ |(w z).re| := by
      simpa only [w,v,sub_re,mul_I_re,ofReal_im,neg_zero,sub_zero] using d.upper_entry hb
    have hi' : |(GI L (w z)).re - (w z).re| < 0.7 := (d.cert.GI_bounds hi).1
    rw [div_le_iff₀ (by norm_num : (0:ℝ) < 1.41)] at he
    rw [abs_sub_comm] at hi'
    linarith only [hx,he,hi',abs_sub_abs_le_abs_sub (w z).re (GI L (w z)).re]
  have hs := ((d.cert.G_end_limits hg).2.inv₀ one_ne_zero).mul ht
  rw [inv_one,one_mul] at hs
  apply hs.congr'
  filter_upwards [hm] with z hz
  obtain ⟨hb,hi⟩ := d.upper_ready hz.1 hz.2
  rw [(extended_upper_deriv d.cert d.p hz.2 hb hi).deriv,d.cert.up_deriv hi,d.cert.GI_deriv hi]

end Data
end TetrationEnergy.Single.Band
