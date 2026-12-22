import TetrationEnergy.Single.Band.BandDerivative
import TetrationEnergy.Single.Seams.SignWeldValues

/-! Common scalar margins and the actual derivative bounds of the
normalized, basic strip. We retain a 0.01 buffer beyond the slab so
that analyticity holds also at its outer edges. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Weld Warp Fixed
open scoped Real ComplexConjugate

structure Data (L : ℝ) (u : Cb) (c T A : ℝ) : Prop where
  cert : Certificate L
  p : Outside L u c
  center : χ L u c (point 0 (π+2*θ L)) = point 0 (π+2*T)
  T_range : T ∈ Ioo (0:ℝ) π
  A_range : A ∈ Icc (0:ℝ) 0.098
  core : tau u c 0+A*8.5+0.01 < T
  height : tau u c 0+0.54 < T
  upper_height : T - tau u c 0 < 0.89*1.14
  above : T+0.01-tau u c 0 < 0.73*θ L * 1.14
  below : π+tau u c 0+A*4.2-T+0.01 < 2.43*1.14
  slant : Slant A u
  bounds : ∀ w ∈ flat (θ L) (2*π),
    1.14 ≤ (deriv (χ L u c) w).re ∧ ‖deriv (χ L u c) w‖ ≤ 1.40 ∧
    |(deriv (χ L u c) w).im| ≤ A*(deriv (χ L u c) w).re

variable {u : Cb} {c T : ℝ}

theorem two_data (p : Outside (Real.log 2) u c) (hh : tau u c 0 ∈ Icc 0.569 0.659)
    (ht : T ∈ Icc 1.294 1.319)
    (hc : χ (Real.log 2) u c (point 0 (π+2*θ (Real.log 2))) = point 0 (π+2*T)) :
    Data (Real.log 2) u c T 0.0594 := by
  refine ⟨two,p,hc,?_,by norm_num,?_,?_,?_,?_,?_,(tight_two p.solved).slant,?_⟩
  · constructor <;> linarith only [ht.1,ht.2,Real.pi_gt_three]
  · linarith only [hh.2,ht.1]
  · linarith only [hh.2,ht.1]
  · linarith only [hh.1,ht.2]
  · linarith only [hh.1,ht.2,two.theta.1]
  · linarith only [hh.2,ht.1,Real.pi_lt_d4]
  · intro w hw
    obtain ⟨hr,hn⟩ := p.strip_two.deriv_range w hw
    exact ⟨hr,hn.trans (by norm_num),p.strip_two.slant w hw⟩

theorem e_data (p : Outside 1 u c) (hh : tau u c 0 ∈ Icc 0.706 0.792)
    (ht : T ∈ Icc 1.649 1.713)
    (hc : χ 1 u c (point 0 (π+2*θ 1)) = point 0 (π+2*T)) :
    Data 1 u c T 0.0974 := by
  refine ⟨e,p,hc,?_,by norm_num,?_,?_,?_,?_,?_,(tight_e p.solved).slant,?_⟩
  · constructor <;> linarith only [ht.1,ht.2,Real.pi_gt_three]
  · linarith only [hh.2,ht.1]
  · linarith only [hh.2,ht.1]
  · linarith only [hh.1,ht.2]
  · linarith only [hh.1,ht.2,e_bracket.theta.lo]
  · linarith only [hh.2,ht.1,Real.pi_lt_d4]
  · intro w hw
    obtain ⟨hr,hn⟩ := p.strip_e.deriv_range w hw
    exact ⟨le_trans (by norm_num) hr,hn,p.strip_e.slant w hw⟩

namespace Data
variable {L A : ℝ} (d : Data L u c T A)
include d

theorem tau_lower (x : ℝ) : tau u c 0 ≤ tau u c x := d.p.solved.tau_ge d.cert c x

theorem tau_upper (x : ℝ) : tau u c x ≤ tau u c 0+A*|x| := by
  let t := parameter (path u) x
  have hp : (path u t).re = x := (path_seam d.p.solved.1).parameter_spec _
  have h₀ : path u 0 = 0 := by simp [path]
  have hs : |(path u t).im| ≤ A*|x| := by
    rcases le_total 0 t with ht|ht
    · have hh := d.slant.inc ht
      rw [h₀,sub_zero,hp] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (le_abs_self _) d.A_range.1)
    · have hh := d.slant.inc ht
      rw [h₀,zero_sub,neg_im,neg_re,hp,abs_neg] at hh
      exact hh.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) d.A_range.1)
  have ht₀ : parameter (path u) 0 = 0 := by
    simpa only [h₀,zero_re] using (path_seam d.p.solved.1).parameter_left 0
  unfold tau move bottom
  rw [ht₀,h₀,zero_im]
  unfold t at hs
  linarith only [(abs_le.mp hs).2]

theorem tau_core {x : ℝ} (hx : |x| ≤ 8.5) : tau u c x+0.01 < T := by
  linarith only [d.tau_upper x,d.core,mul_le_mul_of_nonneg_left hx d.A_range.1]

theorem basic_re {z : ℂ} (hz : z ∈ base u c) :
    1.14*|(Φ L u c z).re| ≤ |z.re| ∧ |z.re| ≤ 1.40*|(Φ L u c z).re| := by
  refine d.p.vert.compare_re d.p.edges (by norm_num)
    (fun w hw => (d.bounds w hw).1) (fun w hw => (d.bounds w hw).2.1) ?_ hz
  intro s hs
  have hh := d.p.reflect (point 0 s) (point_closedFlat.mpr hs)
  rw [show -conj (point 0 s) = point 0 s by apply Complex.ext <;> simp] at hh
  have he := congrArg Complex.re hh
  rw [neg_re,conj_re] at he
  change (χ L u c (point 0 s)).re = 0
  linarith only [he]

theorem basic_im {z : ℂ} (hz : z ∈ base u c) :
    (Φ L u c z).im ∈ Icc (θ L) (2*π) ∧
    (Φ L u c z).im - θ L ≤ gap u c z / 1.14 ∧
    2*π - (Φ L u c z).im ≤ (2*π-gap u c z)/1.14 := by
  have ho := (d.p.vert.ordered z.re).le
  have hv {y r : ℝ} := d.p.vert.vertical_gap_upper d.p.edges (d := 1.14) (by norm_num)
    (fun w hw => (d.bounds w hw).1) (x := z.re) (y := y) (u := r)
  have ha := hv (left_mem_Icc.mpr ho) hz hz.1
  have hb := hv hz (right_mem_Icc.mpr ho) hz.2
  rw [(d.p.edges z.re).1,vertical,point_parts] at ha
  rw [(d.p.edges z.re).2,vertical,point_parts,upper] at hb
  exact ⟨d.p.vert.maps_closed d.p.edges hz,ha,hb.trans_eq (by rw [gap];ring)⟩

end Data
end TetrationEnergy.Single.Band
