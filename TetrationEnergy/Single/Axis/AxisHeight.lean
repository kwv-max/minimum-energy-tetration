import TetrationEnergy.Single.Axis.AxisComparison

/-! Bounds for the translated height and span. The interval used to test
the lower span is fixed at the smallest admissible height. This follows
from monotonicity of the inverse density under translation. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Axis
open Real Set MeasureTheory

structure Valid (L : ℝ) (p : Parameters) : Prop where
  rate : 0 < p.rate
  drift : 0 ≤ p.drift
  height : 0 ≤ p.hL ∧ p.hL ≤ p.hU ∧ p.hU ≤ 0.8
  width : 0 ≤ 2*p.TL-p.hU ∧ 2*p.TL-p.hL ≤ π
  hLow : (exp (p.rate*π)-1)/p.rate + p.hL < exp p.lo * π
  hHigh : bottomCap p.drift p.hU < exp p.lo * (π-θ L)
  tLow : (exp (p.rate*(2*p.TL-p.hL))-1)/p.rate + p.hL < exp p.lo * (2*θ L)
  tHigh : exp p.hi * (2*θ L) < 2*p.TU - p.rate*p.hU^2/2
  dLow : p.dL ≤ exp (p.lo+p.drift*p.hL)
  dHigh : exp (p.hi+p.rate*p.hU) ≤ p.dU
  floor : p.floor ≤ exp (p.lo-p.rate*(2*p.TU-p.hL))

variable {L h T d₀ κ s₁ : ℝ} {F : ℝ → ℝ} {p : Parameters}

namespace Data

theorem height_bounds (D : Data L F h T d₀ κ s₁) (H : Control p F) (V : Valid L p) :
    h ∈ Ioo p.hL p.hU := by
  obtain ⟨hp,hq,hr⟩ := V.height
  have hu : p.hU ≤ π := by linarith only [hr,pi_gt_three]
  constructor
  · by_contra! hh
    have ht := H.enlarge (a := 0) le_rfl le_rfl D.height.1
      (add_le_add_right hh π) (by linarith only [hq,hu])
    rw [show travel F 0 (π+h) = π from D.top] at ht
    have hm := H.top_bound V.rate V.drift (right_mem_Icc.mpr pi_pos.le) ⟨hp,hq.trans hu⟩
    rw [sub_self] at hm
    exact V.hLow.not_ge ((mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans hm)
  · by_contra! hh
    have ht := H.enlarge (add_nonneg pi_pos.le (hp.trans hq)) (add_le_add_right hh π)
      D.height.2 le_rfl le_rfl
    rw [show travel F (π+h) (2*π) = π-θ L from D.bottom] at ht
    exact V.hHigh.not_ge ((mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans
      (H.bottom_bound ⟨hp.trans hq,hu⟩))

private theorem span_low (D : Data L F h T d₀ κ s₁) (H : Control p F)
    (V : Valid L p) (hh : p.hL < h) : p.TL < T := by
  by_contra! ht
  obtain ⟨hp,hq,hr⟩ := V.height
  have hu : p.hL ≤ π := by linarith only [hq,hr,pi_gt_three]
  have hw : 2*p.TL-p.hL ∈ Icc 0 π :=
    ⟨by linarith only [hq,V.width.1],V.width.2⟩
  have ha : 0 ≤ π-(2*p.TL-p.hL) := sub_nonneg.mpr hw.2
  have hb : π-(2*p.TL-p.hL) ≤ π+p.hL-2*T := by linarith only [ht]
  have hc : π+p.hL-2*T ≤ π+p.hL := sub_le_self _ D.span.1
  have hs := H.shift (ha.trans hb) hc (sub_nonneg.mpr hh.le)
    (by linarith only [D.height.2])
  rw [show π+p.hL-2*T+(h-p.hL) = π+h-2*T by ring,
    show π+p.hL+(h-p.hL) = π+h by ring,
    show travel F (π+h-2*T) (π+h) = 2*θ L from D.across] at hs
  have hk := H.enlarge ha hb hc le_rfl (by linarith only [hu])
  exact V.tLow.not_ge ((mul_le_mul_of_nonneg_left (hs.trans hk) (exp_pos _).le).trans
    (H.top_bound V.rate V.drift hw ⟨hp,hu⟩))

theorem span_bounds (D : Data L F h T d₀ κ s₁) (H : Control p F) (V : Valid L p) :
    T ∈ Ioo p.TL p.TU := by
  have hh := D.height_bounds H V
  have ht := D.span_low H V hh.1
  refine ⟨ht,?_⟩
  have hw : 2*T-h ∈ Icc 0 π :=
    ⟨by linarith only [ht,V.width.1,hh.2],by linarith only [D.span.2]⟩
  have hp := V.height.1.trans hh.1.le
  have hk := H.cross_bound hw ⟨hp,hh.2.le.trans V.height.2.2⟩
  rw [show π-(2*T-h) = π+h-2*T by ring,
    show travel F (π+h-2*T) (π+h) = 2*θ L from D.across] at hk
  have he := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp hh.2.le 2) V.rate.le
  linarith only [he,hk,V.tHigh]

theorem derivative_bounds (D : Data L F h T d₀ κ s₁) (H : Control p F) (V : Valid L p) :
    d₀ ∈ Icc p.dL p.dU := by
  have hh := D.height_bounds H V
  have hp : π ≤ π+h := le_add_of_nonneg_right (V.height.1.trans hh.1.le)
  rw [D.derivative]
  constructor
  · apply V.dLow.trans
    apply exp_le_exp.mpr
    linarith only [H.right (π+h) ⟨hp,D.height.2⟩,mul_le_mul_of_nonneg_left hh.1.le V.drift]
  · apply le_trans _ V.dHigh
    apply exp_le_exp.mpr
    have hl : π+h ≤ π+0.8 := add_le_add_right (hh.2.le.trans V.height.2.2) _
    linarith only [H.short (π+h) ⟨hp,hl⟩,mul_le_mul_of_nonneg_left hh.2.le V.rate.le]

end Data

end TetrationEnergy.Single.Fixed.Axis

