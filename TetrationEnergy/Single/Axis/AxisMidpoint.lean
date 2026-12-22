import TetrationEnergy.Single.Axis.AxisHeight

/-! The central inverse value. The comparison uses the lower bound for
the derivative on this axis segment, which is sharper than the global
real-part bound used off the axis. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Fixed.Axis
open Real Set MeasureTheory

variable {L h T d₀ κ s₁ : ℝ} {F : ℝ → ℝ} {p : Parameters}

namespace Data

theorem derivative_floor (D : Data L F h T d₀ κ s₁) (H : Control p F) (V : Valid L p)
    {y : ℝ} (hy : y ∈ Icc (π+h-2*T) (π+h)) :
    p.floor ≤ exp (F y) := by
  have hh := D.height_bounds H V
  have ht := D.span_bounds H V
  have ha := sub_nonneg.mpr D.span.2
  have hb : π+h-2*T ≤ π := by linarith only [ht.1,hh.2,V.width.1]
  have hc := (H.left _ ⟨ha,hb⟩).1
  have hd := H.mono ⟨ha,hb.trans (by linarith only [pi_pos])⟩
    ⟨ha.trans hy.1,hy.2.trans D.height.2⟩ hy.1
  apply V.floor.trans
  apply exp_le_exp.mpr
  linarith only [hc,hd,mul_le_mul_of_nonneg_left ht.2.le V.rate.le,
    mul_le_mul_of_nonneg_left hh.1.le V.rate.le]

theorem midpoint_bounds (D : Data L F h T d₀ κ s₁) (H : Control p F) (V : Valid L p) :
    2*θ L*p.floor ≤ (s₁-π)*(p.floor+p.dU) ∧ s₁ ≤ π+θ L := by
  have ht : 0 ≤ T := by linarith only [D.span.1]
  have ha := sub_nonneg.mpr D.span.2
  have hb : π+h-2*T ≤ π+h-T := by linarith only [ht]
  have hc : π+h-T ≤ π+h := sub_le_self _ ht
  have hd := hc.trans D.height.2
  have he : travel F (π+h-T) (π+h) = s₁-π := D.half
  have hg : travel F (π+h-2*T) (π+h-T) + travel F (π+h-T) (π+h) = 2*θ L :=
    (H.split ha hb hc D.height.2).trans D.across
  constructor
  · have hm : p.floor * travel F (π+h-2*T) (π+h-T) ≤ T := by
      have hi := H.integrable ha hb hd
      have hk : (∫ _ in π+h-2*T..π+h-T, (1:ℝ)) = T := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        ring
      apply le_trans _ hk.le
      rw [travel,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hb (hi.const_mul _) intervalIntegrable_const
      intro y hy
      have hv := D.derivative_floor H V ⟨hy.1,hy.2.trans hc⟩
      rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _),one_mul]
      exact hv
    have hn : T ≤ p.dU * travel F (π+h-T) (π+h) := by
      have hi := H.integrable (ha.trans hb) hc D.height.2
      have hk : (∫ _ in π+h-T..π+h, (1:ℝ)) = T := by
        rw [intervalIntegral.integral_const,smul_eq_mul]
        ring
      refine hk.ge.trans ?_
      rw [travel,← intervalIntegral.integral_const_mul]
      apply intervalIntegral.integral_mono_on hc intervalIntegrable_const (hi.const_mul _)
      intro y hy
      have hv := H.mono ⟨(ha.trans hb).trans hy.1,hy.2.trans D.height.2⟩ D.height hy.2
      have hu := (D.derivative_bounds H V).2
      rw [D.derivative] at hu
      rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _),one_mul]
      exact (exp_le_exp.mpr hv).trans hu
    rw [he] at hn hg
    linarith only [hm,hn,congrArg (fun x : ℝ => x*p.floor) hg]
  · have hs := H.shift ha hb ht (by linarith only [D.height.2])
    rw [show π+h-2*T+T = π+h-T by ring,show π+h-T+T = π+h by ring,he] at hs
    rw [he] at hg
    linarith only [hg,hs]

end Data

end TetrationEnergy.Single.Fixed.Axis

