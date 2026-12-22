import TetrationEnergy.Single.RealFixed.Interpolation.Odds

/-! Exponential iteration expands log odds, with a uniform lower Lipschitz constant at the seed. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x y a b : ℝ}

theorem odds_lipschitz (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (h : x ≤ y) :
    4*(y-x) ≤ (b-a)*(odds a y b - odds a x b) := by
  rcases h.eq_or_lt with h|h
  · rw [h,sub_self,sub_self,mul_zero,mul_zero]
  have hv (t : ℝ) (ht : t ∈ Icc x y) :
      HasDerivAt (fun v => odds a v b) (1/(t-a)+1/(b-t)) t := by
    have ha := sub_pos.mpr (hx.1.trans_le ht.1)
    have hb := sub_pos.mpr (ht.2.trans_lt hy.2)
    have hh := hasDerivAt_id' t
    have hd := ((hh.sub_const a).log ha.ne').sub ((hh.const_sub b).log hb.ne')
    rw [neg_div,sub_neg_eq_add] at hd
    exact hd
  obtain ⟨t,ht,he⟩ := exists_deriv_eq_slope (fun v => odds a v b) h
    (fun z hz => (hv z hz).continuousAt.continuousWithinAt)
    (fun z hz => (hv z (Ioo_subset_Icc_self hz)).differentiableAt.differentiableWithinAt)
  rw [(hv t (Ioo_subset_Icc_self ht)).deriv] at he
  have ha := sub_pos.mpr (hx.1.trans ht.1)
  have hb := sub_pos.mpr (ht.2.trans hy.2)
  have hu : 4 ≤ (b-a)*(1/(t-a)+1/(b-t)) := by
    field_simp
    nlinarith only [sq_nonneg ((t-a)-(b-t))]
  rw [he,← mul_div_assoc] at hu
  exact (le_div_iff₀ (sub_pos.mpr h)).mp hu

theorem odds_expands (hL : 0 < L) (hx : x ∈ Ioo a b) (hy : y ∈ Ioo a b) (h : x ≤ y) :
    odds a y b - odds a x b ≤
      odds (step L a) (step L y) (step L b) - odds (step L a) (step L x) (step L b) := by
  rw [odds_step hL hy.1 hy.2,odds_step hL hx.1 hx.2]
  have h₁ := bend_mono (mul_pos hL (sub_pos.mpr hx.1))
    (mul_le_mul_of_nonneg_left (sub_le_sub_right h a) hL.le)
  have h₂ := bend_mono (mul_pos hL (sub_pos.mpr hy.2))
    (mul_le_mul_of_nonneg_left (sub_le_sub_left h _) hL.le)
  linarith only [h₁,h₂]

end TetrationEnergy.Single.RealFixed
