import TetrationEnergy.Single.Slit.SlitBasic

/-!
# Stability of signed iterates at the upper fixed point

The divided difference controls each map on a disk about its fixed
point. The hypothesis on the final error keeps every earlier iterate
in that disk, so the same estimate can be used at every step.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Metric Fixed

variable {L : ℝ} {f : ℂ → ℂ} {p d : ℂ}

private theorem local_step (hp : f p = p) (hd : HasDerivAt f d p)
    (hb : ‖d‖ < Real.exp (1/2)) :
    ∃ r > (0:ℝ), ∀ x : ℂ, ‖x-p‖ < r → ‖f x-p‖ ≤ Real.exp (1/2) * ‖x-p‖ := by
  have h : ‖dslope f p p‖ < Real.exp (1/2) := by rwa [dslope_same,hd.deriv]
  have hc := (continuousAt_dslope_same.mpr hd.differentiableAt).norm
  obtain ⟨r,hr,he⟩ := Metric.eventually_nhds_iff_ball.mp (hc.eventually (gt_mem_nhds h))
  refine ⟨r,hr,fun x hx => ?_⟩
  have hu := sub_smul_dslope f p x
  rw [hp] at hu
  rw [← hu,norm_smul,mul_comm]
  exact mul_le_mul_of_nonneg_right (he x (by rwa [mem_ball,dist_eq_norm])).le (norm_nonneg _)

private theorem iterate_nat (hp : f p = p) (hd : HasDerivAt f d p)
    (hb : ‖d‖ < Real.exp (1/2)) :
    ∃ r > (0:ℝ), ∀ (k : ℕ) (x : ℂ), Real.exp ((k:ℝ)/2) * ‖x-p‖ < r →
      ‖f^[k] x-p‖ ≤ Real.exp ((k:ℝ)/2) * ‖x-p‖ := by
  obtain ⟨r,hr,hs⟩ := local_step hp hd hb
  refine ⟨r,hr,?_⟩
  intro k x
  induction k with
  | zero => simp
  | succ k ih =>
    intro hx
    have hle : Real.exp ((k:ℝ)/2) * ‖x-p‖ < r :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr
        (by rw [Nat.cast_succ]; linarith)) (norm_nonneg _)) hx
    have hh := ih hle
    rw [Function.iterate_succ_apply',Nat.cast_succ,
      show ((k:ℝ)+1)/2 = 1/2 + (k:ℝ)/2 by ring,Real.exp_add,mul_assoc]
    exact (hs _ (hh.trans_lt hle)).trans (mul_le_mul_of_nonneg_left hh (Real.exp_pos _).le)

theorem iterate_bound (h : Certificate L) :
    ∃ r > (0:ℝ), ∀ (n : ℤ) (x : ℂ), Real.exp (|(n:ℝ)|/2) * ‖x-P L‖ < r →
      ‖iterate L n x-P L‖ ≤ Real.exp (|(n:ℝ)|/2) * ‖x-P L‖ := by
  have hnorm : ‖(L:ℂ)*P L‖ = Real.exp (ℓ L) := by
    rw [← h.root.exp_lambda,Complex.norm_exp]; rfl
  have hf : HasDerivAt (forward L) ((L:ℂ)*P L) (P L) := h.derivative_at_fixed
  have hf' : ‖(L:ℂ)*P L‖ < Real.exp (1/2) := by
    rw [hnorm,Real.exp_lt_exp]; linarith [h.ell.2]
  have hp : backward L (P L) = P L := by
    rw [backward,h.root.log_point,mul_div_cancel_left₀ _
      (Complex.ofReal_ne_zero.mpr h.root.Lpos.ne')]
  have hb : HasDerivAt (backward L) ((L:ℂ)*P L)⁻¹ (P L) := by
    have hs : P L ∈ Complex.slitPlane := Or.inl h.m_range.1
    refine ((Complex.hasDerivAt_log hs).div_const (L:ℂ)).congr_deriv ?_
    rw [div_eq_mul_inv,mul_inv_rev]
  have hb' : ‖((L:ℂ)*P L)⁻¹‖ < Real.exp (1/2) := by
    rw [norm_inv,hnorm,← Real.exp_neg,Real.exp_lt_exp]; linarith [h.ell.1]
  obtain ⟨r,hr,hr'⟩ := iterate_nat (f := forward L) h.root.fixed hf hf'
  obtain ⟨s,hs,hs'⟩ := iterate_nat hp hb hb'
  refine ⟨min r s,lt_min hr hs,?_⟩
  intro n x
  obtain ⟨k,rfl | rfl⟩ := n.eq_nat_or_neg
  · rw [Int.cast_natCast,abs_of_nonneg (Nat.cast_nonneg _),int_nonneg]
    exact fun h => hr' k x (lt_min_iff.mp h).1
  · rw [Int.cast_neg,Int.cast_natCast,abs_neg,abs_of_nonneg (Nat.cast_nonneg _),int_neg]
    exact fun h => hs' k x (lt_min_iff.mp h).2

end TetrationEnergy.Single.Slit
