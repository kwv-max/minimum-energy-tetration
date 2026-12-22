import TetrationEnergy.Single.Orbit.OrbitLog

/-!
# Descending to a representative at the ends

At a large real part, solving the seam equation backwards is a contraction
on a closed ball. Moving backwards strictly increases the absolute real
part, so the same estimate applies at every subsequent step.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology Metric
open scoped Real NNReal

variable {L T : ℝ} {σ ψ D : ℂ → ℂ} {z w : ℂ}

theorem inverse_far (h : Certificate L) (ht : 5.5 < |w.re|) :
    ∃ z, 3 ≤ |z.re| ∧ advance L z = w := by
  let c := w - (θ L:ℂ)*I
  let A := closedBall c 0.42
  let f := fun z => c - (G L z - z)
  have hA (z : ℂ) (hz : z ∈ A) : 3 ≤ |z.re| := by
    have hb : ‖z-c‖ ≤ 0.42 := by rwa [← dist_eq_norm]
    have hh := (abs_re_le_norm _).trans hb
    have he : c.re = w.re := by simp [c]
    rw [sub_re,he,abs_sub_comm] at hh
    have hp := norm_sub_norm_le w.re z.re
    simp only [Real.norm_eq_abs] at hp
    linarith only [ht,hh,hp]
  have hm : MapsTo f A A := by
    intro z hz
    change dist (c - (G L z - z)) c ≤ 0.42
    rw [dist_eq_norm,sub_right_comm,sub_self,zero_sub,norm_neg]
    exact (h.G_end_bounds (hA z hz)).1.le
  let k : ℝ≥0 := ⟨0.1,by norm_num⟩
  have hc : ContractingWith k (hm.restrict f A A) := by
    refine ⟨show (0.1:ℝ) < 1 by norm_num,hm.lipschitzOnWith_iff_restrict.mp ?_⟩
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro x hx y hy
    rw [dist_eq_norm,dist_eq_norm]
    unfold f
    rw [sub_sub_sub_cancel_left,norm_sub_rev]
    exact end_convex_bound h (convex_closedBall c 0.42) hA hx hy
  have hz : c ∈ A := mem_closedBall_self (by norm_num)
  obtain ⟨z,hm',he,-⟩ := ContractingWith.exists_fixedPoint' isClosed_closedBall.isComplete
    hm hc hz (edist_ne_top _ _)
  change w - (θ L:ℂ)*I - (G L z - z) = z at he
  exact ⟨z,hA z hm',by unfold advance; linear_combination -he⟩

theorem advance_towards (h : Certificate L) (ht : 3 ≤ |z.re|) :
    |(advance L z).re| < |z.re| := by
  have hp := (abs_re_le_norm _).trans_lt (h.G_ends ht).1
  rw [add_re,sub_re,ofReal_re] at hp
  rw [advance_re]
  have he := Gluing.exp_end ht
  rcases le_total 0 z.re with hr|hr
  · rw [abs_of_nonneg hr] at ht ⊢
    rw [Real.sign_of_pos (by linarith : 0 < z.re),one_mul] at hp
    rw [abs_of_nonneg hr] at hp he
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hp
    exact abs_lt.mpr ⟨by linarith only [h₁,he,h.ell.2,ht],by linarith only [h₂,he,h.ell.1]⟩
  · rw [abs_of_nonpos hr] at ht ⊢
    rw [Real.sign_of_neg (by linarith : z.re < 0),neg_one_mul] at hp
    rw [abs_of_nonpos hr] at hp he
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hp
    exact abs_lt.mpr ⟨by linarith only [h₁,he,h.ell.1],by linarith only [h₂,he,h.ell.2,ht]⟩

theorem predecessor_far (h : Certificate L) (ht : 5.5 < |w.re|) :
    ∃ z, advance L z = w ∧ |w.re| < |z.re| ∧ |z.re| < |w.re| + 0.42 ∧
      ‖deriv (G L) z‖ ≤ Real.exp 0.1 := by
  obtain ⟨z,hz,rfl⟩ := inverse_far h ht
  refine ⟨z,rfl,advance_towards h hz,?_,?_⟩
  · have hm := norm_sub_norm_le z.re (advance L z).re
    simp only [Real.norm_eq_abs] at hm
    rw [abs_sub_comm] at hm
    linarith only [hm,(advance_end h hz).2.2]
  · have hm := norm_le_norm_sub_add (deriv (G L) z) 1
    rw [norm_one] at hm
    linarith only [hm,(h.G_ends hz).2,Gluing.exp_end hz,Real.add_one_le_exp 0.1]

/-- Distance to the upper boundary is now at least 0.1. The lower
boundary is still far away because the full width exceeds 3.3. -/
def Hit (σ : ℂ → ℂ) (T : ℝ) (z : ℂ) : Prop :=
  5.5 < |z.re| ∧ -2.4 ≤ excess σ T z ∧ excess σ T z ≤ -0.1

def allowance (z : ℂ) := 0.15 * |z.re| + 2

namespace Shape
variable (s : Shape L T σ)
include s

theorem ceiling_lower (r : ℝ) : θ L - 0.13 * |r| < profile σ r T := by
  have hc := (s.center_band 0 (by norm_num)).2.2
  have ht := (abs_le.mp (s.ceiling_le r 0)).1
  rw [sub_zero] at ht
  linarith only [hc,ht]

theorem descent_one (hw : w ∈ basin L) (ht : 5.5 < |w.re|) (hh : -0.1 < excess σ T w) :
    ∃ z, advance L z = w ∧ z ∈ basin L ∧ z.im < 0 ∧
      5.5 < |z.re| ∧ |z.re| < |w.re| + 0.42 ∧
      -2.4 ≤ excess σ T z ∧ excess σ T z + 0.92 < excess σ T w ∧
      ‖deriv (G L) z‖ ≤ Real.exp 0.1 := by
  obtain ⟨z,hz,hr,hg,hd⟩ := predecessor_far s.certificate ht
  have hr' := ht.trans hr
  have hm : z ∈ zone := Or.inr (by linarith only [hr'])
  have hn : z.im < 0 := by
    by_contra! hi
    have hs := advance_above s.certificate hm hi
    rw [hz] at hs
    exact hw.1.not_ge hs
  have he := s.advance_excess_end (z := z) (by linarith only [hr'])
  rw [hz] at he
  have hl : -2.4 ≤ excess σ T z := by linarith only [he.2,hh]
  refine ⟨z,hz,⟨hn.trans s.certificate.root.angle.1,Or.inr ?_⟩,hn,hr',hg,hl,he.1,hd⟩
  unfold excess at hl
  linarith only [hl,s.ceiling_lower z.re,s.certificate.theta.1]

theorem descent_steps (p : Sewing L ψ D) (n : ℕ) (hw : w ∈ basin L)
    (ht : 5.5 < |w.re|) (hl : -2.4 ≤ excess σ T w)
    (hh : excess σ T w ≤ 0.92 * n - 0.1) :
    ∃ v ∈ basin L, Hit σ T v ∧ |v.re| ≤ |w.re| + 0.42 * n ∧
      landing L v = landing L w ∧
      ‖deriv (low L ψ) v‖ ≤ ‖deriv (low L ψ) w‖ * Real.exp (0.1 * n) := by
  induction n generalizing w with
  | zero =>
    simp only [Nat.cast_zero,mul_zero,zero_sub,add_zero,Real.exp_zero,mul_one] at hh ⊢
    exact ⟨w,hw,⟨ht,hl,hh⟩,le_rfl,rfl,le_rfl⟩
  | succ n ih =>
    rw [Nat.cast_succ] at hh ⊢
    rcases le_or_gt (excess σ T w) (-0.1) with hb|hb
    · refine ⟨w,hw,⟨ht,hl,hb⟩,le_add_of_nonneg_right (by positivity),rfl,?_⟩
      exact le_mul_of_one_le_right (norm_nonneg _) (Real.one_le_exp_iff.mpr (by positivity))
    obtain ⟨z,hz,hm,hn,hr,hg,hb',he,hd⟩ := s.descent_one hw ht hb
    obtain ⟨v,hv,hhit,hv',hw',ha⟩ := ih hm hr hb' (by linarith only [hh,he])
    refine ⟨v,hv,hhit,by linarith only [hv',hg],?_,?_⟩
    · rw [hw',landing_next s.certificate hm hn,hz]
    · rw [p.low_slope s.certificate hm hn,hz,norm_mul] at ha
      apply ha.trans
      rw [mul_add,mul_one,Real.exp_add,mul_comm (Real.exp _),← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hd (norm_nonneg _))
        (Real.exp_pos _).le

theorem descent (p : Sewing L ψ D) (hw : w ∈ half L) (ht : 5.5 < |w.re|) :
    ∃ v ∈ basin L, Hit σ T v ∧ |v.re| ≤ |w.re| + 0.42 * allowance w ∧
      landing L v = w ∧ ‖deriv (low L ψ) v‖ ≤ ‖D w‖ * Real.exp (0.1 * allowance w) := by
  let q := 0.15 * |w.re| + 1
  have hn : q ≤ (⌈q⌉₊:ℝ) := Nat.le_ceil q
  have hn' : (⌈q⌉₊:ℝ) ≤ allowance w := (Nat.ceil_lt_add_one (by unfold q; positivity : 0 ≤ q)).le.trans
    (by unfold allowance q; linarith)
  have hl : -2.4 ≤ excess σ T w := by
    unfold excess
    linarith only [hw.1,s.ceiling w.re,s.certificate.theta.2]
  have hh : excess σ T w ≤ 0.92 * (⌈q⌉₊:ℝ) - 0.1 := by
    unfold q at hn ⊢
    unfold excess
    linarith only [hn,ht,hw.2,s.ceiling_lower w.re]
  obtain ⟨v,hv,hhit,hv',hw',ha⟩ := s.descent_steps p ⌈q⌉₊ (half_basin L hw) ht hl hh
  refine ⟨v,hv,hhit,by linarith only [hv',hn'],hw'.trans (landing_self s.certificate hw),?_⟩
  rw [(p.low_deriv_half s.certificate hw).deriv] at ha
  exact ha.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith only [hn']))
    (norm_nonneg _))

end Shape
end TetrationEnergy.Single.Orbit
