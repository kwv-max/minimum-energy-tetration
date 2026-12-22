import TetrationEnergy.Single.KneserLimit
import TetrationEnergy.Single.Height.RecoverUniform

/-! # Real heights for the single-order minimizers

The limiting speed recovers the normalized real Abel function by integration.
The inverse is taken on the closed unit segment, so the resulting height
statements do not depend on any extension of the Abel function outside it. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open MeasureTheory Set Filter Topology Welding

variable {L M : ℝ} {α : ℝ → ℝ}

/-- The real inverse of the Kneser representative, restricted to inputs
whose heights lie in [−1,0]. -/
def kneserInverse (L : ℝ) : ℝ → ℝ := Function.invFunOn (kneser L) (Icc 0 1)

namespace IsKneserReal

variable (q : IsKneserReal L α) (hl : L = Real.log 2 ∨ L = 1)
include q hl

theorem speed_pos (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : 0 < deriv α 0 / deriv α x :=
  div_pos ((q.data hl).2.2 0 (left_mem_Icc.mpr zero_le_one)) ((q.data hl).2.2 x hx)

theorem speed_bounds : ∃ a b, Speed a b (fun x => deriv α 0 / deriv α x) :=
  Recover.speed_of_continuous (continuousOn_const.div q.analytic.deriv.continuousOn
    (fun x hx => ((q.data hl).2.2 x hx).ne')) (q.speed_pos hl)

/-- Before normalization the full travel time is 1/α′(0). -/
theorem time_eq {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    time (fun t => deriv α 0 / deriv α t) x = (α x + 1) / deriv α 0 := by
  have hd (t : ℝ) (ht : t ∈ uIcc 0 x) :
      HasDerivAt (fun y => α y / deriv α 0) (deriv α t / deriv α 0) t := by
    rw [uIcc_of_le hx.1] at ht
    exact (q.analytic t (Icc_subset_Icc_right hx.2 ht)).differentiableAt.hasDerivAt.div_const _
  have hi := (q.analytic.deriv.continuousOn.div_const (deriv α 0)).mono
    (Icc_subset_Icc_right hx.2)
  simp only [time,inv_div]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hi.intervalIntegrable_of_Icc hx.1),
    (q.data hl).1,← sub_div,sub_neg_eq_add]

theorem recovered_eq :
    EqOn (recoveredAbel (fun x => deriv α 0 / deriv α x)) α (Icc 0 1) := by
  intro x hx
  have hp := (q.data hl).2.2 0 (left_mem_Icc.mpr zero_le_one)
  rw [recoveredAbel,q.time_eq hl hx,q.time_eq hl (right_mem_Icc.mpr zero_le_one),
    (q.data hl).2.1,zero_add,div_div_div_cancel_right₀ hp.ne',div_one,add_sub_cancel_right]

theorem bijective : BijOn α (Icc 0 1) (Icc (-1) 0) := by
  obtain ⟨_,_,hv⟩ := q.speed_bounds hl
  exact (Recover.abel_bijective hv).congr (q.recovered_eq hl)

theorem recovered_inverse_eq :
    EqOn (recoveredInverse (fun x => deriv α 0 / deriv α x))
      (Function.invFunOn α (Icc 0 1)) (Icc (-1) 0) := by
  obtain ⟨_,_,hv⟩ := q.speed_bounds hl
  intro h hh
  have hb := q.bijective hl
  have hm := (Recover.inverse_bijective hv).mapsTo hh
  apply hb.injOn hm (hb.surjOn.mapsTo_invFunOn hh)
  rw [← q.recovered_eq hl hm,(Recover.inverse hv).2 hh,hb.invOn_invFunOn.2 hh]

/-- Any eventually continuous approximation to the speed gives the same
real coordinate and the same inverse in the limit. -/
theorem recover {ι : Type*} {p : Filter ι} [NeBot p] {F : ι → ℝ → ℝ}
    (hc : ∀ᶠ i in p, ContinuousOn (F i) (Icc 0 1))
    (ht : TendstoUniformlyOn F (fun x => deriv α 0 / deriv α x) p (Icc 0 1)) :
    TendstoUniformlyOn (fun i => recoveredAbel (F i)) α p (Icc 0 1) ∧
    TendstoUniformlyOn (fun i => recoveredInverse (F i)) (Function.invFunOn α (Icc 0 1))
      p (Icc (-1) 0) := by
  obtain ⟨h₁,h₂⟩ := Recover.uniform hc ht (q.speed_pos hl)
  exact ⟨h₁.congr_right (q.recovered_eq hl),h₂.congr_right (q.recovered_inverse_eq hl)⟩

theorem recover_near (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n))
    (hm : 0 ≤ M) (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) :
    TendstoUniformlyOn (fun n => recoveredAbel (f n)) α atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun n => recoveredInverse (f n)) (Function.invFunOn α (Icc 0 1))
      atTop (Icc (-1) 0) := by
  apply q.recover hl (Eventually.of_forall fun n => (hf n).2.1)
  simpa only [iteratedDerivWithin_zero] using q.near_jets hl f hf hm hb 0

end IsKneserReal

variable (hl : L = Real.log 2 ∨ L = 1)
include hl

theorem kneser_speed_integral {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (∫ t in (0:ℝ)..x, (kneserSpeed L t)⁻¹) = (kneser L x + 1) / deriv (kneser L) 0 :=
  (kneser_spec hl).time_eq hl hx

theorem kneser_recovered : EqOn (recoveredAbel (kneserSpeed L)) (kneser L) (Icc 0 1) :=
  (kneser_spec hl).recovered_eq hl

theorem kneser_inverse_recovered :
    EqOn (recoveredInverse (kneserSpeed L)) (kneserInverse L) (Icc (-1) 0) :=
  (kneser_spec hl).recovered_inverse_eq hl

theorem kneser_inverse :
    BijOn (kneserInverse L) (Icc (-1) 0) (Icc 0 1) ∧
    InvOn (kneserInverse L) (kneser L) (Icc 0 1) (Icc (-1) 0) ∧
    ContinuousOn (kneserInverse L) (Icc (-1) 0) := by
  obtain ⟨_,_,hv⟩ := (kneser_spec hl).speed_bounds hl
  exact ⟨(Recover.inverse_bijective hv).congr (kneser_inverse_recovered hl),
    ((kneser_spec hl).bijective hl).invOn_invFunOn,
    (Recover.inverse_continuous hv).congr (kneser_inverse_recovered hl).symm⟩

theorem kneser_inverse_ends : kneserInverse L (-1) = 0 ∧ kneserInverse L 0 = 1 := by
  have h := (kneser_inverse hl).2.1.1
  have hd := (kneser_spec hl).data hl
  exact ⟨by simpa only [hd.1] using h (left_mem_Icc.mpr zero_le_one),
    by simpa only [hd.2.1] using h (right_mem_Icc.mpr zero_le_one)⟩

/-- The positive lower bound and the finite upper bound are independent of n. -/
theorem minimum_speed_bounds :
    ∃ a b, Speed a b (kneserSpeed L) ∧ ∀ᶠ n in atTop, Speed a b (minimumSequence L n) := by
  have hm := minimumSequence_minimizes (certificate_of_base hl).root.Lpos
  exact Recover.common_bounds (Eventually.of_forall fun n => (hm n).1.2.1)
    (kneser_uniform hl) ((kneser_spec hl).speed_pos hl)

theorem minimum_positive :
    ∃ a > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, a ≤ minimumSequence L n x := by
  obtain ⟨a,_,hv,he⟩ := minimum_speed_bounds hl
  exact ⟨a,hv.pos,he.mono fun _ h => h.lower⟩

theorem minimum_inverse_spec : ∀ᶠ n in atTop,
    BijOn (recoveredInverse (minimumSequence L n)) (Icc (-1) 0) (Icc 0 1) ∧
    InvOn (recoveredInverse (minimumSequence L n)) (recoveredAbel (minimumSequence L n))
      (Icc 0 1) (Icc (-1) 0) ∧
    ContinuousOn (recoveredInverse (minimumSequence L n)) (Icc (-1) 0) := by
  obtain ⟨_,_,_,he⟩ := minimum_speed_bounds hl
  exact he.mono fun _ h =>
    ⟨Recover.inverse_bijective h,Recover.inverse h,Recover.inverse_continuous h⟩

theorem minimum_recovers :
    TendstoUniformlyOn (fun n => recoveredAbel (minimumSequence L n))
      (kneser L) atTop (Icc 0 1) ∧
    TendstoUniformlyOn (fun n => recoveredInverse (minimumSequence L n))
      (kneserInverse L) atTop (Icc (-1) 0) := by
  have hm := minimumSequence_minimizes (certificate_of_base hl).root.Lpos
  exact (kneser_spec hl).recover hl (Eventually.of_forall fun n => (hm n).1.2.1) (kneser_uniform hl)

theorem minimum_abel_uniform :
    TendstoUniformlyOn (fun n => recoveredAbel (minimumSequence L n))
      (kneser L) atTop (Icc 0 1) :=
  (minimum_recovers hl).1

theorem minimum_inverse_uniform :
    TendstoUniformlyOn (fun n => recoveredInverse (minimumSequence L n))
      (kneserInverse L) atTop (Icc (-1) 0) :=
  (minimum_recovers hl).2

end TetrationEnergy.Single

