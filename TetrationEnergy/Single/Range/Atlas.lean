import TetrationEnergy.Single.Range.Margin
import TetrationEnergy.Single.General.InsideAbel
import TetrationEnergy.Single.Seams.SignWeldAtlas
import TetrationEnergy.Single.KneserLimit
import TetrationEnergy.Single.Problem

/-!
# From a welded shape and endpoint estimates to uniform convergence

The geometric construction and the scalar bounds are separate hypotheses.
The interior sewing fixes the intrinsic Abel derivative on the real segment.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Filter Fixed Weld Orbit

variable {L c M : ℝ} {u v : Cb} {a : ℝ → ℝ}
/-- The inner welding may be any solution at the certified base. -/
theorem stripAtlas (_p : Outside L u c)
    (s : Shape L (spanT L u c) (Band.extended L u c))
    (q : ContourResult L (spanT L u c) (kappa L u c) (Band.extended L u c))
    (he : Endpoints L (kappa L u c))
    {h : Certificate L} (r : Inside h v) : StripAtlas L u c v :=
  q.charts.atlas s.certificate q.radius q.path
    (fun _ hw => s.X_reflect (ball_subset_away _ hw)) s.bottom s.top
    (margin s he) s.segment (s.inside_cover r) (s.inside_fits r)

variable (p : Outside L u c)
    (s : Shape L (spanT L u c) (Band.extended L u c))
    (q : ContourResult L (spanT L u c) (kappa L u c) (Band.extended L u c))
    (he : Endpoints L (kappa L u c))

include p s q he

/-- Identification does not depend on the choice of the real representative. -/
theorem atlas_real (ha : IsKneserReal L a) :
    ∃ W, Atlas L (kappa L u c) (spanT L u c) (β L).re (Fixed.u L) (δ L)
      (Maps.X L (spanT L u c) (Band.extended L u c))
      (Maps.U L (spanT L u c) (Band.extended L u c)) W (deriv a) := by
  obtain ⟨v,r⟩ := inside_exists s.certificate
  have h := stripAtlas p s q he r
  have hd := ha.deriv_eq s.certificate (s.real_kneser (inside_sewing s.certificate r))
  obtain ⟨w,hw,hw'⟩ := h.speed
  refine ⟨_,{ h with speed := ⟨w,hw,?_⟩ }⟩
  intro x hx
  rw [hd hx,deriv_sub_const]
  exact hw' x hx

theorem atlas :
    ∃ W, Atlas L (kappa L u c) (spanT L u c) (β L).re (Fixed.u L) (δ L)
      (Maps.X L (spanT L u c) (Band.extended L u c))
      (Maps.U L (spanT L u c) (Band.extended L u c)) W (deriv (kneser L)) :=
  atlas_real p s q he (kneser_spec_of_certificate s.certificate)

theorem uniform (ha : IsKneserReal L a) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, MinimizingFunction n L (f n)) :
    TendstoUniformlyOn f (fun x => deriv a 0 / deriv a x) atTop (Icc 0 1) := by
  obtain ⟨_,h⟩ := atlas_real p s q he ha
  exact h.minimum s.certificate.root.Lpos s.certificate f hf

theorem near_jets (ha : IsKneserReal L a) (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, AdmissibleFunction n L (f n)) (hM : 0 ≤ M)
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun x => deriv a 0 / deriv a x) (Icc 0 1)) atTop (Icc 0 1) := by
  obtain ⟨_,h⟩ := atlas_real p s q he ha
  have hc := s.certificate
  exact h.near_jets hc.root.Lpos ⟨hc.horizontal.1.le,hc.horizontal.2.le⟩
    ⟨hc.vertical.1.le,hc.vertical.2.le⟩ f hf hM hb j

/-- The actual order in the energy is k = n+1. -/
theorem speed_jets (j : ℕ) :
    TendstoUniformlyOn (fun k => iteratedDerivWithin j (minimumAt L k) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed L) (Icc 0 1)) atTop (Icc 0 1) := by
  obtain ⟨_,h⟩ := atlas p s q he
  have hc := s.certificate
  have hu := h.minimum_jets hc.root.Lpos hc _ (minimumSequence_minimizes hc.root.Lpos) j
  exact fun V hV => (tendsto_sub_atTop_nat 1).eventually (hu V hV)

theorem speed :
    TendstoUniformlyOn (minimumAt L) (kneserSpeed L) atTop (Icc 0 1) := by
  simpa only [iteratedDerivWithin_zero] using speed_jets p s q he 0

theorem least_jets {f : ℕ → ℝ → ℝ} (hf : ∀ᶠ k in atTop, Least L k (f k)) (j : ℕ) :
    TendstoUniformlyOn (fun k => iteratedDerivWithin j (f k) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed L) (Icc 0 1)) atTop (Icc 0 1) := by
  apply (speed_jets p s q he j).congr
  filter_upwards [hf,eventually_gt_atTop 0] with k h hk
  exact iteratedDerivWithin_congr ((least_iff_eqOn s.certificate.root.Lpos hk).mp h).symm

end TetrationEnergy.Single.RangeProof
