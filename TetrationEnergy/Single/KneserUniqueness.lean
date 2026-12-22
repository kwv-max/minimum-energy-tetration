import TetrationEnergy.Single.Kneser.KneserLens
import TetrationEnergy.Single.Conformal.Edge
import TetrationEnergy.Single.Kneser.KneserEnds
import TetrationEnergy.Single.KneserLimit

/-! Univalence on the physical lens implies the covering property.
No derivative or analytic continuation at the edges is assumed. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate

variable {L : ℝ} {A B : ℂ → ℂ} {a : ℝ → ℝ}

namespace UnivalentAbel
variable (q : UnivalentAbel L A) (h : Certificate L)
include q h

theorem agrees (r : IsKneserAbel L B) : EqOn A B (fundamental L) :=
  q.agrees_of_low h r (low_of_continuous h (q.pull_continuous h)
    (q.pull_holomorphic h) (q.pull_step h))

theorem extension : ∃ B, IsKneserAbel L B ∧ EqOn A B (fundamental L) := by
  obtain ⟨B,r⟩ := exists_kneser_abel h
  exact ⟨B,r,q.agrees h r⟩

theorem unique (r : UnivalentAbel L B) : EqOn A B (fundamental L) := by
  obtain ⟨C,s,e⟩ := q.extension h
  exact e.trans (r.agrees h s).symm

theorem translates (w : ℂ) : ∃ x ∈ fundamental L, ∃ n : ℤ, w = A x + n := by
  obtain ⟨B,r,e⟩ := q.extension h
  obtain ⟨x,hx,n,he⟩ := r.translates h w
  exact ⟨x,hx,n,by rw [e hx,← he]⟩

theorem tiles : BijOn (fun z => exp (period * A z))
    {z : ℂ | m L ≤ z.re ∧ ‖z‖ < ‖P L‖} {0}ᶜ := by
  obtain ⟨B,r,e⟩ := q.extension h
  rw [← lensHalf_eq h]
  apply r.tiles.congr
  intro z hz
  have hz' := lensHalf_subset L hz
  rw [lens_eq_fundamental h] at hz'
  simp only [e hz']

theorem reflect {z : ℂ} (hz : z ∈ fundamental L) : A (conj z) = conj (A z) := by
  obtain ⟨B,r,e⟩ := q.extension h
  rw [e hz,e (conj_fundamental hz),r.reflect h hz]

theorem ends :
    Tendsto (fun z => (A z).im) (𝓝[fundamental L] (P L)) atTop ∧
    Tendsto (fun z => (A z).im) (𝓝[fundamental L] (conj (P L))) atBot := by
  obtain ⟨B,r,e⟩ := q.extension h
  constructor
  · exact (r.tendsto_im_upper h).congr'
      (by filter_upwards [self_mem_nhdsWithin] with z hz using congrArg im (e hz).symm)
  · exact (r.tendsto_im_lower h).congr'
      (by filter_upwards [self_mem_nhdsWithin] with z hz using congrArg im (e hz).symm)

end UnivalentAbel

theorem isKneserReal_iff_univalent (h : Certificate L) :
    IsKneserReal L a ↔ AnalyticOnNhd ℝ a (Icc 0 1) ∧
      ∃ A, UnivalentAbel L A ∧ ∀ x ∈ Icc (m L) 1, A x = (a x : ℂ) := by
  constructor
  · rintro ⟨ha,A,r,e⟩
    exact ⟨ha,A,r.univalent h,e⟩
  · rintro ⟨ha,A,q,e⟩
    obtain ⟨B,r,hh⟩ := q.extension h
    refine ⟨ha,B,r,fun x hx => ?_⟩
    have hx' := lensHalf_subset L (real_mem_lensHalf h hx)
    rw [lens_eq_fundamental h] at hx'
    rw [← hh hx',e x hx]

theorem UnivalentAbel.minimum_jets (q : UnivalentAbel L A) (hl : L = Real.log 2 ∨ L = 1)
    (ha : AnalyticOnNhd ℝ a (Icc 0 1)) (he : ∀ x ∈ Icc (m L) 1, A x = (a x : ℂ))
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n)) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun x => deriv a 0 / deriv a x) (Icc 0 1)) atTop (Icc 0 1) :=
  ((isKneserReal_iff_univalent (certificate_of_base hl)).mpr ⟨ha,A,q,he⟩).uniform_jets hl f hf j

end TetrationEnergy.Single
