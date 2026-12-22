import TetrationEnergy.Single.Kneser.KneserExistence
import TetrationEnergy.Single.Seams.SignWeldMinimum
import TetrationEnergy.Single.Jets.JetsLimit
import TetrationEnergy.Single.Original

/-! # Single-order convergence to the intrinsic Kneser speed
All geometric and analytic hypotheses on the charts have been discharged.
The index is n=k-1. Near-optimality is required only eventually. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Fixed Orbit Weld

variable {L M : ℝ} {a : ℝ → ℝ}

theorem IsKneserReal.atlas (q : IsKneserReal L a) (hl : L = Real.log 2 ∨ L = 1) :
    ∃ κ T X U W, Atlas L κ T (β L).re (Fixed.u L) (δ L) X U W (deriv a) := by
  obtain ⟨u,c,v,h,_,p,s,r⟩ := stripAtlas_exists hl
  have hp := inside_sewing h p
  have he := q.deriv_eq h (s.real_kneser hp)
  obtain ⟨w,hw,hd⟩ := r.speed
  refine ⟨_,_,_,_,_,{ r with speed := ⟨w,hw,?_⟩ }⟩
  intro x hx
  rw [he hx,deriv_sub_const]
  exact hd x hx

namespace IsKneserReal
variable (q : IsKneserReal L a) (hl : L = Real.log 2 ∨ L = 1)
include q hl

theorem uniform (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n)) :
    TendstoUniformlyOn f (fun x => deriv a 0 / deriv a x) atTop (Icc 0 1) := by
  obtain ⟨κ,T,X,U,W,r⟩ := q.atlas hl
  have h := certificate_of_base hl
  exact r.minimum h.root.Lpos h f hf

theorem uniform_jets (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n)) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun x => deriv a 0 / deriv a x) (Icc 0 1)) atTop (Icc 0 1) := by
  obtain ⟨κ,T,X,U,W,r⟩ := q.atlas hl
  have h := certificate_of_base hl
  exact r.minimum_jets h.root.Lpos h f hf j

theorem near_jets (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n))
    (hm : 0 ≤ M) (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun x => deriv a 0 / deriv a x) (Icc 0 1)) atTop (Icc 0 1) := by
  obtain ⟨κ,T,X,U,W,r⟩ := q.atlas hl
  have h := certificate_of_base hl
  exact r.near_jets h.root.Lpos ⟨h.horizontal.1.le,h.horizontal.2.le⟩
    ⟨h.vertical.1.le,h.vertical.2.le⟩ f hf hm hb j

theorem sobolev_jets (v : ∀ n, Sobolev n) (hv : ∀ n, (v n).IsMinimum L) (j : ℕ) :
    TendstoUniformlyOn (fun n => (v n).jet j)
      (iteratedDerivWithin j (fun x => deriv a 0 / deriv a x) (Icc 0 1)) atTop (Icc 0 1) := by
  obtain ⟨κ,T,X,U,W,r⟩ := q.atlas hl
  have h := certificate_of_base hl
  exact r.minimum_sobolev_jets h.root.Lpos h v hv j

theorem near_sobolev_jets (v : ∀ n, Sobolev n) (hv : ∀ n, (v n).matches L)
    (hm : 0 ≤ M) (hb : ∀ᶠ n in atTop, ∀ w : Sobolev n, w.matches L →
      (v n).energy ≤ M^2 * w.energy) (j : ℕ) :
    TendstoUniformlyOn (fun n => (v n).jet j)
      (iteratedDerivWithin j (fun x => deriv a 0 / deriv a x) (Icc 0 1)) atTop (Icc 0 1) := by
  obtain ⟨κ,T,X,U,W,r⟩ := q.atlas hl
  have h := certificate_of_base hl
  exact r.near_sobolev_jets h.root.Lpos ⟨h.horizontal.1.le,h.horizontal.2.le⟩
    ⟨h.vertical.1.le,h.vertical.2.le⟩ v hv hm hb j

end IsKneserReal

/-- This definition depends only on the Abel criterion on the original lens. -/
def kneserSpeed (L x : ℝ) := deriv (kneser L) 0 / deriv (kneser L) x

/-- The canonical polynomials are actual minimizers for every n, including n=0. -/
theorem kneser_uniform (hl : L = Real.log 2 ∨ L = 1) :
    TendstoUniformlyOn (minimumSequence L) (kneserSpeed L) atTop (Icc 0 1) :=
  (kneser_spec hl).uniform hl _ (minimumSequence_minimizes (certificate_of_base hl).root.Lpos)

theorem kneser_jets (hl : L = Real.log 2 ∨ L = 1) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (minimumSequence L n) (Icc 0 1))
      (iteratedDerivWithin j (kneserSpeed L) (Icc 0 1)) atTop (Icc 0 1) :=
  (kneser_spec hl).uniform_jets hl _ (minimumSequence_minimizes (certificate_of_base hl).root.Lpos) j

theorem unconditional_two :
    TendstoUniformlyOn (minimumSequence (Real.log 2))
      (kneserSpeed (Real.log 2)) atTop (Icc 0 1) :=
  kneser_uniform (Or.inl rfl)

theorem unconditional_e :
    TendstoUniformlyOn (minimumSequence 1) (kneserSpeed 1) atTop (Icc 0 1) :=
  kneser_uniform (Or.inr rfl)

end TetrationEnergy.Single
