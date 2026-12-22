import TetrationEnergy.Single.Jets.JetsWeak
import TetrationEnergy.Single.Geometry.Atlas

/-! Convergence at every fixed order for the atlas formulation, including
the normalized Sobolev classes. The limit is a restriction of a holomorphic
function on an open neighborhood of the closed unit interval. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology

open scoped Real

variable {L κ T d u δ : ℝ} {X U W : ℂ → ℂ} {D : ℝ → ℝ}

theorem Atlas.speed_extension (h : Atlas L κ T d u δ X U W D) (hL : 0 < L) :
    IsOpen (region L X) ∧
    DifferentiableOn ℂ (fun z => logSpeed W 0 / logSpeed W z) (region L X) ∧
    EqOn (fun x => D 0 / D x) (fun x => (logSpeed W 0 / logSpeed W x).re) (Icc 0 1) := by
  have ht := h.inside.diskTrace hL
  have ho := region_open hL (X := X) ⟨ht.1, ht.2.2.1⟩
  have hw : DifferentiableOn ℂ (logSpeed W) (region L X) :=
    (h.quotient.diff.deriv ho).div h.quotient.diff h.quotient.ne
  refine ⟨ho,(differentiableOn_const (logSpeed W 0)).div hw (fun z hz => div_ne_zero
    (h.quotient.reg z hz) (h.quotient.ne z hz)),?_⟩
  obtain ⟨p,hp,he⟩ := h.speed
  intro x hx
  have he₀ := he 0 (left_mem_Icc.mpr zero_le_one)
  rw [Complex.ofReal_zero] at he₀
  dsimp only
  rw [he₀,he x hx,mul_div_mul_left _ _ hp,← Complex.ofReal_div,Complex.ofReal_re]

theorem Atlas.speed_smooth (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (m : WithTop ℕ∞) : ContDiffOn ℝ m (fun x => D 0 / D x) (Icc 0 1) := by
  obtain ⟨ho,hw,he⟩ := h.speed_extension hL
  refine ContDiffOn.congr ?_ he
  intro x hx
  exact (hw.analyticOnNhd ho _ (h.segment x hx)).contDiffAt.real_of_complex.contDiffWithinAt

theorem Atlas.speed_jets (h : Atlas L κ T d u δ X U W D) (hL : 0 < L) (j : ℕ) :
    EqOn (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1))
      (fun x => (iteratedDeriv j (fun z => logSpeed W 0 / logSpeed W z) x).re) (Icc 0 1) := by
  obtain ⟨ho,hw,he⟩ := h.speed_extension hL
  exact real_interval_jet ho (fun x hx => h.segment x hx) hw (fun _ hx => he hx) j

theorem Atlas.near_jets (h : Atlas L κ T d u δ X U W D)
    (hL : 0 < L) (hU : u ∈ Icc 0.295 0.52) (hD : δ ∈ Icc 1.28 1.68)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n))
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) := by
  have he : δ ∈ Ioo 0 π := ⟨by linarith [hD.1],by linarith [hD.2,Real.pi_gt_three]⟩
  have hr := Strip.ShiftGeometry.of_overlap h.inside hL he h.bottom h.top h.margin h.common
  have hn := no_escape_of_charts hL h.radius h.inside h.outside h.contour h.symmetry hr hU hD
  exact weak_near_jets_of_cover hL h.radius (h.inside.diskTrace hL) h.segment
    (subset_closure.trans h.margin) h.quotient h.speed (h.outside.radialTrace h.inside hL)
    hn f hf hm hb j

theorem Atlas.minimum_jets (h : Atlas L κ T d (Fixed.u L) (Fixed.δ L) X U W D)
    (hL : 0 < L) (hc : Fixed.Certificate L)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n)) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) :=
  h.near_jets hL ⟨hc.horizontal.1.le,hc.horizontal.2.le⟩
    ⟨hc.vertical.1.le,hc.vertical.2.le⟩ f (fun n => (hf n).1) zero_le_one
    (Eventually.of_forall fun n => by simpa using (hf n).2) j

theorem Atlas.near_sobolev_jets (h : Atlas L κ T d u δ X U W D)
    (hL : 0 < L) (hU : u ∈ Icc 0.295 0.52) (hD : δ ∈ Icc 1.28 1.68)
    (v : ∀ n, Sobolev n) (hv : ∀ n, (v n).matches L)
    {M : ℝ} (hm : 0 ≤ M) (hb : ∀ᶠ n in atTop, ∀ w : Sobolev n, w.matches L →
      (v n).energy ≤ M^2 * w.energy) (j : ℕ) :
    TendstoUniformlyOn (fun n => (v n).jet j)
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) := by
  have ha (n : ℕ) : AdmissibleFunction n L (v n).toPrimal.value :=
    ((v n).toPrimal.admissible_iff L).mpr (((v n).matches_iff L).mp (hv n))
  refine uniform_of_representatives ha (h.near_jets hL hU hD _ ha hm ?_ j) ?_
  · filter_upwards [hb] with n hn
    intro g hg
    obtain ⟨w,hw,_,he⟩ := (admissible_iff_primal.mp hg).exists
    have hw' : w.toSobolev.matches L :=
      (w.toSobolev.matches_iff L).mpr (by simpa only [Primal.toPrimal_toSobolev] using hw)
    have hh := hn w.toSobolev hw'
    rw [Sobolev.energy_eq_primal,Sobolev.energy_eq_primal,Primal.toPrimal_toSobolev,
      Primal.energy_integral,← he] at hh
    exact hh
  · filter_upwards [eventually_ge_atTop j] with n hn
    apply ((ha n).representative_iff hn).mpr
    simpa only [Sobolev.toSobolev_toPrimal] using ((v n).toPrimal.derivWithin_eq hn).symm

theorem Atlas.minimum_sobolev_jets (h : Atlas L κ T d (Fixed.u L) (Fixed.δ L) X U W D)
    (hL : 0 < L) (hc : Fixed.Certificate L)
    (v : ∀ n, Sobolev n) (hv : ∀ n, (v n).IsMinimum L) (j : ℕ) :
    TendstoUniformlyOn (fun n => (v n).jet j)
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) :=
  h.near_sobolev_jets hL ⟨hc.horizontal.1.le,hc.horizontal.2.le⟩
    ⟨hc.vertical.1.le,hc.vertical.2.le⟩ v (fun n => (hv n).1) zero_le_one
    (Eventually.of_forall fun n => by simpa using (hv n).2) j

end TetrationEnergy.Single

