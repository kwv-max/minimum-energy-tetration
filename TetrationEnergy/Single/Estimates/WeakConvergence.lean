import TetrationEnergy.Single.Estimates.Collapse
import TetrationEnergy.Single.Sobolev

/-! Transfer the disk argument directly to the original Sobolev problem.
Order k = n+1. No uniqueness or polynomial hypothesis on the input sequence. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
variable {L κ T M : ℝ} {X U V W : ℂ → ℂ} {D : ℝ → ℝ}

theorem norm_le_of_weak_energy {n : ℕ} (hL : 0 < L) (hm : 0 ≤ M)
    {f : ℝ → ℝ} {u : Primal n} (he : derivativeEnergy n f = u.energy)
    (hb : ∀ g, AdmissibleFunction n L g → derivativeEnergy n f ≤ M^2 * derivativeEnergy n g) :
    ‖u.pack.density‖ ≤ M * |lead n L| := by
  have ha : AdmissibleFunction n L (minimizer n L).value :=
    ((minimizer n L).admissible_iff L).mpr (is_minimizer n hL).1
  have hb' := hb _ ha
  have hf : derivativeEnergy n (minimizer n L).value = (minimizer n L).energy :=
    (minimizer n L).energy_integral.symm
  rw [he,hf,← raw_pack u,minimizer,raw_energy,raw_energy,Data.energy,Data.energy,
      mul_left_comm (M^2)] at hb'
  have hn : 0 < ((n+1).factorial : ℝ)^2 := by positivity
  have ht := le_of_mul_le_mul_left hb' hn
  rw [← mul_pow] at ht
  exact (le_of_sq_le_sq ht (by positivity)).trans
    (mul_le_mul_of_nonneg_left (competitor_bound n hL) hm)

theorem weak_near_uniform (hL : 0 < L) (hk : 1 < κ)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0)
    (hc : CompactLift L κ (traceGauge L T X) D)
    (hs : Stable L κ (traceGauge L T X)) (he : Exterior L κ (traceGauge L T X))
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n)) (hm : 0 ≤ M)
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) :
    TendstoUniformlyOn f (fun x => D 0 / D x) atTop (Icc 0 1) := by
  choose u hu using fun n => (admissible_iff_primal.mp (hf n)).exists
  have hg (n : ℕ) : (u n).pack.Glued L :=
    (glued_iff hL _).mpr ((pack_fits _ hL).mpr (hu n).1)
  have hb' : ∀ᶠ n in atTop, ‖(u n).pack.density‖ ≤ M * |lead n L| :=
    hb.mono fun n hn => norm_le_of_weak_energy hL hm (hu n).2.2 hn
  have ht := near_minimum_of_stable hL hk hd hc hs he (fun n => (u n).pack) hg hm hb'
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht ε hε] with n hn
  intro x hx
  have hx' := raw_value (u n).pack hx
  rw [raw_pack] at hx'
  rw [(hu n).2.1 hx,hx']
  exact hn x hx

theorem weak_near_of_cover (hL : 0 < L) (hk : 1 < κ) (ht : DiskTrace L T X)
    (hu : CoversUnit L X) (ho : X '' disk ∩ image L X '' disk ⊆ tube κ)
    (hw : OrbitCover L T X W) (hd : FitsReal W D)
    (hr : RadialTrace L κ T X U V) (hn : NoEscape L κ T X)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n)) (hm : 0 ≤ M)
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) :
    TendstoUniformlyOn f (fun x => D 0 / D x) atTop (Icc 0 1) := by
  have hne : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0 := fun _ hx => hw.real_ne hu hd hx
  have hc := compact_of_cover hL hk ht hu ho hw hd
  have hs := stability hk hne hc (with_interval_of_escape hL hk ht hu ho hn)
  exact weak_near_uniform hL hk hne hc hs (exterior_of_trace hk hr) f hf hm hb

theorem weak_minimum_of_cover (hL : 0 < L) (hk : 1 < κ) (ht : DiskTrace L T X)
    (hu : CoversUnit L X) (ho : X '' disk ∩ image L X '' disk ⊆ tube κ)
    (hw : OrbitCover L T X W) (hd : FitsReal W D)
    (hr : RadialTrace L κ T X U V) (hn : NoEscape L κ T X)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, MinimizingFunction n L (f n)) :
    TendstoUniformlyOn f (fun x => D 0 / D x) atTop (Icc 0 1) := by
  apply weak_near_of_cover hL hk ht hu ho hw hd hr hn f (fun n => (hf n).1) zero_le_one
  filter_upwards with n
  simpa using (hf n).2

end TetrationEnergy.Single
