import TetrationEnergy.Single.Jets.JetsMontel
import TetrationEnergy.Single.Jets.JetsRepresentatives

/-! Convergence of fixed-order weak derivatives from the disk estimates.
A fixed multiplicative bound on the energy is sufficient. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Filter Topology

variable {L κ T M : ℝ} {X U V W : ℂ → ℂ} {D : ℝ → ℝ}

theorem bounded_tail_and_gauge (hL : 0 < L) (hκ : 1 < κ) {N : Gauge}
    (hs : Stable L κ N) (he : Exterior L κ N)
    (d : ∀ n, Data n) (hg : ∀ n, (d n).Glued L)
    (hm : 0 ≤ M) (hb : ∀ᶠ n : ℕ in atTop, ‖(d n).density‖ ≤ M * |lead n L|) :
    ∃ C B : ℝ, 0 ≤ C ∧ (∀ᶠ n in atTop, κ^n * ‖(d n).tail‖ ≤ C) ∧
      ∀ᶠ n in atTop, N n (d n) ≤ B ∧ cost κ (d n) ≤ B := by
  have hk := zero_lt_one.trans hκ
  obtain ⟨C,hC,hr⟩ := coefficient_decay hL hs he
  obtain ⟨K,hK,hgauge⟩ := hs
  have ht : ∀ᶠ n : ℕ in atTop, κ^n * ‖(d n).tail‖ ≤ M*C := by
    filter_upwards [hb,hr] with n hn hn'
    calc
      _ ≤ κ^n * (M*|lead n L|) := mul_le_mul_of_nonneg_left
        ((tail_le_density ((glued_iff hL _).mp (hg n))).trans hn) (by positivity)
      _ = M * (κ^n * |lead n L|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hn' hm
  let B := 1 + κ*(M*C)
  refine ⟨M*C,max (K*B) B,by positivity,ht,?_⟩
  filter_upwards [ht,hgauge] with n hn hn'
  have hbn : cost κ (d n) ≤ B := by
    rw [cost,pow_succ',mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hn hk.le) _
  exact ⟨((hn' _ (hg n)).trans (mul_le_mul_of_nonneg_left hbn hK.le)).trans (le_max_left _ _),
    hbn.trans (le_max_right _ _)⟩

theorem weak_near_jets (hL : 0 < L) (hk : 1 < κ) (ht : DiskTrace L T X)
    (hu : CoversUnit L X) (ho : X '' disk ∩ image L X '' disk ⊆ tube κ)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0)
    (hc : CompactLift L κ (traceGauge L T X) D)
    (hs : Stable L κ (traceGauge L T X)) (he : Exterior L κ (traceGauge L T X))
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n)) (hm : 0 ≤ M)
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) := by
  choose u hv using fun n => (admissible_iff_primal.mp (hf n)).exists
  have hg (n : ℕ) : (u n).pack.Glued L :=
    (glued_iff hL _).mpr ((pack_fits _ hL).mpr (hv n).1)
  have hb' : ∀ᶠ n in atTop, ‖(u n).pack.density‖ ≤ M * |lead n L| :=
    hb.mono fun n hn => norm_le_of_weak_energy hL hm (hv n).2.2 hn
  obtain ⟨C,B,_,hr,hg'⟩ := bounded_tail_and_gauge hL hk hs he (fun n => (u n).pack) hg hm hb'
  have hl := left_jets_uniform hL hk ht hu ho hd hc (fun n => (u n).pack) hg B hg' j
  refine Metric.tendstoUniformlyOn_iff.mpr fun ε hε => ?_
  filter_upwards [jet_rate hk (fun n => (u n).pack) C hr j,
    (jet_remainder_vanish hk C j).eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendstoUniformlyOn_iff.mp hl _ (half_pos hε)] with n hn he' hl'
  intro x hx
  have hh : dist (iteratedDeriv j (u n).pack.left x)
      (iteratedDerivWithin j (f n) (Icc 0 1) x) < ε/2 := by
    rw [dist_comm,Real.dist_eq,iteratedDerivWithin_congr (n := j) (hv n).2.1 hx]
    have h := hn x hx
    rw [raw_pack] at h
    exact h.trans_lt he'
  exact (dist_triangle _ (iteratedDeriv j (u n).pack.left x) _).trans_lt
    ((add_lt_add (hl' x hx) hh).trans_eq (add_halves ε))

theorem weak_near_jets_of_cover (hL : 0 < L) (hk : 1 < κ) (ht : DiskTrace L T X)
    (hu : CoversUnit L X) (ho : X '' disk ∩ image L X '' disk ⊆ tube κ)
    (hw : OrbitCover L T X W) (hd : FitsReal W D)
    (hr : RadialTrace L κ T X U V) (hn : NoEscape L κ T X)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n)) (hm : 0 ≤ M)
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun x => D 0 / D x) (Icc 0 1)) atTop (Icc 0 1) := by
  have hne : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0 := fun _ hx => hw.real_ne hu hd hx
  have hc := compact_of_cover hL hk ht hu ho hw hd
  have hs := stability hk hne hc (with_interval_of_escape hL hk ht hu ho hn)
  exact weak_near_jets hL hk ht hu ho hne hc hs (exterior_of_trace hk hr) f hf hm hb j

end TetrationEnergy.Single

