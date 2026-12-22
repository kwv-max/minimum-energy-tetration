import TetrationEnergy.Single.Rate.Estimates.TransferWeighted

/-! Application to actual weakly admissible functions. A fixed factor
between energies suffices. The selected primal functions agree pointwise
with the input on the closed interval. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Jets
variable {L κ T d u δ s B : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}
variable {φ : ℕ → ℕ} {v : ∀ i, Data (φ i)} {c : ℕ → ℝ}

private theorem near_data {M : ℝ} (hL : 0 < L) (hM : 0 ≤ M)
    (hcontrol : ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ v : Data n, v.Glued L →
      ‖v.density‖ ≤ M * |lead n L| → gauge L T X S n v ≤ C * decay s n ∧
        κ^(n+1) * ‖v.tail‖ ≤ C * decay s n)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n))
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) :
    ∃ v : ∀ n, Data n, (∀ n, (v n).Glued L) ∧
      (∀ n, EqOn (f n) (v n).raw.value (Icc 0 1)) ∧
      ∃ C > (0:ℝ), ∀ᶠ n in atTop, gauge L T X S n (v n) ≤ C * decay s n ∧
        κ^(n+1) * ‖(v n).tail‖ ≤ C * decay s n := by
  choose w hw using fun n => (admissible_iff_primal.mp (hf n)).exists
  have hg (n : ℕ) : (w n).pack.Glued L :=
    (glued_iff hL _).mpr ((pack_fits _ hL).mpr (hw n).1)
  obtain ⟨C,hC,hc⟩ := hcontrol
  refine ⟨fun n => (w n).pack,hg,?_,C,hC,?_⟩
  · intro n
    rw [raw_pack]
    exact (hw n).2.1
  filter_upwards [hb,hc] with n hn hn'
  exact hn' _ (hg n) (norm_le_of_weak_energy hL hM (hw n).2.2 hn)

theorem jet_vanish_of_density_rate (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    {M s : ℝ} (hM : 0 ≤ M)
    (hcontrol : ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ v : Data n, v.Glued L →
      ‖v.density‖ ≤ M * |lead n L| → gauge L T X S n v ≤ C * decay s n ∧
        κ^(n+1) * ‖v.tail‖ ≤ C * decay s n)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n))
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    TendstoUniformlyOn (fun (n : ℕ) x => ((n:ℝ)+1)^s * (iteratedDerivWithin j (f n) (Icc 0 1) x -
      iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x)) 0 atTop (Icc 0 1) := by
  obtain ⟨v,hg,he,_,_,ht⟩ := near_data hL hM hcontrol f hf hb
  exact jet_vanish_of_control h hL hs hr v hg f he ht j

/-- The control improvement for arbitrary glued data implies the improved
rate for near-minimizers of the original weak variational problem. -/
theorem jet_bound_of_density_rate (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    {M ν q s : ℝ} (hM : 0 ≤ M)
    (hcontrol : ∃ C > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ v : Data n, v.Glued L →
      ‖v.density‖ ≤ M * |lead n L| → gauge L T X S n v ≤ C * decay ν n ∧
        κ^(n+1) * ‖v.tail‖ ≤ C * decay ν n)
    (himproved : ∀ v : ∀ n, Data n, (∀ n, (v n).Glued L) →
      (∃ C > (0:ℝ), ∀ᶠ n in atTop, gauge L T X S n (v n) ≤ C * decay ν n ∧
        κ^(n+1) * ‖(v n).tail‖ ≤ C * decay ν n) →
      ∃ C > (0:ℝ), ∀ᶠ n in atTop, Controlled T q (C * decay s n) (first X S (v n)) ∧
        Controlled T q (C * decay s n) (second L X S (v n)))
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, AdmissibleFunction n L (f n))
    (hb : ∀ᶠ n in atTop, ∀ g, AdmissibleFunction n L g →
      derivativeEnergy n (f n) ≤ M^2 * derivativeEnergy n g) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (f n) (Icc 0 1) x -
        iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x| ≤ C * decay s n := by
  obtain ⟨v,hg,he,ht⟩ := near_data hL hM hcontrol f hf hb
  have hw := himproved v hg ht
  obtain ⟨C,_,ht'⟩ := ht
  exact jet_bound_of_controlled h hL hs hr v f he (ht'.mono fun _ hn => hn.2) hw j

end TetrationEnergy.Single.Rate

