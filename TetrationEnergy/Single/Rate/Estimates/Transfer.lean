import TetrationEnergy.Single.Rate.Estimates.TransferWeak

/-! Quantitative transfer from the two disk fields to the actual interval
derivatives, including one-sided derivatives at the endpoints. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Jets
variable {L κ T d u δ s B : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}
variable {φ : ℕ → ℕ} {v : ∀ i, Data (φ i)} {c : ℕ → ℝ}

theorem jet_bound (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    (v : ∀ n, Data n) (hg : ∀ n, (v n).Glued L)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, EqOn (f n) (v n).raw.value (Icc 0 1))
    {B s : ℝ} (hb : ∀ᶠ n : ℕ in atTop, κ^(n+1)*‖(v n).density‖ ≤ B) (_hp : 0 < s)
    (ha : ∀ K, K ⊆ disk → IsCompact K → ∃ C > (0:ℝ),
      ∀ᶠ n in atTop, ∀ w ∈ K, ‖first X S (v n) w‖ ≤ C * decay s n)
    (hb' : ∀ K, K ⊆ disk → IsCompact K → ∃ C > (0:ℝ),
      ∀ᶠ n in atTop, ∀ w ∈ K, ‖second L X S (v n) w‖ ≤ C * decay s n) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (f n) (Icc 0 1) x -
        iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x| ≤ C * decay s n :=
  jet_bound_on h hL hs hr isOpen_ball Subset.rfl isOpen_ball Subset.rfl h.segment
    v hg f hf hb ha hb' j

theorem jet_vanish (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    (v : ∀ n, Data n) (hg : ∀ n, (v n).Glued L)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, EqOn (f n) (v n).raw.value (Icc 0 1))
    {B s : ℝ} (hb : ∀ᶠ n : ℕ in atTop, κ^(n+1)*‖(v n).density‖ ≤ B) (_hp : 0 < s)
    (ha : TendstoLocallyUniformlyOn
      (fun (n : ℕ) w => (↑(((n:ℝ)+1)^s) : ℂ)*first X S (v n) w) 0 atTop disk)
    (hb' : TendstoLocallyUniformlyOn
      (fun (n : ℕ) w => (↑(((n:ℝ)+1)^s) : ℂ)*second L X S (v n) w) 0 atTop disk) (j : ℕ) :
    TendstoUniformlyOn (fun (n : ℕ) x => ((n:ℝ)+1)^s * (iteratedDerivWithin j (f n) (Icc 0 1) x -
      iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x)) 0 atTop (Icc 0 1) := by
  have hc (n : ℕ) : 0 < ((n:ℝ)+1)^s := by positivity
  have ht := TailBound.of_density hL h.radius (φ := id) (v := v) tendsto_id hg hb hc
    (s := s) (fun _ => le_rfl)
  exact jets_of_charts h hL hs hr isOpen_ball Subset.rfl isOpen_ball Subset.rfl h.segment
    (φ := id) tendsto_id hc ht ha hb' hf j

/-- The estimate is unchanged for any continuous representatives of
the fixed weak derivative, once the Sobolev order is large enough. -/
theorem jet_bound_of_representatives {f g : ℕ → ℝ → ℝ} {a : ℝ → ℝ} {j : ℕ}
    (hf : ∀ n, AdmissibleFunction n L (f n))
    (hg : ∀ᶠ n in atTop, WeakRepresentative j (f n) (g n))
    (hb : ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (f n) (Icc 0 1) x - a x| ≤ C * decay s n) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, |g n x - a x| ≤ C * decay s n := by
  obtain ⟨C,hC,hc⟩ := hb
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop j,hg,hc] with n hn he hu x hx
  rw [((hf n).representative_iff hn).mp he hx]
  exact hu x hx

theorem jet_vanish_of_representatives {f g : ℕ → ℝ → ℝ} {a : ℝ → ℝ} {j : ℕ}
    (hf : ∀ n, AdmissibleFunction n L (f n))
    (hg : ∀ᶠ n in atTop, WeakRepresentative j (f n) (g n))
    (ht : TendstoUniformlyOn (fun (n : ℕ) x => ((n:ℝ)+1)^s *
      (iteratedDerivWithin j (f n) (Icc 0 1) x - a x)) 0 atTop (Icc 0 1)) :
    TendstoUniformlyOn (fun (n : ℕ) x => ((n:ℝ)+1)^s * (g n x - a x)) 0 atTop (Icc 0 1) := by
  apply ht.congr
  filter_upwards [eventually_ge_atTop j,hg] with n hn he x hx
  dsimp only
  rw [((hf n).representative_iff hn).mp he hx]

end TetrationEnergy.Single.Rate

