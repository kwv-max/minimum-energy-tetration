import TetrationEnergy.Single.Rate.Estimates.TransferTail

/-! Locally uniform convergence in the physical plane controls the actual
Sobolev jets. This version accepts any scale allowed by the tail bound. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Jets
variable {L κ T d u δ s B : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}
variable {φ : ℕ → ℕ} {v : ∀ i, Data (φ i)} {c : ℕ → ℝ}

theorem jets_of_plane (hκ : 1 < κ) (hs : Profile L T d X H S)
    (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    {R : Set ℂ} (hR : IsOpen R) (hsub : R ⊆ region L X)
    (hm : MapsTo Complex.ofReal (Icc (0:ℝ) 1) R) (hφ : Tendsto φ atTop atTop)
    (hc : ∀ i, 0 < c i) (ht : TailBound κ v c)
    (ha : TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*((v i).A z - H z)) 0 atTop R)
    {f : ℕ → ℝ → ℝ} (hf : ∀ i, EqOn (f i) (v i).raw.value (Icc 0 1)) (j : ℕ) :
    TendstoUniformlyOn (fun i x => c i * (iteratedDerivWithin j (f i) (Icc 0 1) x -
      iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x)) 0 atTop (Icc 0 1) := by
  have ha' := left_jet_vanish hR hm (hs.physical.1.mono hsub) hr ha j
  have hu := (jet_remainder_scaled hκ hφ hc ht hf j).add ha'
  rw [add_zero] at hu
  apply hu.congr
  filter_upwards with i x _
  simp only [Pi.add_apply]
  ring

theorem jets_of_scaled_gauge (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    (hφ : Tendsto φ atTop atTop) (hg : ∀ i, (v i).Glued L)
    (hc : ∀ i, 0 < c i) (ht : TailBound κ v c)
    (hn : ∀ᶠ i in atTop, c i * gauge L T X S (φ i) (v i) ≤ B)
    {f : ℕ → ℝ → ℝ} (hf : ∀ i, EqOn (f i) (v i).raw.value (Icc 0 1)) (j : ℕ) :
    TendstoUniformlyOn (fun i x => c i * (iteratedDerivWithin j (f i) (Icc 0 1) x -
      iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x)) 0 atTop (Icc 0 1) := by
  have hd := h.inside.diskTrace hL
  have hx : Regular X := ⟨hd.1,hd.2.2.1⟩
  have ha := (vanishing_of_tail h hL hs hφ v hg c hc hn ht).1
  apply jets_of_plane h.radius hs hr
    (hx.open_image.union ((hx.exp_image hL).open_image.inter (tube_open κ)))
    (union_subset_union_right _ inter_subset_left) _ hφ hc ht ha hf j
  intro x hx'
  rcases h.segment x hx' with hx'|hy
  · exact Or.inl hx'
  exact Or.inr ⟨hy,segment_in_tube h.radius hx'⟩

theorem jet_vanish_of_gauge (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    (v : ∀ n, Data n) (hg : ∀ n, (v n).Glued L)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, EqOn (f n) (v n).raw.value (Icc 0 1))
    {B s C : ℝ} (hb : ∀ᶠ n : ℕ in atTop, κ^(n+1)*‖(v n).density‖ ≤ B)
    (hn : ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)^s * gauge L T X S n (v n) ≤ C) (j : ℕ) :
    TendstoUniformlyOn (fun (n : ℕ) x => ((n:ℝ)+1)^s * (iteratedDerivWithin j (f n) (Icc 0 1) x -
      iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x)) 0 atTop (Icc 0 1) := by
  have hc (n : ℕ) : 0 < ((n:ℝ)+1)^s := by positivity
  exact jets_of_scaled_gauge h hL hs hr (φ := id) tendsto_id hg hc
    (TailBound.of_density hL h.radius (φ := id) tendsto_id hg hb hc
      (s := s) (fun _ => le_rfl)) hn hf j

/-- The simultaneous gauge and tail estimates of §4 suffice, with the
same exponent, for convergence of the rescaled jets to zero. -/
theorem jet_vanish_of_control (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    (v : ∀ n, Data n) (hg : ∀ n, (v n).Glued L)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, EqOn (f n) (v n).raw.value (Icc 0 1))
    {C s : ℝ} (hb : ∀ᶠ n in atTop, gauge L T X S n (v n) ≤ C * decay s n ∧
      κ^(n+1)*‖(v n).tail‖ ≤ C * decay s n) (j : ℕ) :
    TendstoUniformlyOn (fun (n : ℕ) x => ((n:ℝ)+1)^s * (iteratedDerivWithin j (f n) (Icc 0 1) x -
      iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x)) 0 atTop (Icc 0 1) := by
  have hc (n : ℕ) : 0 < ((n:ℝ)+1)^s := by positivity
  have hh (n : ℕ) {x : ℝ} (hx : x ≤ C * decay s n) : ((n:ℝ)+1)^s * x ≤ C := by
    rw [decay,Real.rpow_neg (by positivity),← div_eq_mul_inv,le_div_iff₀ (hc n)] at hx
    rwa [mul_comm]
  exact jets_of_scaled_gauge h hL hs hr (φ := id) tendsto_id hg hc
    (TailBound.of_bound (v := v) (φ := id) hc (hb.mono fun n hn => hh n hn.2))
    (hb.mono fun n hn => hh n hn.1) hf j

end TetrationEnergy.Single.Rate

