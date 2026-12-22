import TetrationEnergy.Single.Height.HeightCompact
import TetrationEnergy.Single.Rate.Near.AllRates

/-!
# Quantitative gluing of the height cells

On the closed cells, equality of values and ambient differentiability
identify every derivative up to the requested order, also at the seams.
A compact set requires only finitely many cells. Their constants combine
by taking maxima, with no loss in the exponent.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Welding

variable {s L : ℝ} {T : ℕ → ℝ → ℝ} {t : ℝ → ℝ}

private theorem combine_cells {v : ℕ → ℝ → ℝ} {w : ℝ → ℝ} {K H : Set ℝ}
    (hK : UniformRate s v w K) (hH : UniformRate s v w H) : UniformRate s v w (K ∪ H) := by
  obtain ⟨C,hC,hK⟩ := hK
  obtain ⟨B,_,hH⟩ := hH
  refine ⟨max C B,lt_max_of_lt_left hC,?_⟩
  filter_upwards [hK,hH] with n hn hn' x hx
  have hd : 0 ≤ decay s n := by unfold decay; positivity
  rcases hx with hx|hx
  · exact (hn x hx).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)
  exact (hn' x hx).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hd)

theorem height_cell_rate {K : Set ℝ} {v : ℕ → ℝ → ℝ} {u : ℝ → ℝ}
    (hK : UniqueDiffOn ℝ K) (hsub : K ⊆ Ioi (-2)) (hs : AllRates s v u K)
    (he : EqOn (heightExtension L t) u K)
    (he' : ∀ᶠ i in atTop, EqOn (heightExtension L (T i)) (v i) K)
    (j : ℕ) (hu : ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L t) x)
    (hv : ∀ᶠ i in atTop, ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L (T i)) x) :
    UniformRate s (fun i => iteratedDeriv j (heightExtension L (T i)))
      (iteratedDeriv j (heightExtension L t)) K := by
  have h := iteratedDeriv_eqOn_of_contDiffAt he hK (fun x hx => hu x (hsub hx))
    (fun x hx => ((hs j).limit x hx).contDiffAt)
  apply ((hs j).bound j le_rfl).congr h.symm
  filter_upwards [he',hv,(hs j).regular] with i hi hi' hi''
  exact (iteratedDeriv_eqOn_of_contDiffAt hi hK (fun x hx => hi' x (hsub hx))
    (fun x hx => hi'' x hx)).symm

theorem height_jets_of_cell_rates (hs : HeightSeed t) (hS : ∀ᶠ i in atTop, HeightSeed (T i))
    (hback : ∀ a : ℝ, -2 < a →
      AllRates s (fun i x => Real.log (T i (x+1)) / L)
        (fun x => Real.log (t (x+1)) / L) (Icc a (-1)))
    (hforward : ∀ n : ℕ,
      AllRates s (fun i x => (fun y : ℝ => Real.exp (L*y))^[n] (T i (x-n)))
        (fun x => (fun y : ℝ => Real.exp (L*y))^[n] (t (x-n))) (Icc ((n:ℝ)-1) n))
    (j : ℕ) (hu : ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L t) x)
    (hv : ∀ᶠ i in atTop, ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ j (heightExtension L (T i)) x)
    {K : Set ℝ} (hK : IsCompact K) (hsub : K ⊆ Ioi (-2)) :
    UniformRate s (fun i => iteratedDeriv j (heightExtension L (T i)))
      (iteratedDeriv j (heightExtension L t)) K := by
  rcases K.eq_empty_or_nonempty with h|hn
  · exact ⟨1,one_pos,by simp [h]⟩
  obtain ⟨m,hm,hmin⟩ := hK.exists_isMinOn hn continuous_id.continuousOn
  obtain ⟨M,hM⟩ := hK.bddAbove
  obtain ⟨a,ha,ha'⟩ := exists_between (lt_min (show -2 < m from hsub hm)
    (by norm_num : (-2:ℝ) < -1))
  obtain ⟨ham,ha₁⟩ := lt_min_iff.mp ha'
  have hl : Icc a (-1) ⊆ Ioc (-2:ℝ) (-1) := fun _ hx => ⟨ha.trans_le hx.1,hx.2⟩
  have hleft := height_cell_rate (uniqueDiffOn_Icc ha₁) (fun _ hx => (hl hx).1)
    (hback a ha) (fun _ hx => heightExtension_backward L hs.neg_one hs.zero (hl hx))
    (hS.mono fun _ h _ hx => heightExtension_backward L h.neg_one h.zero (hl hx)) j hu hv
  have hcell (n : ℕ) := height_cell_rate (uniqueDiffOn_Icc (sub_lt_self (n:ℝ) zero_lt_one))
    (show Icc ((n:ℝ)-1) n ⊆ Ioi (-2) from
      fun _ hx => lt_of_lt_of_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) hx.1)
    (hforward n) (fun _ hx => heightExtension_forward L hs.neg_one hs.zero n hx)
    (hS.mono fun _ h _ hx => heightExtension_forward L h.neg_one h.zero n hx) j hu hv
  have hright (n : ℕ) : UniformRate s (fun i => iteratedDeriv j (heightExtension L (T i)))
      (iteratedDeriv j (heightExtension L t)) (Icc (-1) n) := by
    induction n with
    | zero => simpa using hcell 0
    | succ n ih =>
      apply (combine_cells ih (hcell (n+1))).mono
      intro x hx
      rcases le_total x (n:ℝ) with he|he
      · exact Or.inl ⟨hx.1,he⟩
      exact Or.inr ⟨by simpa using he,hx.2⟩
  apply (combine_cells hleft (hright ⌈M⌉₊)).mono
  intro x hx
  rcases le_total x (-1) with he|he
  · exact Or.inl ⟨ham.le.trans (hmin hx),he⟩
  exact Or.inr ⟨he,(hM hx).trans (Nat.le_ceil M)⟩

end TetrationEnergy.Single.Rate
