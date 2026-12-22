import TetrationEnergy.Single.Rate.Estimates.TransferCharts

/-! Passing from bounded to vanishing rescaled differences.
If an interval bound fails, choose an error exceeding i+1 times the target
along a subsequence φ. Dividing the rescaling by i+1 then forces the disk
differences to vanish while the interval error stays above one. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Jets
variable {L κ T d u δ s B : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}
variable {φ : ℕ → ℕ} {v : ∀ i, Data (φ i)} {c : ℕ → ℝ}

private def scale (s : ℝ) (φ : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((φ i:ℝ)+1)^s / ((i:ℝ)+1)

private theorem scale_pos (s : ℝ) (φ : ℕ → ℕ) (i : ℕ) : 0 < scale s φ i := by
  unfold scale
  positivity

private theorem scale_le (s : ℝ) (φ : ℕ → ℕ) (i : ℕ) :
    scale s φ i ≤ ((φ i:ℝ)+1)^s :=
  div_le_self (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem cancel_scale (s : ℝ) (φ : ℕ → ℕ) (i : ℕ) (C : ℝ) :
    scale s φ i * (C * decay s (φ i)) = C / ((i:ℝ)+1) := by
  rw [scale,decay,Real.rpow_neg (by positivity)]
  field_simp

private theorem compact_vanish {V : Set ℂ} {F : ℕ → ℂ → ℂ} (hV : IsOpen V)
    (hb : ∀ K, K ⊆ V → IsCompact K → ∃ C > (0:ℝ),
      ∀ᶠ n in atTop, ∀ w ∈ K, ‖F n w‖ ≤ C * decay s n)
    (hφ : Tendsto φ atTop atTop) :
    TendstoLocallyUniformlyOn (fun i w => (scale s φ i:ℂ) * F (φ i) w) 0 atTop V := by
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact hV).mpr
  intro K hK hk
  obtain ⟨C,_,hc⟩ := hb K hK hk
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  have he : ∀ᶠ i : ℕ in atTop, C/ε < (i:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop _)
  filter_upwards [hφ.eventually hc,he] with i hi hi'
  intro w hw
  rw [Pi.zero_apply,dist_zero_left,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (scale_pos s φ i).le]
  apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hi w hw) (scale_pos s φ i).le)
  rw [cancel_scale,div_lt_iff₀ (by positivity),mul_comm]
  exact (div_lt_iff₀ hε).mp (hi'.trans (lt_add_one _))

private theorem bound_of_scaled {g : ℕ → ℝ → ℝ}
    (h : ∀ ψ : ℕ → ℕ, Tendsto ψ atTop atTop →
      TendstoUniformlyOn (fun i x => scale s ψ i * g (ψ i) x) 0 atTop (Icc 0 1)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1, |g n x| ≤ C * decay s n := by
  by_contra hn
  have hh (i : ℕ) : ∃ n, i ≤ n ∧ ∃ x ∈ Icc (0:ℝ) 1, ((i:ℝ)+1) * decay s n < |g n x| := by
    by_contra! he
    exact hn ⟨(i:ℝ)+1,by positivity,eventually_atTop.mpr ⟨i,he⟩⟩
  choose ψ hψ x hx hbad using hh
  have hu := h ψ (tendsto_atTop_mono hψ tendsto_id)
  obtain ⟨i,hi⟩ := (Metric.tendstoUniformlyOn_iff.mp hu 1 zero_lt_one).exists
  have he := hi (x i) (hx i)
  rw [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs,abs_mul,abs_of_pos (scale_pos s ψ i)] at he
  have hf := (mul_lt_mul_of_pos_left (hbad i) (scale_pos s ψ i)).trans he
  rw [cancel_scale,div_self (by positivity)] at hf
  exact lt_irrefl _ hf

/-- The exponent in the tail estimate may be arbitrarily smaller than the
target exponent. The missing power is absorbed on every smaller tube. -/
theorem TailBound.of_decay {ν : ℝ} (hκ : 1 < κ) (hφ : Tendsto φ atTop atTop)
    (hb : ∀ᶠ i in atTop, κ^(φ i+1)*‖(v i).tail‖ ≤ B * decay ν (φ i))
    (hc : ∀ i, 0 < c i) (hp : ∀ i, c i ≤ ((φ i:ℝ)+1)^s) :
    TailBound κ v c := by
  have hκ' := zero_lt_one.trans hκ
  obtain ⟨k,hk⟩ := exists_nat_ge (s-ν)
  apply TailBound.of_polynomial (C := |B|) (k := k) hφ hc
  filter_upwards [hb] with i hi
  calc
    _ ≤ ((φ i:ℝ)+1)^s * (B * decay ν (φ i)) := mul_le_mul (hp i) hi
      (by positivity) (by positivity)
    _ = B * ((φ i:ℝ)+1)^(s-ν) := by
      rw [decay,mul_left_comm,← Real.rpow_add (by positivity),sub_eq_add_neg]
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul (le_abs_self B)
        (Real.rpow_le_rpow_of_exponent_le (by simp) hk) (by positivity) (abs_nonneg _)

/-- Compact bounds on two open chart pieces covering the real segment
give a uniform bound at every fixed derivative order, with no loss in s. -/
theorem jet_bound_of_tail_on (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    {V₀ V₁ : Set ℂ} (h₀ : IsOpen V₀) (h₀' : V₀ ⊆ disk) (h₁ : IsOpen V₁) (h₁' : V₁ ⊆ disk)
    (hm : ∀ x ∈ Icc (0:ℝ) 1, (x:ℂ) ∈ X '' V₀ ∪ image L X '' V₁)
    (v : ∀ n, Data n)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, EqOn (f n) (v n).raw.value (Icc 0 1))
    {B ν s : ℝ} (hb : ∀ᶠ n : ℕ in atTop, κ^(n+1)*‖(v n).tail‖ ≤ B * decay ν n)
    (ha : ∀ K, K ⊆ V₀ → IsCompact K → ∃ C > (0:ℝ),
      ∀ᶠ n in atTop, ∀ w ∈ K, ‖first X S (v n) w‖ ≤ C * decay s n)
    (hb' : ∀ K, K ⊆ V₁ → IsCompact K → ∃ C > (0:ℝ),
      ∀ᶠ n in atTop, ∀ w ∈ K, ‖second L X S (v n) w‖ ≤ C * decay s n) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (f n) (Icc 0 1) x -
        iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x| ≤ C * decay s n := by
  apply bound_of_scaled (g := fun n x => iteratedDerivWithin j (f n) (Icc 0 1) x -
    iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x)
  intro ψ hψ
  have ht := TailBound.of_decay h.radius hψ (v := fun i => v (ψ i))
    (hψ.eventually hb) (scale_pos s ψ) (scale_le s ψ)
  exact jets_of_charts h hL hs hr h₀ h₀' h₁ h₁' hm hψ (scale_pos s ψ) ht
    (compact_vanish h₀ (F := fun n => first X S (v n)) ha hψ)
    (compact_vanish h₁ (F := fun n => second L X S (v n)) hb' hψ)
    (f := f ∘ ψ) (fun i => hf (ψ i)) j

/-- A bounded rescaled density gives the required tail estimate of order zero. -/
theorem jet_bound_on (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hs : Profile L T d X H S) (hr : ∀ x ∈ Icc (0:ℝ) 1, H x = ↑(D 0 / D x))
    {V₀ V₁ : Set ℂ} (h₀ : IsOpen V₀) (h₀' : V₀ ⊆ disk) (h₁ : IsOpen V₁) (h₁' : V₁ ⊆ disk)
    (hm : ∀ x ∈ Icc (0:ℝ) 1, (x:ℂ) ∈ X '' V₀ ∪ image L X '' V₁)
    (v : ∀ n, Data n) (hg : ∀ n, (v n).Glued L)
    (f : ℕ → ℝ → ℝ) (hf : ∀ n, EqOn (f n) (v n).raw.value (Icc 0 1))
    {B s : ℝ} (hb : ∀ᶠ n : ℕ in atTop, κ^(n+1)*‖(v n).density‖ ≤ B)
    (ha : ∀ K, K ⊆ V₀ → IsCompact K → ∃ C > (0:ℝ),
      ∀ᶠ n in atTop, ∀ w ∈ K, ‖first X S (v n) w‖ ≤ C * decay s n)
    (hb' : ∀ K, K ⊆ V₁ → IsCompact K → ∃ C > (0:ℝ),
      ∀ᶠ n in atTop, ∀ w ∈ K, ‖second L X S (v n) w‖ ≤ C * decay s n) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (f n) (Icc 0 1) x -
        iteratedDerivWithin j (fun t => D 0 / D t) (Icc 0 1) x| ≤ C * decay s n := by
  have hk := zero_lt_one.trans h.radius
  apply jet_bound_of_tail_on h hL hs hr h₀ h₀' h₁ h₁' hm v f hf (B := B) (ν := 0) _ ha hb' j
  filter_upwards [hb] with n hn
  simpa only [decay,neg_zero,Real.rpow_zero,mul_one] using
    (mul_le_mul_of_nonneg_left (tail_le_density ((glued_iff hL _).mp (hg n)))
      (by positivity : 0 ≤ κ^(n+1))).trans hn

end TetrationEnergy.Single.Rate

