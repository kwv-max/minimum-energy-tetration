import TetrationEnergy.GaussianArc

/-! 고정된 두 모서리에서 폭을 적분한 균등 오차와 실제 최소쌍에의 적용. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Seam
open Set Sector MeasureTheory Jets RealScale Filter Topology

variable {Y L m β H C : ℝ} {a b : Corner Y L m} {T : Set ℂ} {A : Abel} {G : ℂ → ℂ}

private lemma exp_gain {k : ℕ} (hk : 3 ≤ k) (hβ : 0 < β) :
    (k * Real.sqrt k) * (β/2)^2 ≤ Real.exp (k*β) := by
  have h : (1:ℝ) ≤ k := by exact_mod_cast (show 1 ≤ k by omega)
  have h' : Real.sqrt (k:ℝ) ≤ k := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [Real.sq_sqrt (by positivity)]
    nlinarith
  calc
    _ ≤ (k*β/2)^2 := by
      apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h' (Nat.cast_nonneg k))
        (sq_nonneg (β/2))).trans
      exact le_of_eq (by ring)
    _ ≤ Real.exp (k*β/2)^2 := pow_le_pow_left₀ (by positivity)
      (by linarith [Real.add_one_le_exp (k*β/2)]) _
    _ = _ := by rw [sq,← Real.exp_add,add_halves]

theorem Charts.sharp (h : Charts A a b G T C H)
    (hy : 0 < Y) (hl : 0 ≤ L) (hm : m ∈ unitI) (hπ : L*Y ≤ Real.pi)
    (h0 : 0 ∈ lens Y L m) :
    ∃ R : ℝ, ∀ᶠ k : ℕ in atTop, ∀ u ∈ Admissible k L, energy Y⁻¹ u ≤ (Real.log k)^2 →
      ∀ x ∈ unitI, ‖↑(primitive u x) - G x‖ ≤ R * Real.log k / (k * Real.sqrt k) := by
  obtain ⟨β,hβ,he⟩ := h.exp_error hy hl hm hπ h0
  obtain ⟨d,hd,hr⟩ := outer_of_parts a b hy hl hm hπ h0 partsOnUnit
  obtain ⟨R,ha⟩ := one_end a hy h.positive hd
  obtain ⟨S,hb⟩ := one_end b hy h.positive hd
  let B := (1+3*C) * (rawBudget Y + cost Y L m)
  refine ⟨R+S+B/(β/2)^2,?_⟩
  filter_upwards [he,hr,eventually_ge_atTop 3] with k hk ho hk3 u hu hen x hx
  obtain ⟨q⟩ := h.cuts x hx
  obtain ⟨hi,herr⟩ := hk u hu hen x hx q
  have hh := ho u hu hen
  have ha' := ha k hk3 u hen (fun z hz => hh z (Or.inl hz)) q.c
    (q.kernel_cont q.upper q.geom.edges.1 (Or.inl rfl)) q.up
  have hb' := hb k hk3 u hen (fun z hz => hh z (Or.inr hz)) q.d
    (q.kernel_cont q.lower q.geom.edges.2.1 (Or.inr (Or.inl rfl))) q.down
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hd0 : 0 < k * Real.sqrt k := by positivity
  have hrem : ‖q.error u‖ * (k * Real.sqrt k) ≤ B/(β/2)^2 * Real.log k := by
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (half_pos hβ))
    rw [mul_assoc]
    apply (mul_le_mul_of_nonneg_left (exp_gain hk3 hβ) (norm_nonneg (q.error u))).trans
    apply (mul_le_mul_of_nonneg_right herr (Real.exp_pos _).le).trans
    exact le_of_eq (by unfold Size B; field_simp)
  rw [hi, le_div_iff₀ hd0]
  apply (mul_le_mul_of_nonneg_right ((norm_add_le _ _).trans
    (add_le_add (norm_add_le _ _) le_rfl)) hd0.le).trans
  rw [add_mul,add_mul]
  exact (add_le_add (add_le_add ha' hb') hrem).trans (le_of_eq (by ring))


theorem Charts.minimizer_rate (h : Charts A a b G T C H)
    (hy : 0 < Y) (hl : 0 ≤ L) (hm : m ∈ unitI) (hπ : L*Y ≤ Real.pi)
    (h0 : 0 ∈ lens Y L m) {B : ℝ} (hc : Comparison Y L B G) :
    ∃ R : ℝ, ∀ᶠ k : ℕ in atTop, ∀ (r : ℝ) (u : Space k), Minimizes L r u →
      ∀ x ∈ unitI, ‖↑(primitive u x) - G x‖ ≤ R * Real.log k / (k * Real.sqrt k) := by
  obtain ⟨R,he⟩ := h.sharp hy hl hm hπ h0
  refine ⟨R,?_⟩
  filter_upwards [he,competitor hy hc] with k hk hv r u hu
  obtain ⟨v,hv⟩ := hv
  have hle := hu.2 _ _ hv
  have hscale := (comparison k (normal u) hu.1.1 hle).1
  have hr : 0 < r := hu.1.1
  have he' : energy Y⁻¹ u ≤ energy r u := by
    rw [energy_formula _ (inv_pos.mpr hy),energy_formula _ hr]
    apply le_of_mul_le_mul_left _ (pow_pos hr 2)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hle 2)
      (by unfold scaledSum; positivity)).trans hscale
  exact hk u hu.1.2.1 (he'.trans hu.1.2.2)

end TetrationEnergy.Seam
