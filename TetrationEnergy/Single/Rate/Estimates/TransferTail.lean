import TetrationEnergy.Single.Rate.Estimates.TransferAnalytic

/-! The actual Taylor remainder, including every fixed-order derivative,
is negligible on the interval after any polynomial rescaling. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Jets
variable {L κ T d u δ s B : ℝ} {X U W H S : ℂ → ℂ} {D : ℝ → ℝ}
variable {φ : ℕ → ℕ} {v : ∀ i, Data (φ i)} {c : ℕ → ℝ}

/-- Exponential control of the density leaves room for every polynomial
factor at a smaller radius. -/
theorem TailBound.of_density (hL : 0 < L) (hκ : 1 < κ) (hφ : Tendsto φ atTop atTop)
    (hg : ∀ i, (v i).Glued L)
    (hb : ∀ᶠ i in atTop, κ^(φ i+1)*‖(v i).density‖ ≤ B)
    (hc : ∀ i, 0 < c i) (hp : ∀ i, c i ≤ ((φ i:ℝ)+1)^s) :
    TailBound κ v c := by
  obtain ⟨k,hk⟩ := exists_nat_ge s
  have hκ' := zero_lt_one.trans hκ
  apply TailBound.of_polynomial (C := B) (k := k) hφ hc
  filter_upwards [hb] with i hi
  have h₀ : 1 ≤ (φ i:ℝ)+1 := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have h₁ : c i ≤ ((φ i:ℝ)+1)^k := by
    rw [← Real.rpow_natCast]
    exact (hp i).trans (Real.rpow_le_rpow_of_exponent_le h₀ hk)
  have h₂ : κ^(φ i+1)*‖(v i).tail‖ ≤ B :=
    (mul_le_mul_of_nonneg_left (tail_le_density ((glued_iff hL _).mp (hg i)))
      (by positivity : 0 ≤ κ^(φ i+1))).trans hi
  rw [mul_comm B]
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

/-- Uniform estimate for the remainder in the true integral representation
of the Sobolev function. The comparison polynomial is its left Taylor jet. -/
theorem jet_remainder_scaled (hκ : 1 < κ) (hφ : Tendsto φ atTop atTop)
    (hc : ∀ i, 0 < c i) (ht : TailBound κ v c)
    {f : ℕ → ℝ → ℝ} (hf : ∀ i, EqOn (f i) (v i).raw.value (Icc 0 1)) (j : ℕ) :
    TendstoUniformlyOn (fun i x => c i * (iteratedDerivWithin j (f i) (Icc 0 1) x -
      iteratedDeriv j (v i).left x)) 0 atTop (Icc 0 1) := by
  obtain ⟨r,hr,hr'⟩ := exists_between hκ
  obtain ⟨C,hC⟩ := ht r ⟨hr.le,hr'⟩
  have hr0 := zero_lt_one.trans hr
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [hC,hφ.eventually (eventually_ge_atTop j),
    ((jet_remainder_vanish hr C j).comp hφ).eventually (gt_mem_nhds hε)] with i hi hj he
  intro x hx
  rw [Pi.zero_apply,dist_zero_left,Real.norm_eq_abs,abs_mul,abs_of_pos (hc i),
    iteratedDerivWithin_congr (n := j) (hf i) hx]
  have h₁ : (((φ i + 1).descFactorial (j+1)):ℝ) ≤ ((φ i:ℝ)+1)^(j+1) := by
    exact_mod_cast Nat.descFactorial_le_pow (φ i+1) (j+1)
  have h₂ : c i * ‖(v i).tail‖ ≤ C / r^(φ i) := by
    rw [le_div_iff₀ (by positivity)]
    exact (le_of_eq (by ring : c i * ‖(v i).tail‖ * r^(φ i) =
      c i * (r^(φ i) * ‖(v i).tail‖))).trans hi
  apply lt_of_le_of_lt _ he
  apply (mul_le_mul_of_nonneg_left (jet_remainder_le (v i) hx hj) (hc i).le).trans
  rw [mul_left_comm]
  exact mul_le_mul h₁ h₂ (mul_nonneg (hc i).le (norm_nonneg _)) (by positivity)

end TetrationEnergy.Single.Rate

