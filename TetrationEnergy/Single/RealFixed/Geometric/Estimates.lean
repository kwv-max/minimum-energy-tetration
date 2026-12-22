import TetrationEnergy.Single.RealFixed.Geometric.Transfer
import TetrationEnergy.Single.RealFixed.Geometric.Velocity
import TetrationEnergy.Single.RealFixed.Recovery

/-! Uniform geometric estimates for all four coordinates on their full real domains. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real


open Set Filter Topology Rate
variable {L s M : ℝ} (p : Param L)

theorem Param.geometric_speed (ht : p.t < 1) (hs : 1 < s) (he : p.F s = s)
    (hM : 0 ≤ M) {o : ℕ → ℕ} (ho : Tendsto o atTop atTop)
    (hδ : ∀ i, profile s (o i) ≤ 2 * decay 1 i)
    {v : ℕ → ℝ → ℝ} (hv : ∀ n, WithinFactor L M (o n) (v n)) (j : ℕ) :
    UniformRate 1 (fun n => iteratedDerivWithin j (v n) (Icc 0 1))
      (iteratedDerivWithin j p.speed (Icc 0 1)) (Icc 0 1) := by
  let C := √M * expCost p.t s + factorJet p.t j * expError L p.t s (√M)
  refine ⟨(|C|+1)*2,by positivity,?_⟩
  filter_upwards [ho.eventually (p.jet_exp ht hs he (sqrt_nonneg M) j)] with i hi x hx
  have h : Trial L (o i+1) (v i) := (trial_iff p.Lpos (Nat.succ_pos _)).mpr (hv i).1
  obtain ⟨d,hd,hv'⟩ := trial_pack p.Lpos hM h (hv i).2
  have hh : EqOn (v i) d.raw.value (Icc 0 1) := fun y hy =>
    (hv' hy).trans (raw_value d hy).symm
  rw [iteratedDerivWithin_congr hh hx,mul_assoc]
  exact (hi d hd x hx).trans (mul_le_mul
    ((le_abs_self C).trans (le_add_of_nonneg_right zero_le_one))
    (hδ i) (profile_pos (zero_lt_one.trans hs) _).le (by positivity))

theorem Param.geometric_order (ht : p.t < 1) (hs : 1 < s) (he : p.F s = s)
    (hM : 0 ≤ M) (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ Bounds L p.speed j (Ioi (-2)) g (C * (k:ℝ) * (1/s)^k) := by
  let R := max M 1
  let Q := fun E n g => Recovers L (n+1) g ∧ Bounds L p.speed j (Ioi (-2)) g E
  have hm (n : ℕ) : WithinFactor L R n (minimumSequence L n) :=
    ⟨(minimumSequence_minimizes p.Lpos n).1,
      le_mul_of_one_le_left (energyAt_nonneg (n+1) _) (le_max_right _ _)⟩
  have mono {C B : ℝ} {n : ℕ} {g : ℝ → ℝ} (hle : C ≤ B) (hq : Q C n g) : Q B n g :=
    ⟨hq.1,hq.2.mono hle⟩
  have h₀ := zero_lt_one.trans hs
  have hR : 0 ≤ R := hM.trans (le_max_left _ _)
  obtain ⟨C,hC,hb⟩ := transfer_profile (WithinFactor L R) Q (minimumSequence L)
    hm (profile_pos h₀) (profile_zero hs) mono (fun o ho hδ F hf =>
      p.family_at ho j Set.Subset.rfl F hf (p.geometric_speed ht hs he hR ho hδ hf))
  refine ⟨C*s,by positivity,eventually_order ?_⟩
  filter_upwards [hb] with n hn g hg hg'
  have hnear : WithinFactor L R n g := ⟨(trial_iff p.Lpos (Nat.succ_pos n)).mp hg,
    hg'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (energyAt_nonneg _ _))⟩
  rw [show C*s*((n+1:ℕ):ℝ)*(1/s)^(n+1) = C * profile s n by
    rw [profile,pow_succ,one_div,inv_pow,Nat.cast_add_one]; field_simp]
  exact hn g hnear

/-- Same constant for all derivatives up to the requested order. -/
theorem Param.geometric (ht : p.t < 1) (hs : 1 < s) (he : p.F s = s)
    (hM : 0 ≤ M) (J : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, J < k ∧ ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ ∀ j ≤ J,
        Bounds L p.speed j (Ioi (-2)) g (C * (k:ℝ) * (1/s)^k) := by
  choose C hC hb using fun j => p.geometric_order ht hs he hM j
  obtain ⟨D,hD⟩ := ((finite_Iic J).image C).bddAbove
  have hle {j : ℕ} (hj : j ≤ J) : C j ≤ D := hD (mem_image_of_mem _ hj)
  have hall := (eventually_all_finite (finite_Iic J)).mpr fun j _ => hb j
  have h0 := zero_lt_one.trans hs
  refine ⟨D,(hC J).trans_le (hle le_rfl),?_⟩
  filter_upwards [eventually_gt_atTop J,hall] with k hk h'
  refine ⟨hk,fun g hg hg' => ⟨(h' J self_mem_Iic g hg hg').1,fun j hj => ?_⟩⟩
  exact (h' j hj g hg hg').2.mono (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (hle hj) (Nat.cast_nonneg _)) (by positivity))

end TetrationEnergy.Single.RealFixed
