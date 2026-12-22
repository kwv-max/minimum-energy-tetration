import TetrationEnergy.Single.Range.RecoverBase
import TetrationEnergy.Single.Rate.Near.Uniform

/-!
# A common estimate for every competitor within a fixed energy factor

For the inverse and tower we compare the finite and analytic flows on
the basic interval first. The analytic limit on all real heights comes
from the interior certificate, including at integral heights.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RangeProof
open Set Filter Topology Welding Rate

variable {L M : ℝ} {K : Set ℝ}

private theorem germ {f g : ℝ → ℝ} (he : EqOn f g (Ioi (-2))) {x : ℝ}
    (hx : x ∈ Ioi (-2:ℝ)) : f =ᶠ[𝓝 x] g :=
  (isOpen_Ioi.eventually_mem hx).mono fun _ hy => he hy

variable (h : Fixed.Certificate L) (ha : HasAtlas L) (hM : 0 ≤ M)
include h ha hM

theorem family_bound (j : ℕ) (hK : IsCompact K) (hs : K ⊆ Ioi (-2))
    (F : ℕ → ℝ → ℝ) (hf : ∀ n, WithinFactor L M n (F n)) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, Recovers L (n+1) (F n) ∧
      CoordinateBounds L j K (F n) (C * decay (exponent L) n) := by
  have hL := h.root.Lpos
  choose v hc he using fun n => contDiff_extension_Icc zero_lt_one
    ((hf n).1.1.contDiffOn (hf n).1.2.1)
  have hv := extension_rate h ha hM hf hc he
  obtain ⟨a,b,hw,hb⟩ := Recover.common_bounds
    (Eventually.of_forall fun n => (hc n).continuous.continuousOn)
    ((hv 0).uniform.tendsto (hv 0).pos) (speed_pos h)
  have hw' := speed_analytic h
  have hA := hv.abel hw hb hc (Recover.abel_analytic hw hw')
    (fun _ hx => Recover.abel_deriv_germ hw hw' hx)
  obtain ⟨A,hA,ha'⟩ := hA.within_congr (uniqueDiffOn_Icc zero_lt_one) (abel_eq h)
    (Eventually.of_forall fun n => recoveredAbel_congr (he n).symm) j
  let t := fun n => finiteSeed n (v n)
  have ht : ∀ᶠ n in atTop, FiniteFlow n (v n) (t n) :=
    hb.mono fun n hn => finiteSeed_spec hn (hc n)
  have hu := flowSeed_spec hw hw'
  have hi := hv.inverse hw hb hu.analytic hu.same
    (ht.mono fun _ hn => hn.same) (ht.mono fun _ hn => hn.regular) hu.ode
    (ht.mono fun _ hn => hn.ode)
  have hei := hu.same.trans (inverse_eq h hw)
  have hei' : ∀ᶠ n in atTop, EqOn (t n) (recoveredInverse (F n)) (Icc (-1) 0) :=
    ht.mono fun n hn => hn.same.trans (recoveredInverse_congr (he n).symm)
  obtain ⟨B,hB,hi'⟩ := hi.within_congr (uniqueDiffOn_Icc (by norm_num : (-1:ℝ) < 0))
    hei hei' j
  have hseed := hu.seed hw
  have hseed' : ∀ᶠ n in atTop, HeightSeed (t n) :=
    (ht.and hb).mono fun _ hn => hn.1.seed hn.2
  have hlim := heightExtension_congr hL hseed hei
  have hsmooth : ∀ᶠ n in atTop, ∀ x ∈ Ioi (-2:ℝ),
      ContDiffAt ℝ j (heightExtension L (t n)) x := by
    filter_upwards [ht,hb,eventually_ge_atTop j] with n hn hn' hj x hx
    exact (hn.smooth hn' hL (hc n) (hf n).1 (he n) x hx).of_le
      (by exact_mod_cast hj.trans (Nat.le_succ n))
  obtain ⟨D,hD,hh⟩ := height_jets_of_rate hL hseed hseed' hi j
    (fun x hx => (kneser_height_analytic_of_certificate h x hx).contDiffAt.congr_of_eventuallyEq
      (germ hlim hx)) hsmooth hK hs
  obtain ⟨S,hS,hv'⟩ := speed_rate h ha hM hf j
  refine ⟨S+A+B+D,by positivity,?_⟩
  filter_upwards [hb,hseed',hei',hv',ha',hi',hh] with n hn hsn hen hvn han hin hhn
  have bound {c : ℝ} (hle : c ≤ S+A+B+D) :
      c * decay (exponent L) n ≤ (S+A+B+D) * decay (exponent L) n :=
    mul_le_mul_of_nonneg_right hle (by unfold decay; positivity)
  have trial : Trial L (n+1) (F n) := (trial_iff hL (Nat.succ_pos n)).mpr (hf n).1
  refine ⟨trial.recovers hL (Nat.succ_pos n) ?_,fun _ hx => (hvn _ hx).trans (bound (by linarith)),
    fun _ hx => (han _ hx).trans (bound (by linarith)),
    fun _ hx => (hin _ hx).trans (bound (by linarith)),?_⟩
  · intro x hx
    rw [he n hx]
    exact hn.pos.trans_le (hn.lower _ hx)
  intro x hx
  have hnow := heightExtension_congr hL hsn hen
  rw [recoveredTower,(tower_jets h j (hs hx)).2.2,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs,← (germ hnow (hs hx)).iteratedDeriv_eq j,
    ← (germ hlim (hs hx)).iteratedDeriv_eq j]
  exact (hhn _ hx).trans (bound (by linarith))

theorem coordinate_bound (j : ℕ) (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ CoordinateBounds L j K g (C * (k:ℝ)^(-exponent L)) := by
  let R := max M 1
  let Q := fun C n g => Recovers L (n+1) g ∧ CoordinateBounds L j K g (C * decay (exponent L) n)
  have hm (n : ℕ) : WithinFactor L R n (minimumSequence L n) :=
    ⟨(minimumSequence_minimizes h.root.Lpos n).1,
      le_mul_of_one_le_left (energyAt_nonneg (n+1) _) (le_max_right _ _)⟩
  have mono {C B : ℝ} {n : ℕ} {g : ℝ → ℝ} (hle : C ≤ B) (hq : Q C n g) : Q B n g :=
    ⟨hq.1,hq.2.mono (mul_le_mul_of_nonneg_right hle (by unfold decay; positivity))⟩
  obtain ⟨C,hC,hb⟩ := uniform_of_sequences (WithinFactor L R) Q (minimumSequence L) hm mono
    (family_bound h ha (hM.trans (le_max_left _ _)) j hK hs)
  refine ⟨C,hC,eventually_order ?_⟩
  filter_upwards [hb] with n hn g hg hg'
  have hnear : WithinFactor L R n g := ⟨(trial_iff h.root.Lpos (Nat.succ_pos n)).mp hg,
    hg'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (energyAt_nonneg _ _))⟩
  simpa only [Q,decay,Nat.cast_add,Nat.cast_one] using hn g hnear

/-- A single threshold and constant for every derivative through J. -/
theorem full_bound (J : ℕ) (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    ∃ C > (0:ℝ), ∀ᶠ k in atTop, J < k ∧ ∀ g, Trial L k g →
      energyAt k g ≤ M * energyAt k (minimumAt L k) →
      Recovers L k g ∧ ∀ j ≤ J, CoordinateBounds L j K g (C * (k:ℝ)^(-exponent L)) := by
  choose C hC hb using fun j => coordinate_bound h ha hM j hK hs
  obtain ⟨D,hD⟩ := ((finite_Iic J).image C).bddAbove
  have hle {j : ℕ} (hj : j ≤ J) : C j ≤ D := hD (mem_image_of_mem _ hj)
  have hall := (eventually_all_finite (finite_Iic J)).mpr fun j _ => hb j
  refine ⟨D,(hC J).trans_le (hle le_rfl),?_⟩
  filter_upwards [eventually_gt_atTop J,hall] with k hk h'
  refine ⟨hk,fun g hg hg' => ⟨(h' J self_mem_Iic g hg hg').1,fun j hj => ?_⟩⟩
  exact (h' j hj g hg hg').2.mono (mul_le_mul_of_nonneg_right (hle hj) (by positivity))

end TetrationEnergy.Single.RangeProof
