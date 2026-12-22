import TetrationEnergy.Single.Fourier.FourierControl

/-!
Geometric comparison near the left end of the strip. The two directions
use one argument, interchanging X and Y and changing the sign of Δ.
All end-matching conditions are independent of the polynomial datum.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Set Filter Topology Metric Real MeasureTheory
open Complex (I)

/-- A boundary arc maps into the other chart in the overlap. Near its
left end the same point is represented at a perturbed interior shift.
The derivative ratio is expressed in the original disk coordinate. -/
structure EndMatch (T κ y : ℝ) (D : ℂ) (U V : ℂ → ℂ) : Prop where
  arc : ∀ x : ℝ, U (chi T (delta x y)) ∈ V '' disk ∩ tube κ
  corner : U (circleMap 0 1 T) ∈ tube κ
  shift : ∃ A : ℝ, ∀ᶠ x : ℝ in atBot, ∃ w : ℂ,
    ‖w - (delta x y + D)‖ ≤ A * Real.exp x ∧
    U (chi T (delta x y)) = V (chi T w) ∧
    ‖deriv V (chi T w) / deriv U (chi T (delta x y)) - Complex.exp (-D)‖ ≤ A * Real.exp x

structure ShiftGeometry (L κ T u δ : ℝ) (X : ℂ → ℂ) : Prop where
  bottom : EndMatch T κ 0 (delta u δ) (image L X) X
  top : EndMatch T κ π (-delta u δ) X (image L X)

variable {T p κ L y u δ : ℝ} {D : ℂ} {U V X : ℂ → ℂ}

@[simp] theorem delta_re (x y : ℝ) : (delta x y).re = x := by simp [delta]
@[simp] theorem delta_im (x y : ℝ) : (delta x y).im = y := by simp [delta]

theorem chi_tendsto_left (T y : ℝ) :
    Tendsto (fun x => chi T (delta x y)) atBot (𝓝 (circleMap 0 1 T)) := by
  have ht : Tendsto (fun x => Complex.exp (delta x y)) atBot (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Complex.norm_exp, delta_re] using Real.tendsto_exp_atBot
  simpa only [chi, mul_zero, sub_zero, div_one] using!
    (ht.const_sub (circleMap 0 1 T)).div
      ((ht.const_mul (circleMap 0 1 T)).const_sub 1) (by simp)

/-- The corner is strictly inside the tube, giving a fixed margin for
all sufficiently negative x. -/
theorem EndMatch.margin (hm : EndMatch T κ y D U V)
    (hU : Chart T p U) (hy : y ∈ Icc 0 π) :
    ∃ R, 0 < R ∧ R < κ ∧ ∀ᶠ x : ℝ in atBot,
      max ‖U (chi T (delta x y))‖ ‖U (chi T (delta x y)) - 1‖ ≤ R := by
  let a := circleMap 0 1 T
  obtain ⟨R, hR, hR'⟩ := exists_between (show max ‖U a‖ ‖U a - 1‖ < κ from hm.corner)
  have ht : Tendsto (fun x => chi T (delta x y)) atBot (𝓝[closedBall (0:ℂ) 1] a) :=
    tendsto_nhdsWithin_iff.mpr ⟨chi_tendsto_left T y,
      Eventually.of_forall fun x => (chi_mem_away hU.angle (ofReal_add_mul_I_mem x hy)).1⟩
  have hv := (hU.continuous a (circleMap_mem_closedBall _ zero_le_one _)).tendsto.comp ht
  refine ⟨R, ((norm_nonneg _).trans (le_max_left _ _)).trans_lt hR, hR', ?_⟩
  filter_upwards [hv.eventually ((tube_open R).mem_nhds hR)] with x hx
  exact (show max ‖U (chi T (delta x y))‖ ‖U (chi T (delta x y)) - 1‖ < R from hx).le

/-- A bound for the rescaled difference on any strictly smaller tube. -/
def TubeAgreement (κ : ℝ) (P Q : ℕ → ℂ → ℂ) (c : ℕ → ℝ) : Prop :=
  ∀ R, 0 < R → R < κ → ∀ᶠ i in atTop, ∀ z : ℂ, max ‖z‖ ‖z - 1‖ ≤ R →
    ‖(c i:ℂ) * P i z - (c i:ℂ) * Q i z‖ ≤ 1

variable {P Q : ℕ → ℂ → ℂ} {c : ℕ → ℝ}

theorem TubeAgreement.symm (h : TubeAgreement κ P Q c) : TubeAgreement κ Q P c := by
  intro R hR hk
  filter_upwards [h R hR hk] with i hi z hz
  rw [norm_sub_rev]
  exact hi z hz

theorem tubeAgreement_of_data (hκ : 1 < κ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) (v : ∀ i, Data (φ i))
    (hc : ∀ i, 0 < c i) (hb : ∀ᶠ i in atTop, c i * cost κ (v i) ≤ 1) :
    TubeAgreement κ (fun i => (v i).B) (fun i => (v i).A) c := by
  intro R hR hR'
  have hk := zero_lt_one.trans hκ
  have hsmall : R / κ < 1 := (div_lt_one hk).mpr hR'
  have ht : Tendsto (fun n : ℕ => ((n:ℝ) + 1) * (R/κ)^n * 1) atTop (𝓝 0) := by
    simpa only [add_mul, one_mul, mul_one, pow_one, zero_add] using
      ((tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_pos hR hk).le hsmall).add
        (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hR hk).le hsmall))
  filter_upwards [hb, (ht.comp hφ).eventually (gt_mem_nhds zero_lt_one)] with i hi ht' z hz
  exact (scaled_rem_bound hκ (v i) (hc i).le hi hz).trans (le_of_lt ht')

/-- The entire far left tail has a common integrable majorant, independently
of the decay constants of each of the scaled polynomials. -/
theorem EndMatch.bound (hm : EndMatch T κ y D U V)
    (hU : Chart T p U) (hV : Chart T p V) (hy : y ∈ Icc 0 π)
    (hD : y + D.im ∈ Ioo 0 π) (ha : TubeAgreement κ P Q c)
    (hg : ∀ᶠ i in atTop, DiskGrowth T 1 (fun v => (c i:ℂ) * pull (Q i) V v))
    (hq : ∀ i, Regular (scaledPull T (c i) (Q i) V)) :
    ∃ M C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x ≤ M,
      ‖defect D (scaledPull T (c i) (P i) U) (scaledPull T (c i) (Q i) V) (delta x y)‖ ≤
        C * (Real.exp (p*x) + Real.exp x) := by
  obtain ⟨A, hshift⟩ := hm.shift
  obtain ⟨R, hR, hR', hsub⟩ := hm.margin hU hy
  obtain ⟨C, hC, hc⟩ := chi_decay hU.angle hU.reciprocal hU.positive
  obtain ⟨r, B, hI⟩ := interior_bound hU.angle hD
  have ht : Tendsto (fun x : ℝ => A * Real.exp x) atBot (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul A
  have hs := hshift.and (hsub.and ((eventually_le_atBot (-Real.log 2)).and
    (ht.eventually (gt_mem_nhds (lt_min zero_lt_one hI.radius)))))
  obtain ⟨M, hM⟩ := eventually_atBot.1 hs
  let K := perturbationConstant D A r B
  refine ⟨M, max C K, hC.le.trans (le_max_left _ _), ?_⟩
  filter_upwards [ha R hR hR', hg] with i hi hg' x hx
  obtain ⟨⟨w, hw, he, hd⟩, hm', hx', hsmall⟩ := hM x hx
  have hx0 : x ≤ 0 := hx'.trans (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))
  have hz : delta x y ∈ closedStrip := ofReal_add_mul_I_mem x hy
  have hI' : InteriorBound T (delta x y + D).im r B := by simpa using hI
  have h1 := hw.trans_lt (lt_min_iff.mp hsmall).1
  have hr := hw.trans_lt (lt_min_iff.mp hsmall).2
  have hw' : w ∈ openStrip := hI'.inside _ rfl (by simpa [mem_ball, dist_eq_norm] using hr)
  have hd' := hV.nonzero _ (chi_mem_away hV.angle (open_subset_closed hw'))
  have hnear := defect_bound hz hI' h1.le hr (by simpa only [delta_re] using hw)
    he hd' (by simpa only [delta_re] using hd) (hi _ hm') hg' (hq i)
  have hc' := hc _ hz (by rw [delta_re, abs_of_nonpos hx0]; linarith)
  rw [delta_re, abs_of_nonpos hx0, neg_mul_neg] at hc'
  rw [delta_re] at hnear
  rw [mul_add]
  exact hnear.trans (add_le_add
    (hc'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))

end TetrationEnergy.Single.Strip
