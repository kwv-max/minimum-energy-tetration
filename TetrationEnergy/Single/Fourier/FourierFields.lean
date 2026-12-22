import TetrationEnergy.Single.Fourier.FourierChart
import TetrationEnergy.Single.Montel.MontelChart
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
The two scaled polynomial pullbacks satisfy all strip regularity conditions
by the disk corner estimates. Conjugation symmetry is inherited from X.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Set Filter Topology Metric Real
open Complex (I)
open scoped ComplexConjugate

variable {T p d L : ℝ} {X P : ℂ → ℂ} {z : ℂ}

private theorem denominator_far (T : ℝ) (z : ℂ) (hz : Real.log 2 ≤ |z.re|) :
    Real.exp z.re ≤ 4 * Real.exp (-|z.re|) * ‖1 - circleMap 0 1 T * Complex.exp z‖^2 := by
  let v := circleMap 0 1 T * Complex.exp z
  have hv : ‖v‖ = Real.exp z.re := by simp [v, Complex.norm_exp]
  have ha : |1 - Real.exp z.re| ≤ ‖1 - v‖ := by
    simpa [hv] using abs_norm_sub_norm_le (1:ℂ) v
  have ht : 2 ≤ Real.exp |z.re| := by
    simpa only [Real.exp_log (by norm_num : (0:ℝ) < 2)] using Real.exp_le_exp.mpr hz
  have he := Real.exp_pos z.re
  rcases le_total 0 z.re with hp | hp
  · rw [abs_of_nonneg hp] at ht
    rw [abs_of_nonneg hp, Real.exp_neg]
    have hh : Real.exp z.re ≤ 2 * ‖1 - v‖ :=
      by linarith [neg_le_abs (1 - Real.exp z.re)]
    rw [mul_assoc, inv_mul_eq_div, ← mul_div_assoc, le_div_iff₀ he]
    nlinarith only [pow_le_pow_left₀ he.le hh 2]
  · rw [abs_of_nonpos hp, Real.exp_neg] at ht
    have hh := (le_inv_comm₀ (by norm_num) he).mp ht
    have h1 : 1 ≤ 2 * ‖1 - v‖ := by linarith [le_abs_self (1 - Real.exp z.re)]
    rw [abs_of_nonpos hp, neg_neg, mul_comm 4, mul_assoc]
    exact le_mul_of_one_le_right he.le
      (by nlinarith only [pow_le_pow_left₀ zero_le_one h1 2])

theorem chi_factor_le (hT : T ∈ Ioo 0 π) (hz : z ∈ closedStrip)
    (hfar : Real.log 2 ≤ |z.re|) :
    ‖diskFactor T (chi T z)‖ ≤ 16 * sin T ^ 2 * Real.exp (-|z.re|) := by
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr (chi_den_ne hT hz)) 2)
  rw [chi_factor hT hz]
  exact (mul_le_mul_of_nonneg_left (denominator_far T z hfar)
    (show 0 ≤ 4 * sin T ^ 2 by positivity)).trans_eq (by ring)

/-- Common chart hypotheses, valid both for X and for exp(L X). -/
structure Chart (T p : ℝ) (X : ℂ → ℂ) : Prop where
  angle : T ∈ Ioo 0 π
  positive : 0 < p
  continuous : ContinuousOn X (closedBall (0:ℂ) 1)
  analytic : ∀ z ∈ away T, AnalyticAt ℂ X z
  nonzero : ∀ z ∈ away T, deriv X z ≠ 0
  reciprocal : CornerControl T p (fun z => (deriv X z)⁻¹)

theorem leftChart (h : DiskGeometry T d X) : Chart T (1-d) X :=
  ⟨h.angle, sub_pos.mpr h.exponent, h.continuous, h.analytic, h.regular, h.reciprocal⟩

theorem rightChart (h : DiskGeometry T d X) (hL : 0 < L) :
    Chart T (1-d) (image L X) := by
  refine ⟨h.angle, sub_pos.mpr h.exponent, h.image_continuous L, ?_, ?_, h.image_reciprocal hL⟩
  · intro w hw
    exact (analyticAt_const.mul (h.analytic w hw)).cexp
  · intro w hw
    have hd := (((h.analytic w hw).differentiableAt.hasDerivAt.const_mul (L:ℂ)).cexp).deriv
    change deriv (image L X) w = image L X w * (L * deriv X w) at hd
    rw [hd]
    exact mul_ne_zero (Complex.exp_ne_zero _)
      (mul_ne_zero (Complex.ofReal_ne_zero.mpr hL.ne') (h.regular w hw))

theorem chi_decay (hT : T ∈ Ioo 0 π) {F : ℂ → ℂ} (h : CornerControl T p F) (hp : 0 < p) :
    ∃ C : ℝ, 0 < C ∧ ∀ z ∈ closedStrip, Real.log 2 ≤ |z.re| →
      ‖F (chi T z)‖ ≤ C * Real.exp (-p * |z.re|) := by
  obtain ⟨M, hM, hb⟩ := h.bound
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  refine ⟨M * (16 * sin T^2)^p, by positivity, ?_⟩
  intro z hz hfar
  refine (hb _ (chi_mem_away hT hz)).trans ?_
  refine (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) (chi_factor_le hT hz hfar) hp.le) hM.le).trans_eq ?_
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.exp_mul,
    show -|z.re| * p = -p * |z.re| by ring, mul_assoc]

theorem Chart.scaled_regular (h : Chart T p X) (hP : Differentiable ℂ P) (c : ℝ) :
    Regular (scaledPull T c P X) := by
  have he (z : ℂ) (hz : z ∈ closedStrip) :
      DifferentiableAt ℂ (scaledPull T c P X) z := by
    have ha := h.analytic _ (chi_mem_away h.angle hz)
    have hb := (hP _).comp (chi T z) ha.differentiableAt
    exact differentiableAt_const _ |>.mul ((hb.div ha.deriv.differentiableAt
      (h.nonzero _ (chi_mem_away h.angle hz))).comp z (chi_analytic h.angle hz).differentiableAt)
  have hc : CornerControl T p (pull P X) := by
    apply (h.reciprocal.continuousOn_mul (hP.continuous.comp_continuousOn h.continuous)).congr
    exact fun _ _ => div_eq_mul_inv _ _
  obtain ⟨C, _, hb⟩ := chi_decay h.angle hc h.positive
  apply Regular.of_eventual (a := p) (C := ‖(c:ℂ)‖ * C) (R := Real.log 2)
    (fun z hz => (he z hz).continuousAt.continuousWithinAt)
    (fun z hz => (he z (open_subset_closed hz)).differentiableWithinAt) h.positive
  intro z hz hfar
  rw [scaledPull, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hb z hz hfar) (norm_nonneg _)

theorem scaled_regular (h : DiskGeometry T d X) (hL : 0 < L) {n : ℕ} (v : Data n) (c : ℝ) :
    Regular (scaledPull T c v.A X) ∧ Regular (scaledPull T c v.B (image L X)) :=
  ⟨(leftChart h).scaled_regular (by unfold Data.A; fun_prop) c,
    (rightChart h hL).scaled_regular (by unfold Data.B Data.A; fun_prop) c⟩

private theorem conj_away (T : ℝ) : MapsTo (conj : ℂ → ℂ) (away T) (away T) := by
  intro w hw
  refine ⟨mem_closedBall_zero_iff.mpr (by simpa using mem_closedBall_zero_iff.mp hw.1), ?_⟩
  intro hc
  apply hw.2
  rcases hc with h | h
  · right
    simpa only [mem_singleton_iff, Complex.conj_conj, conj_circleMap_zero] using congrArg conj h
  · left
    simpa only [Complex.conj_conj, conj_circleMap_zero, neg_neg] using congrArg conj h

private theorem conjugate_extend {f : ℂ → ℂ} (hc : ContinuousOn f (away T))
    (he : ∀ w ∈ disk, f (conj w) = conj (f w)) :
    ∀ w ∈ away T, f (conj w) = conj (f w) := by
  have h : EqOn (f ∘ conj) (conj ∘ f) disk := fun w hw => he w hw
  apply h.of_subset_closure (hc.comp (by fun_prop) (conj_away T))
    (continuous_star.comp_continuousOn hc) (ball_subset_away T)
  rw [disk, closure_ball _ one_ne_zero]
  exact fun _ hw => hw.1

theorem Chart.deriv_conj (h : Chart T p X)
    (hX : ∀ w ∈ disk, X (conj w) = conj (X w)) :
    ∀ w ∈ away T, deriv X (conj w) = conj (deriv X w) := by
  have hc : ContinuousOn (deriv X) (away T) :=
    fun w hw => (h.analytic w hw).deriv.continuousAt.continuousWithinAt
  apply conjugate_extend hc
  intro w hw
  have h' : (conj ∘ X ∘ conj) =ᶠ[𝓝 w] X := by
    filter_upwards [isOpen_ball.mem_nhds hw] with z hz
    simp only [Function.comp_apply, hX z hz, Complex.conj_conj]
  have he := h'.deriv_eq
  rw [deriv_conj_conj] at he
  simpa only [Function.comp_apply, Complex.conj_conj] using congrArg conj he

theorem Chart.scaled_reflects (h : Chart T p X)
    (hX : ∀ w ∈ disk, X (conj w) = conj (X w))
    (hP : ∀ w, P (conj w) = conj (P w)) (c : ℝ) : Reflects (scaledPull T c P X) := by
  have hb (x y : ℝ) (hy : y ∈ Icc 0 π) :
      trace (scaledPull T c P X) y (-x) = conj (trace (scaledPull T c P X) y x) := by
    have hz := ofReal_add_mul_I_mem x hy
    have hw := chi_mem_away h.angle hz
    have he : (↑(-x):ℂ) + y * I = -conj ((x:ℂ) + y * I) := by
      simp
      ring
    rw [trace, trace, scaledPull, scaledPull, he, chi_reflect h.angle hz, pull, pull,
      h.deriv_conj hX _ hw, conjugate_extend (h.continuous.mono (fun _ h' => h'.1)) hX _ hw,
      hP, map_mul, map_div₀, Complex.conj_ofReal]
  exact ⟨fun x => hb x 0 (left_mem_Icc.mpr pi_pos.le),
    fun x => hb x π (right_mem_Icc.mpr pi_pos.le)⟩

theorem scaled_reflects (h : DiskGeometry T d X) (hL : 0 < L)
    (hX : ∀ w ∈ disk, X (conj w) = conj (X w)) {n : ℕ} (v : Data n) (c : ℝ) :
    Reflects (scaledPull T c v.A X) ∧ Reflects (scaledPull T c v.B (image L X)) := by
  have hY (w : ℂ) (hw : w ∈ disk) : image L X (conj w) = conj (image L X w) := by
    simp [image, hX w hw, ← Complex.exp_conj]
  exact ⟨(leftChart h).scaled_reflects hX (by intro w; simp [Data.A]) c,
    (rightChart h hL).scaled_reflects hY (by intro w; simp [Data.B, Data.A]) c⟩

end TetrationEnergy.Single.Strip
