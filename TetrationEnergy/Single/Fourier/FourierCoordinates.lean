import TetrationEnergy.Single.Fourier.FourierLeft
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic

/-!
Construction of the perturbed shift from a common analytic coordinate.
For t = exp z the change t ↦ t exp(b(t)) is regular at 0. Its local
inverse produces the correction in strip coordinates. Differentiating
the resulting exact match supplies the multiplier error as well.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Set Filter Topology Metric Real
open Complex (I)

variable {T p y κ L u δ : ℝ} {D : ℂ} {b J U V X : ℂ → ℂ}

/-- Undo the common correction b after an exact translation by D. -/
theorem analytic_correction (hb : AnalyticAt ℂ b 0) (D : ℂ) :
    ∃ J : ℂ → ℂ, AnalyticAt ℂ J 0 ∧ J 0 = 0 ∧
      ∀ᶠ t : ℂ in 𝓝 0, J t + b (t * Complex.exp (D + J t)) = b t := by
  let f := fun t : ℂ => t * Complex.exp (b t)
  have hf : AnalyticAt ℂ f 0 := analyticAt_id.mul hb.cexp
  have h0 : f 0 = 0 := zero_mul _
  have hd : deriv f 0 ≠ 0 := by
    rw [show deriv f 0 = _ from
      ((hasDerivAt_id' (0:ℂ)).mul hb.cexp.differentiableAt.hasDerivAt).deriv]
    simp [Complex.exp_ne_zero]
  let g := hf.hasStrictDerivAt.localInverse _ _ _ hd
  have hg : AnalyticAt ℂ g 0 := h0 ▸ (show AnalyticAt ℂ g (f 0) from hf.analyticAt_localInverse hd)
  have hgf : g (f 0) = 0 := HasStrictFDerivAt.localInverse_apply_image ..
  have hg0 : g 0 = 0 := by rwa [h0] at hgf
  have hfg : ∀ᶠ x in 𝓝 0, f (g x) = x := by
    have hfg' : ∀ᶠ x in 𝓝 (f 0), f (g x) = x := hf.hasStrictDerivAt.eventually_right_inverse hd
    rwa [h0] at hfg'
  let m := fun t : ℂ => Complex.exp D * f t
  have hm : AnalyticAt ℂ m 0 := analyticAt_const.mul hf
  have hm0 : m 0 = 0 := by simp [m, h0]
  let k := g ∘ m
  have hk : AnalyticAt ℂ k 0 := (show AnalyticAt ℂ g (m 0) by rwa [hm0]).comp hm
  have hk0 : k 0 = 0 := by simp [k, hm0, hg0]
  refine ⟨fun t => b t - b (k t), hb.sub ((show AnalyticAt ℂ b (k 0) by rwa [hk0]).comp hk),
    by simp [hk0], ?_⟩
  have ht : Tendsto m (𝓝 0) (𝓝 0) := by
    simpa only [hm0] using hm.continuousAt.tendsto
  filter_upwards [ht.eventually hfg] with t he
  have he' : k t * Complex.exp (b (k t)) = Complex.exp D * (t * Complex.exp (b t)) := he
  have hid : t * Complex.exp (D + (b t - b (k t))) = k t := by
    apply mul_right_cancel₀ (Complex.exp_ne_zero (b (k t)))
    rw [he', mul_assoc, ← Complex.exp_add, add_assoc, sub_add_cancel, Complex.exp_add]
    ring
  rw [hid, sub_add_cancel]

private def mobius (T : ℝ) (t : ℂ) :=
  (circleMap 0 1 T - t) / (1 - circleMap 0 1 T * t)

private theorem mobius_analytic (T : ℝ) : AnalyticAt ℂ (mobius T) 0 := by
  unfold mobius
  exact AnalyticAt.div (by fun_prop) (by fun_prop) (by simp)

private theorem mobius_deriv (T : ℝ) :
    deriv (mobius T) 0 = (circleMap 0 1 T)^2 - 1 := by
  let a := circleMap 0 1 T
  have hd := ((hasDerivAt_id' (0:ℂ)).const_sub a).div
    (((hasDerivAt_id' (0:ℂ)).const_mul a).const_sub 1) (by simp)
  rw [show deriv (mobius T) 0 = _ from hd.deriv]
  dsimp only [a]
  ring

private theorem mobius_deriv_ne (hT : T ∈ Ioo 0 π) : deriv (mobius T) 0 ≠ 0 := by
  rw [mobius_deriv, show (circleMap 0 1 T)^2 - 1 =
    (circleMap 0 1 T - 1) * (circleMap 0 1 T + 1) by ring]
  have hs := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  apply mul_ne_zero
  · intro he
    have hh := congrArg Complex.im he
    simp [circleMap_zero_im] at hh
    linarith
  · intro he
    have hh := congrArg Complex.im he
    simp [circleMap_zero_im] at hh
    linarith

private def moved (T : ℝ) (D : ℂ) (J : ℂ → ℂ) (t : ℂ) :=
  mobius T (t * Complex.exp (D + J t))

private theorem moved_analytic (T : ℝ) (D : ℂ) (hJ : AnalyticAt ℂ J 0) :
    AnalyticAt ℂ (moved T D J) 0 := by
  let f := fun t : ℂ => t * Complex.exp (D + J t)
  have he : AnalyticAt ℂ f 0 := analyticAt_id.mul (analyticAt_const.add hJ).cexp
  have hm : AnalyticAt ℂ (mobius T) (f 0) := by simpa [f] using mobius_analytic T
  exact hm.comp he

private theorem moved_deriv (T : ℝ) (D : ℂ) (hJ : AnalyticAt ℂ J 0) (hJ0 : J 0 = 0) :
    deriv (moved T D J) 0 = deriv (mobius T) 0 * Complex.exp D := by
  let f := fun t : ℂ => t * Complex.exp (D + J t)
  have hd : HasDerivAt f (Complex.exp D) 0 := by
    simpa [f, hJ0] using! (hasDerivAt_id' (0:ℂ)).mul
      ((hJ.differentiableAt.hasDerivAt.const_add D).cexp)
  have hf : f 0 = 0 := zero_mul _
  have hm : AnalyticAt ℂ (mobius T) (f 0) := by rw [hf]; exact mobius_analytic T
  simpa only [hf] using! (hm.differentiableAt.hasDerivAt.comp 0 hd).deriv

private def ray (y x : ℝ) : ℂ := Complex.exp (delta x y)

private theorem ray_tendsto (y : ℝ) : Tendsto (ray y) atBot (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [ray, Complex.norm_exp, delta_re] using Real.tendsto_exp_atBot

private theorem ray_deriv (x y : ℝ) :
    HasDerivAt (fun t : ℂ => Complex.exp (t + y * I)) (ray y x) (x:ℂ) := by
  simpa only [ray, delta, mul_one] using ((hasDerivAt_id' (x:ℂ)).add_const ((y:ℂ) * I)).cexp

private theorem derivative_match {A B : ℂ → ℂ} {x : ℝ}
    (hA : AnalyticAt ℂ A (ray y x)) (hB : AnalyticAt ℂ B (ray y x))
    (hU : AnalyticAt ℂ U (A (ray y x))) (hV : AnalyticAt ℂ V (B (ray y x)))
    (he : ∀ᶠ w : ℝ in 𝓝 x, U (A (ray y w)) = V (B (ray y w))) :
    deriv U (A (ray y x)) * deriv A (ray y x) =
      deriv V (B (ray y x)) * deriv B (ray y x) := by
  have h1 := ((hU.differentiableAt.hasDerivAt.comp (ray y x) hA.differentiableAt.hasDerivAt).comp
    (x:ℂ) (ray_deriv x y)).comp_ofReal
  have h2 := ((hV.differentiableAt.hasDerivAt.comp (ray y x) hB.differentiableAt.hasDerivAt).comp
    (x:ℂ) (ray_deriv x y)).comp_ofReal
  apply mul_right_cancel₀ (show ray y x ≠ 0 from Complex.exp_ne_zero _)
  exact h1.unique (h2.congr_of_eventuallyEq he)

private theorem analytic_estimate {f : ℂ → ℂ} (hf : AnalyticAt ℂ f 0) (y : ℝ) :
    ∃ C : ℝ, ∀ᶠ x : ℝ in atBot, ‖f (ray y x) - f 0‖ ≤ C * Real.exp x := by
  obtain ⟨C, hc⟩ := Asymptotics.isBigO_iff.mp hf.differentiableAt.hasDerivAt.isBigO_sub
  refine ⟨C, ?_⟩
  filter_upwards [(ray_tendsto y).eventually hc] with x hx
  simpa only [ray, sub_zero, Complex.norm_exp, delta_re] using hx


private theorem moved_eq (T : ℝ) (y x : ℝ) (D : ℂ) (J : ℂ → ℂ) :
    moved T D J (ray y x) = chi T (delta x y + D + J (ray y x)) := by
  rw [add_assoc, chi, Complex.exp_add]
  rfl

private theorem corrected_inside (hD : y + D.im ∈ Ioo 0 π)
    (hJ : AnalyticAt ℂ J 0) (hJ0 : J 0 = 0) (R : ℝ) :
    ∀ᶠ x : ℝ in atBot, delta x y + D + J (ray y x) ∈ openStrip ∧
      (delta x y + D + J (ray y x)).re ≤ R := by
  have ht : Tendsto (fun x => J (ray y x)) atBot (𝓝 0) := by
    simpa only [hJ0] using! hJ.continuousAt.tendsto.comp (ray_tendsto y)
  have hi : Tendsto (fun x => y + D.im + (J (ray y x)).im) atBot (𝓝 (y + D.im)) := by
    simpa using (Complex.continuous_im.continuousAt.tendsto.comp ht).const_add (y + D.im)
  have hr : Tendsto (fun x => (J (ray y x)).re) atBot (𝓝 0) := by
    simpa using! Complex.continuous_re.continuousAt.tendsto.comp ht
  filter_upwards [hi.eventually (isOpen_Ioo.mem_nhds hD),
    hr.eventually (gt_mem_nhds zero_lt_one), eventually_le_atBot (R - D.re - 1)] with x hx hx' hx''
  constructor
  · simpa only [openStrip, Set.mem_setOf, Complex.add_im, delta_im] using! hx
  · rw [Complex.add_re, Complex.add_re, delta_re]
    linarith

/-- An exact matching by a holomorphic shift correction gives the
multiplier estimate automatically. No derivative bounds are input. -/
theorem EndMatch.of_analytic_correction (hU : Chart T p U) (hV : Chart T p V)
    (hy : y ∈ Icc 0 π) (hD : y + D.im ∈ Ioo 0 π)
    (harc : ∀ x : ℝ, U (chi T (delta x y)) ∈ V '' disk ∩ tube κ)
    (hcorner : U (circleMap 0 1 T) ∈ tube κ)
    (hJ : AnalyticAt ℂ J 0) (hJ0 : J 0 = 0)
    (he : ∀ᶠ x : ℝ in atBot,
      U (chi T (delta x y)) = V (chi T (delta x y + D + J (Complex.exp (delta x y))))) :
    EndMatch T κ y D U V := by
  have hm := mobius_analytic T
  have hn := moved_analytic T D hJ
  have hd : deriv (moved T D J) 0 ≠ 0 := by
    rw [moved_deriv T D hJ hJ0]
    exact mul_ne_zero (mobius_deriv_ne hU.angle) (Complex.exp_ne_zero _)
  let ratio t := deriv (mobius T) t / deriv (moved T D J) t
  have hr : AnalyticAt ℂ ratio 0 := hm.deriv.div hn.deriv hd
  have hr0 : ratio 0 = Complex.exp (-D) := by
    unfold ratio
    rw [moved_deriv T D hJ hJ0, Complex.exp_neg]
    field_simp [mobius_deriv_ne hU.angle]
  have he' : ∀ᶠ x : ℝ in atBot, U (mobius T (ray y x)) = V (moved T D J (ray y x)) := by
    filter_upwards [he] with x hx
    rwa [moved_eq]
  obtain ⟨M, hM⟩ := eventually_atBot.1 he'
  obtain ⟨C, hC⟩ := analytic_estimate hJ y
  obtain ⟨B, hB⟩ := analytic_estimate hr y
  refine ⟨harc, hcorner, max C B, ?_⟩
  filter_upwards [eventually_lt_atBot M, he, hC, hB, corrected_inside hD hJ hJ0 0,
    (ray_tendsto y).eventually hm.eventually_analyticAt,
    (ray_tendsto y).eventually hn.eventually_analyticAt,
    (ray_tendsto y).eventually (hn.deriv.continuousAt.eventually_ne hd)]
    with x hx heq hc hb hw hm' hn' hd'
  refine ⟨delta x y + D + J (ray y x), ?_, heq, ?_⟩
  · rw [add_sub_cancel_left]
    rw [hJ0, sub_zero] at hc
    exact hc.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le)
  have hu := hU.analytic _ (chi_mem_away hU.angle (ofReal_add_mul_I_mem x hy))
  have hv : AnalyticAt ℂ V (moved T D J (ray y x)) := by
    rw [moved_eq]
    exact hV.analytic _ (chi_mem_away hV.angle (open_subset_closed hw.1))
  have hne := hU.nonzero _ (chi_mem_away hU.angle (ofReal_add_mul_I_mem x hy))
  change deriv U (chi T (delta x y)) ≠ 0 at hne
  have hdiff := derivative_match hm' hn' hu hv (by
    filter_upwards [gt_mem_nhds hx] with t ht
    exact hM t ht.le)
  have hrat : deriv V (moved T D J (ray y x)) / deriv U (chi T (delta x y)) =
      ratio (ray y x) := by
    unfold ratio
    rw [div_eq_div_iff hne hd', mul_comm _ (deriv U _)]
    exact hdiff.symm
  rw [← moved_eq, hrat, ← hr0]
  exact hb.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le)

/-- Common local parametrization of the two physical charts. With a
linearizing coordinate ξ in §6 of WeldingGeometry one may take
Φ(s) = ξ⁻¹(C exp(β s)) and b(t) = log(B₀(t))/β. -/
def CommonCoordinate (T : ℝ) (D : ℂ) (X Y : ℂ → ℂ) : Prop :=
  ∃ (b Φ : ℂ → ℂ) (R : ℝ), AnalyticAt ℂ b 0 ∧
    ∀ z ∈ closedStrip, z.re ≤ R →
      X (chi T z) = Φ (z + b (Complex.exp z)) ∧
      Y (chi T z) = Φ (z + D + b (Complex.exp z))

theorem CommonCoordinate.reverse (h : CommonCoordinate T D U V) :
    CommonCoordinate T (-D) V U := by
  obtain ⟨b, Φ, R, hb, hΦ⟩ := h
  refine ⟨b, fun s => Φ (s + D), R, hb, ?_⟩
  intro z hz hr
  obtain ⟨hu, hv⟩ := hΦ z hz hr
  constructor
  · rw [hv, add_right_comm z D _]
  · dsimp only
    rw [hu, show z + -D + b (Complex.exp z) + D = z + b (Complex.exp z) by ring]

theorem EndMatch.of_coordinate (hU : Chart T p U) (hV : Chart T p V)
    (hy : y ∈ Icc 0 π) (hD : y + D.im ∈ Ioo 0 π)
    (harc : ∀ x : ℝ, U (chi T (delta x y)) ∈ V '' disk ∩ tube κ)
    (hcorner : U (circleMap 0 1 T) ∈ tube κ)
    (h : CommonCoordinate T D V U) : EndMatch T κ y D U V := by
  obtain ⟨b, Φ, R, hb, hΦ⟩ := h
  obtain ⟨J, hJ, hJ0, he⟩ := analytic_correction hb D
  refine EndMatch.of_analytic_correction hU hV hy hD harc hcorner hJ hJ0 ?_
  filter_upwards [eventually_le_atBot R, corrected_inside hD hJ hJ0 R,
    (ray_tendsto y).eventually he] with x hx hw he'
  have hz : delta x y ∈ closedStrip := ofReal_add_mul_I_mem x hy
  have hu := (hΦ _ hz (by simpa only [delta_re] using hx)).2
  have hv := (hΦ _ (open_subset_closed hw.1) hw.2).1
  unfold ray at he' hv
  rw [hu, hv]
  congr 1
  rw [add_assoc (delta x y + D), add_assoc (delta x y) D (J _), Complex.exp_add, he']

theorem ShiftGeometry.of_coordinate {d : ℝ} (hX : DiskGeometry T d X) (hL : 0 < L)
    (hδ : δ ∈ Ioo 0 π)
    (hbottom : ∀ x : ℝ, image L X (chi T (delta x 0)) ∈ X '' disk ∩ tube κ)
    (htop : ∀ x : ℝ, X (chi T (delta x π)) ∈ image L X '' disk ∩ tube κ)
    (hcorner : X (circleMap 0 1 T) ∈ tube κ)
    (hcorner' : image L X (circleMap 0 1 T) ∈ tube κ)
    (h : CommonCoordinate T (delta u δ) X (image L X)) :
    ShiftGeometry L κ T u δ X := by
  refine ⟨EndMatch.of_coordinate (rightChart hX hL) (leftChart hX)
    (left_mem_Icc.mpr pi_pos.le) (by simpa using hδ) hbottom hcorner' h,
    EndMatch.of_coordinate (leftChart hX) (rightChart hX hL)
      (right_mem_Icc.mpr pi_pos.le) ?_ htop hcorner h.reverse⟩
  rw [Complex.neg_im, delta_im]
  exact ⟨by linarith [hδ.2], by linarith [hδ.1]⟩

/-- The corner expansion from the geometry appendix suffices to construct
the common coordinate. On the lifted strip the power t^β is exp(β z). -/
theorem CommonCoordinate.of_linearized {ξ B : ℂ → ℂ} {S : Set ℂ}
    {β C : ℂ} {R : ℝ} (hβ : β ≠ 0) (hξ : InjOn ξ S)
    (hB : AnalyticAt ℂ B 0) (hB0 : B 0 = 1)
    (he : ∀ z ∈ closedStrip, z.re ≤ R →
      U (chi T z) ∈ S ∧ V (chi T z) ∈ S ∧
      ξ (U (chi T z)) = C * Complex.exp (β * z) * B (Complex.exp z) ∧
      ξ (V (chi T z)) = Complex.exp (β * D) * ξ (U (chi T z))) :
    CommonCoordinate T D U V := by
  let g := fun t => Complex.log (B t) / β
  have hg : AnalyticAt ℂ g 0 :=
    (hB.clog (by rw [hB0]; exact Complex.one_mem_slitPlane)).div
      analyticAt_const hβ
  obtain ⟨r, hr, hn⟩ := Metric.mem_nhds_iff.mp (hB.continuousAt.eventually_ne
    (show B 0 ≠ 0 by rw [hB0]; exact one_ne_zero))
  let Φ := fun s => Function.invFunOn ξ S (C * Complex.exp (β*s))
  refine ⟨g, Φ, min R (Real.log r - 1), hg, ?_⟩
  intro z hz hR
  obtain ⟨hR', hR''⟩ := le_min_iff.mp hR
  obtain ⟨hu, hv, he₁, he₂⟩ := he z hz hR'
  have hb : B (Complex.exp z) ≠ 0 := by
    apply hn
    rw [mem_ball_zero_iff, Complex.norm_exp, ← Real.lt_log_iff_exp_lt hr]
    linarith
  have hex : Complex.exp (β * g (Complex.exp z)) = B (Complex.exp z) := by
    unfold g
    rw [mul_div_cancel₀ _ hβ, Complex.exp_log hb]
  have h1 : C * Complex.exp (β * (z + g (Complex.exp z))) = ξ (U (chi T z)) := by
    rw [mul_add, Complex.exp_add, hex, he₁, mul_assoc]
  have h2 : C * Complex.exp (β * (z + D + g (Complex.exp z))) = ξ (V (chi T z)) := by
    rw [add_right_comm z D _, mul_add β _ D, Complex.exp_add, ← mul_assoc, h1, he₂, mul_comm]
  constructor
  · unfold Φ
    rw [h1, hξ.leftInvOn_invFunOn hu]
  · unfold Φ
    rw [h2, hξ.leftInvOn_invFunOn hv]

private theorem arc_overlap (hU : Chart T p U) (hV : Chart T p V) (hy : y ∈ Icc 0 π)
    (h : ∀ x, U (chi T (delta x y)) ∈ V '' disk) :
    (∀ x, U (chi T (delta x y)) ∈ closure (U '' disk ∩ V '' disk)) ∧
    U (circleMap 0 1 T) ∈ closure (U '' disk ∩ V '' disk) := by
  have hv : Single.Regular V := ⟨fun _ hw =>
    (hV.analytic _ (ball_subset_away T hw)).differentiableAt.differentiableWithinAt,
    fun _ hw => hV.nonzero _ (ball_subset_away T hw)⟩
  have hk (x : ℝ) : chi T (delta x y) ∈ closedBall (0:ℂ) 1 :=
    (chi_mem_away hU.angle (ofReal_add_mul_I_mem x hy)).1
  have ha (x : ℝ) : U (chi T (delta x y)) ∈ closure (U '' disk ∩ V '' disk) := by
    apply hv.open_image.closure_inter
    refine ⟨?_, h x⟩
    exact ((hU.continuous _ (hk x)).mono ball_subset_closedBall).mem_closure_image
      (by rw [closure_ball _ one_ne_zero]; exact hk x)
  have ht : Tendsto (fun x => chi T (delta x y)) atBot
      (𝓝[closedBall (0:ℂ) 1] (circleMap 0 1 T)) :=
    tendsto_nhdsWithin_iff.mpr ⟨chi_tendsto_left T y, Eventually.of_forall hk⟩
  have hu := (hU.continuous _ (circleMap_mem_closedBall _ zero_le_one _)).tendsto.comp ht
  exact ⟨ha, isClosed_closure.mem_of_tendsto hu (Eventually.of_forall ha)⟩

/-- Only the unweighted overlap geometry and the local corner coordinate
remain. No endpoint shift, derivative ratio or polynomial estimates occur
among the assumptions. -/
theorem ShiftGeometry.of_overlap {d : ℝ} (hX : DiskGeometry T d X) (hL : 0 < L)
    (hδ : δ ∈ Ioo 0 π)
    (hbottom : ∀ x : ℝ, image L X (chi T (delta x 0)) ∈ X '' disk)
    (htop : ∀ x : ℝ, X (chi T (delta x π)) ∈ image L X '' disk)
    (hmargin : closure (X '' disk ∩ image L X '' disk) ⊆ tube κ)
    (h : CommonCoordinate T (delta u δ) X (image L X)) :
    ShiftGeometry L κ T u δ X := by
  obtain ⟨hb, hb'⟩ := arc_overlap (rightChart hX hL) (leftChart hX)
    (left_mem_Icc.mpr pi_pos.le) hbottom
  obtain ⟨ht, ht'⟩ := arc_overlap (leftChart hX) (rightChart hX hL)
    (right_mem_Icc.mpr pi_pos.le) htop
  rw [inter_comm] at hb hb'
  exact ShiftGeometry.of_coordinate hX hL hδ (fun x => ⟨hbottom x, hmargin (hb x)⟩)
    (fun x => ⟨htop x, hmargin (ht x)⟩) (hmargin ht') (hmargin hb') h

end TetrationEnergy.Single.Strip
