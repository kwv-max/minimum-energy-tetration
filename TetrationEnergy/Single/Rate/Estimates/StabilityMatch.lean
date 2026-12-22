import TetrationEnergy.Single.Rate.Estimates.StabilityArc

/-! At a matching point the two charts see the very same physical value.
On the boundary we use the identity for the profile only when the image
lies in one of the open charts. The perturbation estimate then involves
only the disk fields after subtraction. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Real Strip

variable {L T d p κ y r B : ℝ} {X H S U V P Q F G : ℂ → ℂ} {D z w : ℂ}

/-- Agreement with a physical pullback where the physical point is covered. -/
def PullOn (T : ℝ) (U V P F : ℂ → ℂ) : Prop :=
  ∀ t ∈ away T, U t ∈ U '' disk ∪ V '' disk → F t = pull P U t

private theorem field_pull (hU : Chart T p U)
    (hc : ContinuousOn H (U '' disk ∪ V '' disk))
    (hs : ContinuousOn S (away T)) (he : EqOn S (pull H U) disk)
    (P : ℂ → ℂ) (c : ℝ) :
    PullOn T U V (scaledField c (P - H)) (scaledField c (pull P U - S)) := by
  let A := away T ∩ U ⁻¹' (U '' disk ∪ V '' disk)
  have ha : A ⊆ away T := inter_subset_left
  have hd : disk ⊆ A :=
    fun _ hz => ⟨ball_subset_away T hz, Or.inl (mem_image_of_mem _ hz)⟩
  have hU' : ContinuousOn U A := hU.continuous.mono (fun _ hw => (ha hw).1)
  have hh : ContinuousOn (H ∘ U) A := hc.comp hU' (fun _ hw => hw.2)
  have ht : ContinuousOn (pull H U) A := by
    unfold pull
    simp only [div_eq_mul_inv]
    exact hh.mul (hU.reciprocal.1.mono ha)
  have hi : EqOn S (pull H U) A := by
    apply he.of_subset_closure (hs.mono ha) ht hd
    rw [disk, closure_ball _ one_ne_zero]
    exact fun _ hw => (ha hw).1
  intro t ht' hm
  simp only [scaledField, Pi.sub_apply, hi (show t ∈ A from ⟨ht', hm⟩), pull,
    sub_div, mul_div_assoc]

theorem profile_pulls (hx : DiskGeometry T d X) (hL : 0 < L)
    (hs : Profile L T d X H S) {n : ℕ} (v : Data n) (c : ℝ) :
    PullOn T X (image L X) (scaledField c (v.A - H)) (scaledField c (first X S v)) ∧
    PullOn T (image L X) X (scaledField c (v.B - H)) (scaledField c (second L X S v)) := by
  have hc := hs.physical.1.continuousOn
  refine ⟨field_pull (leftChart hx) hc hs.control.1 hs.left v.A c,
    field_pull (rightChart hx hL) ?_ hs.control.1 hs.right v.B c⟩
  rw [union_comm]
  exact hc

private theorem comparison_at_match
    (hU : Chart T p U) (hV : Chart T p V) (hz : z ∈ closedStrip) (hw : w ∈ openStrip)
    (hF : PullOn T U V P F) (hG : PullOn T V U Q G)
    (he : U (chi T z) = V (chi T w))
    (hb : ‖P (U (chi T z)) - Q (U (chi T z))‖ ≤ 1) :
    ‖damp (F ∘ chi T) z - eta z * (deriv V (chi T w) / deriv U (chi T z)) * G (chi T w)‖ ≤
      ‖(deriv U (chi T z))⁻¹‖ := by
  have ht := chi_mem_away hV.angle (open_subset_closed hw)
  have hm : V (chi T w) ∈ V '' disk := mem_image_of_mem _ (chi_mem_disk hV.angle hw)
  have hf := hF _ (chi_mem_away hU.angle hz) (Or.inr (he.symm ▸ hm))
  have hg := hG _ ht (Or.inl hm)
  have eq : damp (F ∘ chi T) z - eta z * (deriv V (chi T w) / deriv U (chi T z)) * G (chi T w) =
      eta z * (P (U (chi T z)) - Q (U (chi T z))) * (deriv U (chi T z))⁻¹ := by
    simp only [damp, Function.comp_apply, hf, hg, pull, ← he, div_eq_mul_inv]
    field_simp [hV.nonzero _ ht]
  rw [eq, norm_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (norm_eta_le_one hz)
    (norm_nonneg _) hb)

private theorem perturb {A : ℝ}
    (hU : Chart T p U) (hV : Chart T p V) (hz : z ∈ closedStrip)
    (hF : PullOn T U V P F) (hG : PullOn T V U Q G)
    (hi : InteriorBound T (z + D).im r B)
    (hm : ‖w - (z + D)‖ ≤ 1) (hr : ‖w - (z + D)‖ < r)
    (hε : ‖w - (z + D)‖ ≤ A * Real.exp z.re)
    (he : U (chi T z) = V (chi T w))
    (hd : ‖deriv V (chi T w) / deriv U (chi T z) - Complex.exp (-D)‖ ≤ A * Real.exp z.re)
    (hb : ‖P (U (chi T z)) - Q (U (chi T z))‖ ≤ 1)
    (hg : DiskGrowth T 1 G) (hq : Strip.Regular (G ∘ chi T)) :
    ‖defect D (F ∘ chi T) (G ∘ chi T) z‖ ≤
      ‖(deriv U (chi T z))⁻¹‖ + perturbationConstant D A r B * Real.exp z.re := by
  have hw : w ∈ ball (z + D) r := by simpa [mem_ball, dist_eq_norm] using hr
  have hw' := hi.inside _ rfl hw
  have hm' := eta_multiplier hz (open_subset_closed hw') hm hd
  have hcomp := comparison_at_match hU hV hz hw' hF hG he hb
  let a := Complex.exp (-D)
  let b := eta z * (deriv V (chi T w) / deriv U (chi T z))
  have hnorm : ‖G (chi T w)‖ ≤ B := hi.estimate _ rfl _ hw _ hg
  have hdiff : ‖damp (G ∘ chi T) w - damp (G ∘ chi T) (z + D)‖ ≤
      2 * B / r * (A * Real.exp z.re) :=
    (hi.difference rfl hw hg hq).trans
      (mul_le_mul_of_nonneg_left hε (div_nonneg (mul_nonneg (by norm_num) hi.bound) hi.radius.le))
  have eq : defect D (F ∘ chi T) (G ∘ chi T) z =
      (damp (F ∘ chi T) z - b * G (chi T w)) +
        ((b - a * eta w) * G (chi T w) + a * (damp (G ∘ chi T) w - damp (G ∘ chi T) (z + D))) := by
    simp only [defect, damp, Function.comp_apply, a]
    ring
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add hcomp ?_)
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul hm' hnorm (norm_nonneg _)
    ((norm_nonneg _).trans hm')) (mul_le_mul_of_nonneg_left hdiff (norm_nonneg a))).trans_eq ?_
  unfold perturbationConstant a
  ring

/-- A uniform bound at the negative end. The rescaled physical difference
is required to be small only in a neighborhood of this one corner. -/
theorem left_end_bound {A B P Q : ℕ → ℂ → ℂ}
    (hm : EndMatch T κ y D U V) (hU : Chart T p U) (hV : Chart T p V)
    (hy : y ∈ Icc 0 π) (hD : y + D.im ∈ Ioo 0 π)
    (ha : ∀ i, PullOn T U V (P i) (A i)) (hb : ∀ i, PullOn T V U (Q i) (B i))
    (hr : TendstoLocallyUniformlyOn (P - Q) 0 atTop (tube κ))
    (hg : ∀ i, DiskGrowth T 1 (B i)) (hq : ∀ i, Strip.Regular (B i ∘ chi T)) :
    ∃ M C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ x ≤ M,
      ‖defect D (A i ∘ chi T) (B i ∘ chi T) (delta x y)‖ ≤
        C * (Real.exp (p*x) + Real.exp x) := by
  have ht : Tendsto (fun x => chi T (delta x y)) atBot
      (𝓝[closedBall (0:ℂ) 1] (circleMap 0 1 T)) :=
    tendsto_nhdsWithin_iff.mpr ⟨chi_tendsto_left T y,
      Eventually.of_forall fun x => (chi_mem_away hU.angle (ofReal_add_mul_I_mem x hy)).1⟩
  have hu : Tendsto (fun x => U (chi T (delta x y))) atBot
      (𝓝[tube κ] (U (circleMap 0 1 T))) :=
    tendsto_nhdsWithin_iff.mpr ⟨(hU.continuous _ (circleMap_mem_closedBall _ zero_le_one _)).tendsto.comp ht,
      Eventually.of_forall fun x => (hm.arc x).2⟩
  obtain ⟨K, hK, hk⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp hr 1 zero_lt_one _ hm.corner
  have hsub : ∀ᶠ x in atBot, U (chi T (delta x y)) ∈ K := hu.eventually hK
  obtain ⟨a, hshift⟩ := hm.shift
  obtain ⟨C, hC, hc⟩ := chi_decay hU.angle hU.reciprocal hU.positive
  obtain ⟨r, b, hi⟩ := interior_bound hU.angle hD
  have hε : Tendsto (fun x : ℝ => a * Real.exp x) atBot (𝓝 0) := by
    simpa only [mul_zero] using Real.tendsto_exp_atBot.const_mul a
  have hs := hshift.and (hsub.and ((eventually_le_atBot (-Real.log 2)).and
    (hε.eventually (gt_mem_nhds (lt_min zero_lt_one hi.radius)))))
  obtain ⟨M, hM⟩ := eventually_atBot.mp hs
  refine ⟨M, max C (perturbationConstant D a r b), hC.le.trans (le_max_left _ _), ?_⟩
  filter_upwards [hk] with i hi' x hx
  obtain ⟨⟨w, hw, he, hd⟩, hmem, hx', hsmall⟩ := hM x hx
  have hx0 : x ≤ 0 := hx'.trans (neg_nonpos.mpr (Real.log_nonneg (by norm_num)))
  have hz : delta x y ∈ closedStrip := ofReal_add_mul_I_mem x hy
  have hi'' : InteriorBound T (delta x y + D).im r b := by simpa using hi
  have h1 := hw.trans_lt (lt_min_iff.mp hsmall).1
  have hr' := hw.trans_lt (lt_min_iff.mp hsmall).2
  have hdif : ‖P i (U (chi T (delta x y))) - Q i (U (chi T (delta x y)))‖ ≤ 1 := by
    simpa only [Pi.zero_apply, Pi.sub_apply, dist_zero_left] using (hi' _ hmem).le
  have hnear := perturb hU hV hz (ha i) (hb i) hi'' h1.le hr'
    (by simpa only [delta_re] using hw) he (by simpa only [delta_re] using hd) hdif (hg i) (hq i)
  have hc' := hc _ hz (by rw [delta_re, abs_of_nonpos hx0]; linarith)
  rw [delta_re, abs_of_nonpos hx0, neg_mul_neg] at hc'
  rw [delta_re] at hnear
  rw [mul_add]
  exact hnear.trans (add_le_add
    (hc'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (exp_pos _).le))
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (exp_pos _).le))

end TetrationEnergy.Single.Rate
