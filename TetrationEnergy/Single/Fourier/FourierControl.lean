import TetrationEnergy.Single.Fourier.FourierFields

/-!
Uniform estimates for the central line of an interior strip. The exact
ratio in the disk growth bound controls values and Schwarz's lemma
then controls perturbations without any higher derivative assumptions.
-/
set_option autoImplicit false
noncomputable section

namespace TetrationEnergy.Single.Strip

open Set Filter Topology Metric Real
open Complex (I)

variable {T y r B : ℝ} {z w : ℂ}

/-- A fixed neighborhood of a horizontal line admits one bound for all
disk functions with normalized weighted growth. -/
structure InteriorBound (T y r B : ℝ) : Prop where
  radius : 0 < r
  bound : 0 ≤ B
  inside : ∀ z : ℂ, z.im = y → ball z r ⊆ openStrip
  estimate : ∀ z : ℂ, z.im = y → ∀ w ∈ ball z r,
    ∀ f : ℂ → ℂ, DiskGrowth T 1 f → ‖f (chi T w)‖ ≤ B

theorem interior_bound (hT : T ∈ Ioo 0 π) (hy : y ∈ Ioo 0 π) :
    ∃ r B, InteriorBound T y r B := by
  have hs := sin_pos_of_pos_of_lt_pi hy.1 hy.2
  have ht := sin_pos_of_pos_of_lt_pi hT.1 hT.2
  have hh : {t : ℝ | sin y / 2 < sin t} ∈ 𝓝 y :=
    continuous_sin.continuousAt.eventually (lt_mem_nhds (by linarith : sin y / 2 < sin y))
  obtain ⟨r, hr, hb⟩ := Metric.mem_nhds_iff.mp (inter_mem (isOpen_Ioo.mem_nhds hy) hh)
  have hz (z : ℂ) (he : z.im = y) (w : ℂ) (hw : w ∈ ball z r) :
      w ∈ openStrip ∧ sin y / 2 < sin w.im := by
    apply hb
    rw [mem_ball, ← he, Real.dist_eq, ← Complex.sub_im]
    exact (Complex.abs_im_le_norm _).trans_lt (by simpa only [mem_ball, dist_eq_norm] using hw)
  refine ⟨r, √(sin T / (sin y / 2)), hr, by positivity,
    (fun z he w hw => (hz z he w hw).1), ?_⟩
  intro z he w hw f hf
  obtain ⟨hw', hs'⟩ := hz z he w hw
  exact (norm_chi_le hT hf hw').trans (Real.sqrt_le_sqrt
    (div_le_div_of_nonneg_left ht.le (by positivity) hs'.le))

theorem InteriorBound.damped {f : ℂ → ℂ} (h : InteriorBound T y r B)
    (hz : z.im = y) (hw : w ∈ ball z r) (hf : DiskGrowth T 1 f) :
    ‖damp (f ∘ chi T) w‖ ≤ B := by
  rw [damp, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _)
    (norm_eta_le_one (open_subset_closed (h.inside z hz hw)))).trans (h.estimate z hz w hw f hf)

theorem InteriorBound.difference {f : ℂ → ℂ} (h : InteriorBound T y r B)
    (hz : z.im = y) (hw : w ∈ ball z r) (hf : DiskGrowth T 1 f) (hd : Regular (f ∘ chi T)) :
    ‖damp (f ∘ chi T) w - damp (f ∘ chi T) z‖ ≤ (2 * B / r) * ‖w - z‖ := by
  have hm : MapsTo (damp (f ∘ chi T)) (ball z r)
      (closedBall (damp (f ∘ chi T) z) (2 * B)) := by
    intro t ht
    rw [mem_closedBall, dist_eq_norm, two_mul]
    exact (norm_sub_le _ _).trans (add_le_add (h.damped hz ht hf)
      (h.damped hz (mem_ball_self h.radius) hf))
  simpa only [dist_eq_norm] using Complex.dist_le_div_mul_dist_of_mapsTo_ball
    (hd.damp.diff.mono (h.inside z hz)) hm hw

theorem norm_eta_sub_one (hz : z ∈ closedStrip) :
    ‖eta z - 1‖ ≤ Real.exp z.re := by
  have he : eta z - 1 = eta z * (I * Complex.exp z) := by
    rw [eta]
    field_simp [denominator_ne_zero hz]
    ring
  rw [he, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_exp]
  exact mul_le_of_le_one_left (exp_pos _).le (norm_eta_le_one hz)

private theorem eta_distance (hz : z ∈ closedStrip) (hw : w ∈ closedStrip)
    {D : ℂ} (h : ‖w - (z + D)‖ ≤ 1) :
    ‖eta z - eta w‖ ≤ (1 + Real.exp (D.re + 1)) * Real.exp z.re := by
  have hre : w.re ≤ D.re + 1 + z.re := by
    have hh := (Complex.re_le_norm (w - (z + D))).trans h
    rw [Complex.sub_re, Complex.add_re] at hh
    linarith
  rw [add_mul, one_mul, ← Real.exp_add]
  exact (norm_sub_le_norm_sub_add_norm_sub (eta z) 1 (eta w)).trans
    (add_le_add (norm_eta_sub_one hz)
      ((norm_sub_rev _ _).trans_le ((norm_eta_sub_one hw).trans (Real.exp_le_exp.mpr hre))))

/-- The error from multiplying the two traces by η at different locations. -/
theorem eta_multiplier (hz : z ∈ closedStrip) (hw : w ∈ closedStrip)
    {D M : ℂ} {A : ℝ} (h : ‖w - (z + D)‖ ≤ 1)
    (hm : ‖M - Complex.exp (-D)‖ ≤ A * Real.exp z.re) :
    ‖eta z * M - Complex.exp (-D) * eta w‖ ≤
      (A + ‖Complex.exp (-D)‖ * (1 + Real.exp (D.re + 1))) * Real.exp z.re := by
  rw [show eta z * M - Complex.exp (-D) * eta w =
    eta z * (M - Complex.exp (-D)) + Complex.exp (-D) * (eta z - eta w) by ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul, add_mul, mul_assoc]
  exact add_le_add ((mul_le_of_le_one_left (norm_nonneg _) (norm_eta_le_one hz)).trans hm)
    (mul_le_mul_of_nonneg_left (eta_distance hz hw h) (norm_nonneg _))

/-- Physical defect at a general base point. The two boundary directions
will use D = Δ and D = -Δ respectively. -/
def defect (D : ℂ) (F G : ℂ → ℂ) (z : ℂ) : ℂ :=
  damp F z - Complex.exp (-D) * damp G (z + D)

private theorem comparison_at_match {P Q U V : ℂ → ℂ} {c : ℝ}
    (hz : z ∈ closedStrip) (he : U (chi T z) = V (chi T w))
    (hV : deriv V (chi T w) ≠ 0)
    (hb : ‖(c:ℂ) * P (U (chi T z)) - (c:ℂ) * Q (U (chi T z))‖ ≤ 1) :
    ‖damp (scaledPull T c P U) z -
      eta z * (deriv V (chi T w) / deriv U (chi T z)) * scaledPull T c Q V w‖ ≤
        ‖(deriv U (chi T z))⁻¹‖ := by
  have heq : damp (scaledPull T c P U) z -
      eta z * (deriv V (chi T w) / deriv U (chi T z)) * scaledPull T c Q V w =
      eta z * ((c:ℂ) * P (U (chi T z)) - (c:ℂ) * Q (U (chi T z))) * (deriv U (chi T z))⁻¹ := by
    simp only [damp, scaledPull, pull, ← he, div_eq_mul_inv]
    field_simp [hV]
  rw [heq, norm_mul, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (mul_le_one₀ (norm_eta_le_one hz)
    (norm_nonneg _) hb)

def perturbationConstant (D : ℂ) (A r B : ℝ) : ℝ :=
  (A + ‖Complex.exp (-D)‖ * (1 + Real.exp (D.re + 1))) * B +
    ‖Complex.exp (-D)‖ * (2 * B / r) * A

theorem defect_bound {D : ℂ} {P Q U V : ℂ → ℂ} {c A : ℝ}
    (hz : z ∈ closedStrip) (h : InteriorBound T (z + D).im r B)
    (hm : ‖w - (z + D)‖ ≤ 1) (hr : ‖w - (z + D)‖ < r)
    (hε : ‖w - (z + D)‖ ≤ A * Real.exp z.re)
    (he : U (chi T z) = V (chi T w)) (hV : deriv V (chi T w) ≠ 0)
    (hd : ‖deriv V (chi T w) / deriv U (chi T z) - Complex.exp (-D)‖ ≤ A * Real.exp z.re)
    (hb : ‖(c:ℂ) * P (U (chi T z)) - (c:ℂ) * Q (U (chi T z))‖ ≤ 1)
    (hg : DiskGrowth T 1 (fun v => (c:ℂ) * pull Q V v))
    (hq : Regular (scaledPull T c Q V)) :
    ‖defect D (scaledPull T c P U) (scaledPull T c Q V) z‖ ≤
      ‖(deriv U (chi T z))⁻¹‖ + perturbationConstant D A r B * Real.exp z.re := by
  have hw : w ∈ ball (z + D) r := by simpa [mem_ball, dist_eq_norm] using hr
  have hm' := eta_multiplier hz (open_subset_closed (h.inside _ rfl hw)) hm hd
  have hcomp := comparison_at_match hz he hV hb
  let F := scaledPull T c P U
  let G := scaledPull T c Q V
  let a := Complex.exp (-D)
  let b := eta z * (deriv V (chi T w) / deriv U (chi T z))
  have hnorm : ‖G w‖ ≤ B := h.estimate _ rfl _ hw _ hg
  have hdiff : ‖damp G w - damp G (z + D)‖ ≤ 2 * B / r * (A * Real.exp z.re) :=
    (h.difference rfl hw hg hq).trans
      (mul_le_mul_of_nonneg_left hε (div_nonneg (mul_nonneg (by norm_num) h.bound) h.radius.le))
  have eq : defect D F G z = (damp F z - b * G w) +
      ((b - a * eta w) * G w + a * (damp G w - damp G (z + D))) := by
    unfold defect damp a
    ring
  change ‖defect D F G z‖ ≤ _
  rw [eq]
  refine (norm_add_le _ _).trans (add_le_add hcomp ?_)
  apply (norm_add_le _ _).trans
  rw [norm_mul, norm_mul]
  refine (add_le_add (mul_le_mul hm' hnorm (norm_nonneg _)
    ((norm_nonneg _).trans hm')) (mul_le_mul_of_nonneg_left hdiff (norm_nonneg a))).trans_eq ?_
  unfold perturbationConstant a
  ring

end TetrationEnergy.Single.Strip
