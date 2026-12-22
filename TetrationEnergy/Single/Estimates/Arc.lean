import TetrationEnergy.Single.Estimates.ArcIntegrals
import TetrationEnergy.Single.Fourier.FourierFields

/-! Normalize the boundary integrals by the gauge used for the exterior disk.
The factor 2π is essential since traceGauge² is an average and the strip
integrals use ordinary Lebesgue measure. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Arc
open MeasureTheory Real Set Strip
open scoped ComplexConjugate
variable {n : ℕ} {L T p : ℝ} {X : ℂ → ℂ}

theorem trace_sq (d : Data n) (L T : ℝ) (X : ℂ → ℂ) :
    (traceGauge L T X n d)^2 =
      (2*π)⁻¹ * ∫ t in (0:ℝ)..2*π, traceDensity L T X d t := by
  unfold traceGauge
  apply Real.sq_sqrt
  refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg (by positivity) ?_)
  intro t _
  unfold traceDensity
  dsimp only
  positivity

theorem scaled_size (hT : T ∈ Ioo 0 π) (d : Data n) (c : ℝ)
    (hi : IntervalIntegrable (traceDensity L T X d) volume 0 (2*π)) :
    (∫ x, physicalSize (scaledPull T c d.A X) (scaledPull T c d.B (image L X)) x) =
      2 * (2*π*c^2*sin T) * (traceGauge L T X n d)^2 := by
  let F := pull d.A X
  let G := pull d.B (image L X)
  have he : weighted T (mass F G) = traceDensity L T X d := rfl
  change (∫ x, physicalSize (fun z => (c:ℂ) * (F ∘ chi T) z)
    (fun z => (c:ℂ) * (G ∘ chi T) z) x) = _
  rw [size_scale,integral_const_mul,integral_size hT (F := F) (G := G) hi,
    he,trace_sq]
  field_simp

theorem scaled_form (hT : T ∈ Ioo 0 π) (d : Data n) (c : ℝ)
    (hl : IntervalIntegrable
      (weighted T (form (pull d.A X) (pull d.B (image L X)))) volume T (2*π-T))
    (hr : IntervalIntegrable
      (weighted T (form (pull d.B (image L X)) (pull d.A X))) volume (-T) T) :
    (∫ x, physicalForm (scaledPull T c d.A X) (scaledPull T c d.B (image L X)) x) =
      2 * (c^2*sin T) * angularForm T (pull d.A X) (pull d.B (image L X)) := by
  change (∫ x, physicalForm (fun z => (c:ℂ) * (pull d.A X ∘ chi T) z)
    (fun z => (c:ℂ) * (pull d.B (image L X) ∘ chi T) z) x) = _
  rw [form_scale,integral_const_mul,integral_form hT hl hr]
  ring

/-- Angular integrability of both pairings follows from the disk corner estimates. -/
theorem pairing_integrable (hX : DiskGeometry T p X) (hL : 0 < L) (d : Data n) :
    IntervalIntegrable (weighted T (form (pull d.A X) (pull d.B (image L X)))) volume T (2*π-T) ∧
    IntervalIntegrable (weighted T (form (pull d.B (image L X)) (pull d.A X))) volume (-T) T := by
  obtain ⟨hF,hG⟩ := scaled_regular hX hL d 1
  unfold scaledPull at hF hG
  simp only [Complex.ofReal_one,one_mul] at hF hG
  exact form_integrable hX.angle hF hG

theorem strip_integrals (hX : DiskGeometry T p X) (hL : 0 < L) (d : Data n) (c : ℝ) :
    (∫ x, physicalSize (scaledPull T c d.A X) (scaledPull T c d.B (image L X)) x) =
      2 * (2*π*c^2*sin T) * (traceGauge L T X n d)^2 ∧
    (∫ x, physicalForm (scaledPull T c d.A X) (scaledPull T c d.B (image L X)) x) =
      2 * (c^2*sin T) * angularForm T (pull d.A X) (pull d.B (image L X)) := by
  obtain ⟨hl,hr⟩ := pairing_integrable hX hL d
  exact ⟨scaled_size hX.angle d c (hX.trace_integrable hL d),scaled_form hX.angle d c hl hr⟩

/-- Boundary mass and form after the analytic damping in §5. -/
theorem damped_integrals (hX : DiskGeometry T p X) (hL : 0 < L)
    (hr : ∀ w ∈ disk, X (conj w) = conj (X w)) (d : Data n) (c : ℝ) :
    (∫ x, physicalSize (damp (scaledPull T c d.A X))
      (damp (scaledPull T c d.B (image L X))) x) =
      (2*π*c^2*sin T) * (traceGauge L T X n d)^2 ∧
    (∫ x, physicalForm (damp (scaledPull T c d.A X))
      (damp (scaledPull T c d.B (image L X))) x) =
      (c^2*sin T) * angularForm T (pull d.A X) (pull d.B (image L X)) := by
  obtain ⟨hF,hG⟩ := scaled_regular hX hL d c
  obtain ⟨rF,rG⟩ := scaled_reflects hX hL hr d c
  obtain ⟨hs,he⟩ := strip_integrals hX hL d c
  rw [integral_size_damp hF hG rF rG, integral_form_damp hF hG rF rG,hs,he]
  constructor <;> ring

/-- Scaling both disk fields by 1/√(2π) makes the coefficient in the
damped mass exactly sin T. -/
def scale : ℝ := (√(2*π))⁻¹

theorem scale_sq : scale ^ 2 = (2*π)⁻¹ := by
  rw [scale,inv_pow,Real.sq_sqrt (by positivity)]

theorem normalized_integrals (hX : DiskGeometry T p X) (hL : 0 < L)
    (hr : ∀ w ∈ disk, X (conj w) = conj (X w)) (d : Data n) :
    (∫ x, physicalSize (damp (scaledPull T scale d.A X))
      (damp (scaledPull T scale d.B (image L X))) x) =
      sin T * (traceGauge L T X n d)^2 ∧
    (∫ x, physicalForm (damp (scaledPull T scale d.A X))
      (damp (scaledPull T scale d.B (image L X))) x) =
      ((2*π)⁻¹*sin T) * angularForm T (pull d.A X) (pull d.B (image L X)) := by
  have h := damped_integrals hX hL hr d scale
  rw [scale_sq, mul_inv_cancel₀ (by positivity : 2*π ≠ 0),one_mul] at h
  exact h

/-- For a regular symmetric disk chart the angular pairing and the physical
shift defects on x ≤ 14 are the only bounds needed by the four-mode argument. -/
theorem modeBounds_of_angular {u δ c C M S : ℝ}
    (hX : DiskGeometry T p X) (hL : 0 < L)
    (hr : ∀ w ∈ disk, X (conj w) = conj (X w)) (d : Data n)
    (hu : 0 ≤ u) (hU : u ≤ 0.52) (hd : δ ∈ Icc 0 π)
    (he : c^2*sin T * angularForm T (pull d.A X) (pull d.B (image L X)) ≤
      C * traceGauge L T X n d * S)
    (hε : (∫ x in Iic 14, physicalError u δ (damp (scaledPull T c d.A X))
      (damp (scaledPull T c d.B (image L X))) x) ≤
        (2*π*c^2*sin T) / 288016 * (traceGauge L T X n d)^2 + C * (S+M)^2) :
    ModeBounds u δ (2*π*c^2*sin T) C (traceGauge L T X n d) S M := by
  obtain ⟨hF,hG⟩ := scaled_regular hX hL d c
  obtain ⟨rF,rG⟩ := scaled_reflects hX hL hr d c
  obtain ⟨hs,h⟩ := strip_integrals hX hL d c
  refine modeBounds_of_cutoff hF hG rF rG hu hU hd hs ?_ hε
  rw [h]
  linarith only [he]

/-- When the datum has been scaled to unit gauge, the four damped traces
have fixed nonzero mass. -/
theorem unit_mass (hX : DiskGeometry T p X) (hL : 0 < L)
    (hr : ∀ w ∈ disk, X (conj w) = conj (X w)) (d : Data n) {c : ℝ}
    (hc : c * traceGauge L T X n d = 1) :
    (∫ x, physicalSize (damp (scaledPull T c d.A X))
      (damp (scaledPull T c d.B (image L X))) x) = 2*π*sin T := by
  rw [(damped_integrals hX hL hr d c).1]
  linear_combination (2*π*sin T) * congrArg (fun t : ℝ => t^2) hc

/-- The physical estimate with the complete angular pairing in place of
the trace energy, valid at any fixed order and any real scaling. -/
theorem angular_bound (hX : DiskGeometry T p X) (hL : 0 < L)
    (hr : ∀ w ∈ disk, X (conj w) = conj (X w)) (d : Data n) (c : ℝ)
    {u δ : ℝ} (hu : 0.295 ≤ u) (hU : u ≤ 0.52) (hd : 1.28 ≤ δ) (hD : δ ≤ 1.68) :
    (2*π*c^2*sin T) * (traceGauge L T X n d)^2 ≤
      200 * (c^2*sin T * angularForm T (pull d.A X) (pull d.B (image L X))) +
      72004 * (∫ x, physicalError u δ (damp (scaledPull T c d.A X))
        (damp (scaledPull T c d.B (image L X))) x) := by
  obtain ⟨hF,hG⟩ := scaled_regular hX hL d c
  obtain ⟨hs,he⟩ := damped_integrals hX hL hr d c
  rw [← hs,← he]
  exact Strip.integral_bound hF.damp hG.damp hu hU hd hD

theorem unit_size (hX : DiskGeometry T p X) (hL : 0 < L)
    (d : Data n) {c : ℝ} (hc : c * traceGauge L T X n d = 1) :
    (∫ x, physicalSize (scaledPull T c d.A X) (scaledPull T c d.B (image L X)) x) =
      2 * (2*π*sin T) := by
  rw [(strip_integrals hX hL d c).1]
  linear_combination (2 * (2*π*sin T)) * congrArg (fun t : ℝ => t^2) hc

open Filter Topology

/-- Only a one-sided estimate on the angular pairing is required for the
normalized contradiction argument. -/
theorem small_form (hX : DiskGeometry T p X) (hL : 0 < L)
    {φ : ℕ → ℕ} (d : ∀ i, Data (φ i)) (c : ℕ → ℝ) {κ C : ℝ}
    (hn : ∀ i, c i * traceGauge L T X (φ i) (d i) = 1)
    (hz : Tendsto (fun i => c i * cost κ (d i)) atTop (𝓝 0))
    (hb : ∀ᶠ i in atTop, angularForm T (pull (d i).A X) (pull (d i).B (image L X)) ≤
      C * traceGauge L T X (φ i) (d i) * cost κ (d i)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ i in atTop,
      (∫ x, physicalForm (scaledPull T (c i) (d i).A X)
        (scaledPull T (c i) (d i).B (image L X)) x) ≤ ε := by
  intro ε hε
  have h := hz.const_mul (2*sin T*C)
  rw [mul_zero] at h
  have hs := sin_pos_of_pos_of_lt_pi hX.angle.1 hX.angle.2
  filter_upwards [hb,h.eventually (gt_mem_nhds hε)] with i hi he
  rw [(strip_integrals hX hL (d i) (c i)).2]
  refine (mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2 * ((c i)^2*sin T))).trans ?_
  apply le_trans _ he.le
  apply le_of_eq
  linear_combination (2*sin T*C*(c i*cost κ (d i))) * hn i

end TetrationEnergy.Single.Arc
