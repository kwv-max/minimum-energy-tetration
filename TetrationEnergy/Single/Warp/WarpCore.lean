import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz

/-! Real coordinates for a holomorphic map whose derivative has positive real
part. A scalar level graph is obtained by projecting a local holomorphic
inverse and taking a second, real, inverse. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Warp
open Filter Set Topology
open Complex (I)

def point (x y : ℝ) : ℂ := (x:ℂ) + (y:ℂ) * I

@[simp] theorem point_re (x y : ℝ) : (point x y).re = x := by simp [point]
@[simp] theorem point_im (x y : ℝ) : (point x y).im = y := by simp [point]
@[simp] theorem point_parts (z : ℂ) : point z.re z.im = z := Complex.re_add_im z

@[fun_prop] theorem point_continuous (x : ℝ) : Continuous (point x) := by
  unfold point
  fun_prop

@[fun_prop] theorem point_continuous' (y : ℝ) : Continuous (fun x => point x y) := by
  unfold point
  fun_prop

def band (b t : ℝ → ℝ) := {z : ℂ | z.im ∈ Ioo (b z.re) (t z.re)}
def closedBand (b t : ℝ → ℝ) := {z : ℂ | z.im ∈ Icc (b z.re) (t z.re)}

def flat (l h : ℝ) := {z : ℂ | z.im ∈ Ioo l h}
def closedFlat (l h : ℝ) := {z : ℂ | z.im ∈ Icc l h}

variable {b t : ℝ → ℝ} {l h x y a M : ℝ} {z d : ℂ} {f : ℂ → ℂ}

@[simp] theorem point_band : point x y ∈ band b t ↔ y ∈ Ioo (b x) (t x) := by simp [band]
@[simp] theorem point_closedBand : point x y ∈ closedBand b t ↔ y ∈ Icc (b x) (t x) := by
  simp [closedBand]
@[simp] theorem point_flat : point x y ∈ flat l h ↔ y ∈ Ioo l h := by simp [flat]
@[simp] theorem point_closedFlat : point x y ∈ closedFlat l h ↔ y ∈ Icc l h := by
  simp [closedFlat]

theorem band_subset (b t : ℝ → ℝ) : band b t ⊆ closedBand b t :=
  fun _ hz => ⟨hz.1.le,hz.2.le⟩

theorem flat_subset (l h : ℝ) : flat l h ⊆ closedFlat l h :=
  fun _ hz => ⟨hz.1.le,hz.2.le⟩

theorem band_open (hb : Continuous b) (ht : Continuous t) : IsOpen (band b t) :=
  (isOpen_lt (hb.comp Complex.continuous_re) Complex.continuous_im).inter
    (isOpen_lt Complex.continuous_im (ht.comp Complex.continuous_re))

theorem band_closed (hb : Continuous b) (ht : Continuous t) : IsClosed (closedBand b t) :=
  (isClosed_le (hb.comp Complex.continuous_re) Complex.continuous_im).inter
    (isClosed_le Complex.continuous_im (ht.comp Complex.continuous_re))

theorem flat_open (l h : ℝ) : IsOpen (flat l h) := isOpen_Ioo.preimage Complex.continuous_im
theorem flat_closed (l h : ℝ) : IsClosed (closedFlat l h) :=
  isClosed_Icc.preimage Complex.continuous_im

theorem flat_convex (l h : ℝ) : Convex ℝ (flat l h) :=
  (convex_halfSpace_im_gt l).inter (convex_halfSpace_im_lt h)

theorem closedBand_subset_closure (ho : ∀ x, b x < t x) :
    closedBand b t ⊆ closure (band b t) := by
  intro z hz
  have hm : MapsTo (point z.re) (Ioo (b z.re) (t z.re)) (band b t) :=
    fun _ hy => point_band.mpr hy
  have he := hm.closure (point_continuous z.re)
  rw [closure_Ioo (ho z.re).ne] at he
  simpa using he (show z.im ∈ Icc (b z.re) (t z.re) from hz)

theorem closedFlat_subset_closure (ho : l < h) : closedFlat l h ⊆ closure (flat l h) :=
  closedBand_subset_closure (b := fun _ => l) (t := fun _ => h) (fun _ => ho)

/-- The speed along a level set of either component. -/
def speed (d : ℂ) : ℝ := ‖d‖^2 / d.re

theorem ne_of_re (hd : 0 < d.re) : d ≠ 0 := by
  intro h
  simp [h] at hd

theorem inverse_pos (hd : 0 < d.re) : 0 < (d⁻¹).re := by
  rw [Complex.inv_re]
  exact div_pos hd (Complex.normSq_pos.mpr (ne_of_re hd))

theorem speed_inv (d : ℂ) : speed d = ((d⁻¹).re)⁻¹ := by
  rw [speed,Complex.inv_re,inv_div,Complex.normSq_eq_norm_sq]

theorem speed_lower (hd : 0 < d.re) : d.re ≤ speed d := by
  rw [speed,le_div_iff₀ hd,← Complex.normSq_eq_norm_sq]
  exact Complex.re_sq_le_normSq d

theorem speed_upper (ha : 0 < a) (hd : a ≤ d.re) (hm : ‖d‖ ≤ M) :
    speed d ≤ M^2 / a :=
  div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (norm_nonneg _) hm 2) ha hd

theorem inverse_re_lower (ha : 0 < a) (hd : a ≤ d.re) (hm : ‖d‖ ≤ M) :
    a / M^2 ≤ (d⁻¹).re := by
  rw [Complex.inv_re,Complex.normSq_eq_norm_sq]
  exact div_le_div₀ (ha.le.trans hd) hd (sq_pos_of_pos (ha.trans_le
    (hd.trans (Complex.re_le_norm _)))) (pow_le_pow_left₀ (norm_nonneg _) hm 2)

theorem horizontal_re (hf : HasStrictDerivAt f d (point x y)) :
    HasStrictDerivAt (fun u => (f (point u y)).re) d.re x := by
  have h : HasStrictDerivAt (fun z : ℂ => z + (y:ℂ)*I) 1 (x:ℂ) :=
    (hasStrictDerivAt_id _).add_const _
  have h₁ : HasStrictDerivAt (f ∘ fun z : ℂ => z + (y:ℂ)*I) (d*1) (x:ℂ) := hf.comp_of_eq _ h rfl
  rw [mul_one] at h₁
  exact h₁.real_of_complex

theorem horizontal_im (hf : HasStrictDerivAt f d (point x y)) :
    HasStrictDerivAt (fun u => (f (point u y)).im) d.im x := by
  have he := horizontal_re (hf.const_mul (-I))
  simpa only [neg_mul, Complex.neg_re, Complex.I_mul_re,neg_neg] using he

theorem vertical_im (hf : HasStrictDerivAt f d (point x y)) :
    HasStrictDerivAt (fun u => (f (point x u)).im) d.re y := by
  have h : HasStrictDerivAt (fun z : ℂ => (x:ℂ) + z * I) I (y:ℂ) := by
    simpa using ((hasStrictDerivAt_id (y:ℂ)).mul_const I).const_add (x:ℂ)
  have h₁ : HasStrictDerivAt (f ∘ fun z : ℂ => (x:ℂ) + z * I) (d*I) (y:ℂ) :=
    hf.comp_of_eq _ h rfl
  simpa only [point,Function.comp_apply,neg_mul,Complex.neg_re,Complex.I_mul_re,
    Complex.mul_I_im,neg_neg] using (h₁.const_mul (-I)).real_of_complex

/-- Invert a projected local holomorphic inverse. The uniqueness hypothesis
is only local, so there is no implicit global invertibility assumption. -/
theorem level_deriv {line : ℝ → ℂ} {proj : ℂ → ℝ} {q : ℝ → ℝ} {r : ℝ}
    (hf : HasStrictDerivAt f d z) (hd : 0 < d.re) (he : f z = line r)
    (hc : Continuous line)
    (hp : ∀ {g : ℂ → ℂ} {d' : ℂ}, HasStrictDerivAt g d' (line r) →
      HasStrictDerivAt (fun u => proj (g (line u))) d'.re r)
    (hq : ∀ᶠ w in 𝓝 z, ∀ u, f w = line u → q (proj w) = u) :
    HasStrictDerivAt q (speed d) (proj z) := by
  have hn := ne_of_re hd
  let g := hf.localInverse f d z hn
  have hg : HasStrictDerivAt g d⁻¹ (line r) := he ▸ hf.to_localInverse hn
  have hg₀ : g (line r) = z := by
    rw [← he]
    exact (hf.eventually_left_inverse hn).self_of_nhds
  have hr : ∀ᶠ w in 𝓝 (line r), f (g w) = w := by
    rw [← he]
    exact hf.eventually_right_inverse hn
  have ht : Tendsto (fun u => g (line u)) (𝓝 r) (𝓝 z) := by
    simpa only [Function.comp_def,hg₀] using hg.hasDerivAt.continuousAt.tendsto.comp (hc.tendsto r)
  have hleft : ∀ᶠ u in 𝓝 r, q (proj (g (line u))) = u := by
    filter_upwards [(hc.tendsto r).eventually hr,ht.eventually hq] with u hu h
    exact h u hu
  have h := (hp hg).to_local_left_inverse (inverse_pos hd).ne' hleft
  rw [hg₀,← speed_inv] at h
  exact h

/-- A uniform positive slope gives global surjectivity as well as monotonicity. -/
theorem increasing_bijective {q : ℝ → ℝ} (ha : 0 < a) (hc : Continuous q)
    (hg : ∀ x y, x ≤ y → a * (y-x) ≤ q y - q x) :
    StrictMono q ∧ Function.Surjective q := by
  refine ⟨fun x y h => sub_pos.mp ((mul_pos ha (sub_pos.mpr h)).trans_le (hg x y h.le)),?_⟩
  intro r
  let B := |r - q 0| / a
  have hp : 0 ≤ B := by unfold B; positivity
  have he : a * B = |r-q 0| := mul_div_cancel₀ _ ha.ne'
  have h₁ := hg (-B) 0 (neg_nonpos.mpr hp)
  have h₂ := hg 0 B hp
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc (neg_le_self hp) hc.continuousOn
    (show r ∈ Icc (q (-B)) (q B) by
      constructor <;> linarith [le_abs_self (r - q 0),neg_le_abs (r - q 0)])
  exact ⟨x,hx⟩

end TetrationEnergy.Single.Warp
