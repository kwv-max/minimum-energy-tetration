import TetrationEnergy.Single.Rate.Reference.Period
import TetrationEnergy.Single.Rate.Rescale.AverageLimit

/-!
# Almost periodic families with a small tilted mean

Both hypotheses are uniform only where their arguments lie in the half
strip. The tilted mean is taken on the segment starting at `x + y i`.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology MeasureTheory
open Complex (I)

structure BlowFamily (a b R y : ℝ) (D : ℂ) (E : ℕ → ℂ → ℂ) : Prop where
  period : 0 < D.im
  low : a < y
  high : y + D.im < b
  analytic : ∀ i, AnalyticOnNhd ℂ (E i) (halfBand a b R)
  bound : ∃ C : ℝ, 0 < C ∧ ∀ i, ∀ z ∈ halfBand a b R, ‖E i z‖ ≤ C
  jump : TendstoUniformlyOn (fun i z => E i (z+D) - E i z) 0 atTop
    {z | z ∈ halfBand a b R ∧ z+D ∈ halfBand a b R}
  mean : TendstoUniformlyOn (fun i => tilted D (fun w => E i (w + (y:ℂ)*I))) 0 atTop
    (Iio (R - |D.re|))

variable {a b R y x r : ℝ} {D : ℂ} {E : ℕ → ℂ → ℂ} {f : ℂ → ℂ}

theorem BlowFamily.width (h : BlowFamily a b R y D E) : D.im < b - a := by
  linarith [h.low,h.high]

theorem BlowFamily.subseq (h : BlowFamily a b R y D E) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    BlowFamily a b R y D (fun i => E (φ i)) := by
  obtain ⟨C,hC,hb⟩ := h.bound
  exact ⟨h.period,h.low,h.high,fun i => h.analytic (φ i),⟨C,hC,fun i => hb (φ i)⟩,
    h.jump.seq_tendstoUniformlyOn φ hφ,h.mean.seq_tendstoUniformlyOn φ hφ⟩

theorem blow_segment_mem (hd : 0 < D.im) (hl : a < y) (hh : y+D.im < b)
    (hx : x < R - |D.re|) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (x:ℂ) + (t:ℂ)*D + (y:ℂ)*I ∈ halfBand a b R := by
  have h₁ : 0 ≤ t * D.im := mul_nonneg ht.1 hd.le
  have h₂ : t * D.im ≤ D.im := mul_le_of_le_one_left hd.le ht.2
  have h₃ : t * D.re ≤ |D.re| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) ht.1).trans
      (mul_le_of_le_one_left (abs_nonneg _) ht.2)
  simp only [halfBand,mem_setOf_eq,mem_Ioo,Complex.add_im,Complex.add_re,
    Complex.ofReal_im,Complex.ofReal_re,Complex.mul_I_re,Complex.mul_I_im,
    Complex.im_ofReal_mul,Complex.re_ofReal_mul]
  exact ⟨⟨by linarith,by linarith⟩,by linarith⟩

theorem blow_tilted_limit {ι : Type*} {l : Filter ι} {F : ι → ℂ → ℂ}
    (hd : 0 < D.im) (hl : a < y) (hh : y+D.im < b) (hx : x < R - |D.re|)
    (ht : TendstoLocallyUniformlyOn F f l (halfBand a b R))
    (ha : ∀ᶠ i in l, ContinuousOn (F i) (halfBand a b R)) :
    Tendsto (fun i => tilted D (fun w => F i (w + (y:ℂ)*I)) x) l
      (𝓝 (tilted D (fun w => f (w + (y:ℂ)*I)) x)) := by
  let u := fun w : ℂ => w + (y:ℂ)*I
  have hc : Continuous u := continuous_id.add continuous_const
  have hm : MapsTo u (u ⁻¹' halfBand a b R) (halfBand a b R) := fun _ hz => hz
  exact tilted_limit (ht.comp u hm hc.continuousOn)
    (ha.mono fun _ hi => hi.comp hc.continuousOn hm) (fun _ ht => blow_segment_mem hd hl hh hx ht)

/-- A bound relative to a constant passes to the normalized segment average. -/
theorem blow_tilted_sub_le {c : ℂ} {B : ℝ} (hd : 0 < D.im) (hl : a < y) (hh : y+D.im < b)
    (hx : x < R - |D.re|) (hf : ContinuousOn f (halfBand a b R))
    (hb : ∀ z ∈ halfBand a b R, ‖f z - c‖ ≤ B) :
    ‖tilted D (fun w => f (w + (y:ℂ)*I)) x - c‖ ≤ B := by
  let γ := fun t : ℝ => (x:ℂ) + (t:ℂ)*D + (y:ℂ)*I
  have hc : Continuous γ := by unfold γ; fun_prop
  have hm : MapsTo γ (Icc (0:ℝ) 1) (halfBand a b R) := fun _ ht => blow_segment_mem hd hl hh hx ht
  have hi := (hf.comp hc.continuousOn hm).intervalIntegrable_of_Icc (μ := volume) zero_le_one
  have he := norm_tilted_le (D := D) (x := x) (B := B) (f := fun w => f (w + (y:ℂ)*I) - c)
    (fun _ ht => hb _ (hm ht))
  change ‖∫ t in (0:ℝ)..1, (f ∘ γ) t - c‖ ≤ B at he
  rw [intervalIntegral.integral_sub hi intervalIntegrable_const,intervalIntegral.integral_const]
    at he
  simpa only [sub_zero,one_smul,Function.comp_apply,γ,tilted] using he

theorem blow_small_apply {α : Type*} {s : Set α} {F : ℕ → α → ℂ}
    {l : Filter ℕ} {u : ℕ → α} (ht : TendstoUniformlyOn F 0 atTop s)
    (hl : l ≤ atTop) (hu : ∀ᶠ i in l, u i ∈ s) :
    Tendsto (fun i => F i (u i)) l (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hu,(Metric.tendstoUniformlyOn_iff.mp ht ε hε).filter_mono hl] with i hi hi'
  simpa only [Pi.zero_apply,dist_comm] using hi' (u i) hi

end TetrationEnergy.Single.Rate
