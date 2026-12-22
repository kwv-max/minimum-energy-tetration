import TetrationEnergy.Single.Rate.Rescale.BlowBase
import TetrationEnergy.Single.Rate.Rescale.BlowMontel

/-!
# Limits of real translates

Each fixed half strip is in the translated domains eventually. The
uniform bounds on the jumps and means are preserved under moving the
origin horizontally, so any normal limit has exact period and zero mean.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric
open Complex (I)

variable {a b R y r : ℝ} {D : ℂ} {E : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {x : ℕ → ℝ} {l : Filter ℕ}

def blowShift (E : ℕ → ℂ → ℂ) (x : ℕ → ℝ) (i : ℕ) (z : ℂ) := E i (z + (x i:ℂ))

theorem blowShift_mem {u : ℝ} {z : ℂ} (hu : u + r ≤ R) (hz : z ∈ halfBand a b r) :
    z + (u:ℂ) ∈ halfBand a b R := by
  rw [halfBand,mem_setOf_eq,Complex.add_im,Complex.ofReal_im,add_zero,Complex.add_re,
    Complex.ofReal_re]
  exact ⟨hz.1,by linarith only [hz.2,hu]⟩

theorem blowShift_eventually (hx : Tendsto x l atBot) (R r : ℝ) :
    ∀ᶠ i in l, x i + r ≤ R :=
  (hx.eventually (eventually_le_atBot (R-r))).mono fun _ hi => le_sub_iff_add_le.mp hi

theorem blowShift_bound [l.NeBot] {C : ℝ} (hb : ∀ i, ∀ z ∈ halfBand a b R, ‖E i z‖ ≤ C)
    (hx : ∀ᶠ i in l, x i + r ≤ R)
    (ht : TendstoLocallyUniformlyOn (blowShift E x) f l (halfBand a b r)) :
    ∀ z ∈ halfBand a b r, ‖f z‖ ≤ C := by
  intro z hz
  exact le_of_tendsto (ht.tendsto_at hz).norm (hx.mono fun i hi => hb i _ (blowShift_mem hi hz))

private theorem blowShift_tilted (E : ℕ → ℂ → ℂ) (D : ℂ) (x : ℕ → ℝ) (y t : ℝ) (i : ℕ) :
    tilted D (fun w => blowShift E x i (w + (y:ℂ)*I)) t =
      tilted D (fun w => E i (w + (y:ℂ)*I)) (t+x i) := by
  unfold tilted
  apply intervalIntegral.integral_congr
  intro u _
  simp only [blowShift,Complex.ofReal_add]
  congr 1
  ring

namespace BlowFamily

theorem shift_analytic (h : BlowFamily a b R y D E) (hx : ∀ᶠ i in l, x i + r ≤ R) :
    ∀ᶠ i in l, AnalyticOnNhd ℂ (blowShift E x i) (halfBand a b r) := by
  filter_upwards [hx] with i hi z hz
  exact (h.analytic i _ (blowShift_mem hi hz)).comp (f := fun w => w + (x i:ℂ))
    (analyticAt_id.add analyticAt_const)

/-- The left end becomes the full horizontal strip after translation. -/
theorem shift_normal (h : BlowFamily a b R y D E) (hx : Tendsto x l atBot) :
    LocalNormal l (blowShift E x) {z : ℂ | z.im ∈ Ioo a b} := by
  obtain ⟨C,_,hb⟩ := h.bound
  intro z hz
  have hz' : z ∈ halfBand a b (z.re+1) := ⟨hz,by linarith⟩
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp ((halfBand_open _ _ _).mem_nhds hz')
  have hs := blowShift_eventually hx R (z.re+1)
  refine ⟨r,C,hr,fun w hw => (hsub hw).1,?_⟩
  filter_upwards [hs,h.shift_analytic hs] with i hi hd
  exact ⟨hd.differentiableOn.mono hsub,fun w hw => hb i _ (blowShift_mem hi (hsub hw))⟩

theorem shift_periodic [l.NeBot] (h : BlowFamily a b R y D E) (hl : l ≤ atTop)
    (hx : ∀ᶠ i in l, x i + r ≤ R)
    (ht : TendstoLocallyUniformlyOn (blowShift E x) f l (halfBand a b r)) :
    ∀ z ∈ halfBand a b r, z+D ∈ halfBand a b r → f (z+D) = f z := by
  intro z hz hw
  have he : ∀ᶠ i in l, z + (x i:ℂ) ∈
      {w | w ∈ halfBand a b R ∧ w+D ∈ halfBand a b R} := by
    filter_upwards [hx] with i hi
    exact ⟨blowShift_mem hi hz,by rw [add_right_comm];exact blowShift_mem hi hw⟩
  have hj := blow_small_apply h.jump hl he
  have hs := (ht.tendsto_at hw).sub (ht.tendsto_at hz)
  apply sub_eq_zero.mp
  apply tendsto_nhds_unique hs
  exact hj.congr' (Eventually.of_forall fun i => by simp only [blowShift,add_right_comm z D])

theorem shift_mean [l.NeBot] (h : BlowFamily a b R y D E) (hl : l ≤ atTop)
    (hx : ∀ᶠ i in l, x i + r ≤ R)
    (ht : TendstoLocallyUniformlyOn (blowShift E x) f l (halfBand a b r))
    (t : ℝ) (ht' : t < r - |D.re|) :
    tilted D (fun w => f (w + (y:ℂ)*I)) t = 0 := by
  have hc := (h.shift_analytic hx).mono fun _ hi => hi.continuousOn
  have hs := blow_tilted_limit h.period h.low h.high ht' ht hc
  have hm : ∀ᶠ i in l, t + x i ∈ Iio (R - |D.re|) :=
    hx.mono fun i hi => show t + x i < R - |D.re| by linarith
  apply tendsto_nhds_unique hs
  exact (blow_small_apply h.mean hl hm).congr'
    (Eventually.of_forall fun i => (blowShift_tilted E D x y t i).symm)

end BlowFamily
end TetrationEnergy.Single.Rate
