import TetrationEnergy.Single.Rate.Rescale.WindowChartGap
import TetrationEnergy.Single.Rate.Reference.EndBounds

/-!
# Depth along the straightened end

The real correction changes the horizontal exponential by a bounded
factor. A closed vertical subinterval of the open strip also keeps its
sine bounded away from zero.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Real
variable {T a b : ℝ} {D : ℂ} {X Y : ℂ → ℂ} (p : EndParam T D X Y)

private theorem exp_small_add {g : ℂ → ℂ} (h : Tendsto g leftward (𝓝 0)) :
    ∀ᶠ s in leftward, 1/2 * Real.exp s.re ≤ Real.exp (s + g s).re ∧
      Real.exp (s + g s).re ≤ 2 * Real.exp s.re := by
  have ht : Tendsto (fun s => Real.exp (g s).re) leftward (𝓝 1) := by
    simpa using! (Complex.continuous_re.continuousAt.tendsto.comp h).rexp
  filter_upwards [ht.eventually (Icc_mem_nhds (by norm_num : (1:ℝ)/2 < 1)
    (by norm_num : (1:ℝ) < 2))] with s hs
  rw [Complex.add_re,Real.exp_add,mul_comm (Real.exp s.re)]
  exact ⟨mul_le_mul_of_nonneg_right hs.1 (exp_pos _).le,
    mul_le_mul_of_nonneg_right hs.2 (exp_pos _).le⟩

theorem back_sine (ha : 0 < a) (hb : b < π) :
    ∃ m : ℝ, 0 < m ∧ ∀ᶠ s in leftward, s.im ∈ Ioo a b → m ≤ sin (p.back s).im := by
  by_cases hab : a < b
  · have hn : (Icc (a/2) ((b+π)/2)).Nonempty :=
      nonempty_Icc.mpr (by linarith [pi_pos])
    obtain ⟨x,hx,hmin⟩ := isCompact_Icc.exists_isMinOn hn Real.continuous_sin.continuousOn
    have hx' : x ∈ Ioo 0 π := ⟨lt_of_lt_of_le (half_pos ha) hx.1,hx.2.trans_lt (by linarith)⟩
    refine ⟨sin x,sin_pos_of_mem_Ioo hx',?_⟩
    filter_upwards [p.back_im ha hb] with s hs h
    exact hmin (hs h)
  exact ⟨1,zero_lt_one,Eventually.of_forall fun _ h => (hab (h.1.trans h.2)).elim⟩

theorem depth_bounds (ha : 0 < a) (hb : b < π) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ s in leftward, s.im ∈ Ioo a b →
      c * Real.exp s.re ≤ depth (p.chart s) ∧ depth (p.chart s) ≤ C * Real.exp s.re := by
  obtain ⟨m,hm,hmin⟩ := p.back_sine ha hb
  have ht := sin_pos_of_mem_Ioo p.angle
  refine ⟨sin T * m,16 * sin T,by positivity,by positivity,?_⟩
  filter_upwards [hmin,p.back_strip ha hb,exp_small_add p.back_small,
    p.back_left.eventually (eventually_chi_den T (g := id) exp_leftward)] with s h₁ h₂ he hd hs
  obtain ⟨_,hl,hu⟩ := chi_depth_bounds p.angle (Strip.open_subset_closed (h₂ hs)) hd
  change 1/2 * Real.exp s.re ≤ Real.exp (p.back s).re ∧
    Real.exp (p.back s).re ≤ 2 * Real.exp s.re at he
  rw [p.chart_eq]
  constructor
  · refine le_trans ?_ hl
    calc
      _ = 2 * sin T * (1/2 * Real.exp s.re) * m := by ring
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left he.1 (by positivity))
        (h₁ hs) hm.le (by positivity)
  exact hu.trans ((mul_le_mul_of_nonneg_left he.2 (by positivity)).trans_eq (by ring))

/-- The upper bound holds even on the two boundary lines. -/
theorem depth_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ z in leftward, z ∈ Strip.closedStrip →
      depth (Strip.chi T z) ≤ C * Real.exp (p.forward z).re := by
  have ht := sin_pos_of_mem_Ioo p.angle
  refine ⟨16 * sin T,by positivity,?_⟩
  filter_upwards [eventually_chi_den T (g := id) exp_leftward,exp_small_add p.forward_small]
    with z hn he hz
  have hd := (chi_depth_bounds p.angle hz hn).2.2
  have h : 1/2 * Real.exp z.re ≤ Real.exp (p.forward z).re := he.1
  exact hd.trans ((show 8 * sin T * Real.exp z.re =
    16 * sin T * (1/2 * Real.exp z.re) by ring).trans_le
      (mul_le_mul_of_nonneg_left h (by positivity)))

end TetrationEnergy.Single.Rate.EndParam
