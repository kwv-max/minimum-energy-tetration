import TetrationEnergy.Single.Rate.Reference.Model
import TetrationEnergy.Single.Geometry.MapsDisk

/-! Continue a common interior field through either arc by using
the other coordinate, which maps that arc into the open region. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Real Maps
open scoped ComplexConjugate

variable {L κ T d u δ : ℝ} {X H F U W S : ℂ → ℂ} {D : ℝ → ℝ} {w : ℂ}

def continuation (L T : ℝ) (X H : ℂ → ℂ) (w : ℂ) : ℂ :=
  if (logParam T w).im < π/2 then pull H (image L X) w else pull H X w

theorem boundary_cases (hT : T ∈ Ioo (0:ℝ) π) (hw : w ∈ away T) (hn : w ∉ disk) :
    (logParam T w).im = 0 ∨ (logParam T w).im = π := by
  have hs : w ∈ sphere (0:ℂ) 1 := by
    apply mem_sphere_zero_iff_norm.mpr
    exact le_antisymm (mem_closedBall_zero_iff.mp hw.1) (le_of_not_gt (mt mem_ball_zero_iff.mpr hn))
  rw [logParam_arc hT ⟨hs,hw.2⟩]
  split <;> simp

theorem param_recover (hT : T ∈ Ioo (0:ℝ) π) (hw : w ∈ away T) {y : ℝ}
    (he : (logParam T w).im = y) :
    Strip.chi T (Strip.delta (logParam T w).re y) = w := by
  rw [← he, Strip.delta,Complex.re_add_im,chi_logParam hT hw]

theorem other_chart (h : Atlas L κ T d u δ X U W D) (hw : w ∈ away T) (hn : w ∉ disk) :
    ((logParam T w).im = 0 ∧ image L X w ∈ X '' disk) ∨
    ((logParam T w).im = π ∧ X w ∈ image L X '' disk) := by
  rcases boundary_cases h.inside.angle hw hn with he|he
  · exact Or.inl ⟨he,by simpa only [param_recover h.inside.angle hw he] using (h.bottom (logParam T w).re)⟩
  · exact Or.inr ⟨he,by simpa only [param_recover h.inside.angle hw he] using (h.top (logParam T w).re)⟩

theorem continuation_eq (hx : DiskGeometry T d X) (hL : 0 < L)
    (hl : ∀ w ∈ disk, H (X w) = F w * deriv X w)
    (hr : ∀ w ∈ disk, H (image L X w) = F w * deriv (image L X) w) :
    EqOn (continuation L T X H) F disk := by
  intro z hz
  have hm := ball_subset_away T hz
  rw [continuation]
  split
  · exact (div_eq_iff ((Strip.rightChart hx hL).nonzero z hm)).mpr (hr z hz)
  · exact (div_eq_iff (hx.regular z hm)).mpr (hl z hz)

theorem continuation_analytic (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (hf : field L X H) (ha : AnalyticOnNhd ℂ F disk)
    (hl : ∀ w ∈ disk, H (X w) = F w * deriv X w)
    (hr : ∀ w ∈ disk, H (image L X w) = F w * deriv (image L X) w) :
    AnalyticOnNhd ℂ (continuation L T X H) (away T) := by
  intro z hz
  by_cases hi : z ∈ disk
  · exact (ha _ hi).congr ((isOpen_ball.eventually_mem hi).mono
      fun _ hm => (continuation_eq h.inside hL hl hr hm).symm)
  have ht := h.inside.diskTrace hL
  have hh := hf.1.analyticOnNhd (region_open hL ⟨ht.1,ht.2.2.1⟩)
  have hc : ContinuousAt (fun v => (logParam T v).im) z :=
    Complex.continuous_im.continuousAt.comp (logParam_analytic h.inside.angle hz).continuousAt
  rcases other_chart h hz hi with ⟨he,hm⟩|⟨he,hm⟩
  · have hy := Strip.rightChart h.inside hL
    have hd := hy.analytic _ hz
    have hp : AnalyticAt ℂ (pull H (image L X)) z :=
      ((hh _ (Or.inl hm)).comp hd).div hd.deriv (hy.nonzero _ hz)
    apply hp.congr
    filter_upwards [hc.eventually (gt_mem_nhds
      (show (logParam T z).im < π/2 by rw [he]; positivity))] with x hx
    exact (if_pos hx).symm
  · have hd := h.inside.analytic _ hz
    have hp : AnalyticAt ℂ (pull H X) z :=
      ((hh _ (Or.inr hm)).comp hd).div hd.deriv (h.inside.regular _ hz)
    apply hp.congr
    filter_upwards [hc.eventually (lt_mem_nhds
      (show π/2 < (logParam T z).im by rw [he]; linarith [pi_pos]))] with x hx
    exact (if_neg hx.not_gt).symm

theorem continuation_symmetry (he : EqOn S F disk) (hc : AnalyticOnNhd ℂ S (away T))
    (hs : ∀ z ∈ disk, F (conj z) = conj (F z)) : ∀ w ∈ away T, S (conj w) = conj (S w) := by
  have h : EqOn (S ∘ conj) (conj ∘ S) disk := by
    intro w hw
    have hw' : conj w ∈ disk := by simpa [disk,mem_ball_zero_iff] using hw
    simp only [Function.comp_apply,he hw,he hw',hs _ hw]
  apply h.of_subset_closure (hc.continuousOn.comp (by fun_prop) (fun _ hz => Contour.conj_away hz))
    (continuous_star.comp_continuousOn hc.continuousOn) (ball_subset_away T)
  rw [disk, closure_ball _ one_ne_zero]
  exact fun _ hw => hw.1

end TetrationEnergy.Single.Rate
