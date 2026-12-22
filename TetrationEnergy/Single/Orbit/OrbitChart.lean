import TetrationEnergy.Single.Orbit.OrbitWidth
import TetrationEnergy.Single.Orbit.OrbitCenter

/-! A disk representative of a far point, including both the pointed
identity and its derivative. The constants a and b are the two vertical
translations from the strip coordinates. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Complex Fixed Warp Filter Topology Metric
open scoped Real

variable {L T : ℝ} {σ ψ D V : ℂ → ℂ} {z w a b : ℂ}

def coord (T : ℝ) (σ : ℂ → ℂ) (a b w : ℂ) := σ (Maps.logParam T w + a) - b

structure Window (L T : ℝ) (σ : ℂ → ℂ) (z : ℂ) (V : ℂ → ℂ) (w a b : ℂ) : Prop where
  side : V = Maps.X L T σ ∨ V = image L (Maps.X L T σ)
  disk_mem : w ∈ disk
  re_a : a.re = 0
  re_b : b.re = 0
  slab : Maps.logParam T w + a ∈ flat (T-π) (T+2*π)
  point : coord T σ a b w = z
  law : V =ᶠ[𝓝 w] J₀ L ∘ coord T σ a b
  margin : (Maps.logParam T w).im ∈ Icc 0.03 (π-0.03)

theorem Window.re_eq (c : Window L T σ z V w a b) :
    (σ (Maps.logParam T w + a)).re = z.re := by
  have h := congrArg Complex.re c.point
  rwa [coord,sub_re,c.re_b,sub_zero] at h

theorem Window.value (c : Window L T σ z V w a b) : V w = J₀ L z :=
  c.law.self_of_nhds.trans (congrArg (J₀ L) c.point)

namespace Shape
variable (s : Shape L T σ)
include s

theorem X_window (hr : 5.5 < |z.re|) (hz : Safe σ (T+π) (T+2*π) (z + period)) :
    ∃ V w a b, Window L T σ z V w a b := by
  have hs := s.horizontal.restrict (by linarith [Real.pi_pos] : T-π ≤ T+π)
    le_rfl (by linarith [Real.pi_pos] : T+π < T+2*π)
  obtain ⟨w,hw,hg⟩ := (hs.bijective_open.comp (Maps.liftX_bij s.angle)).surjOn hz.mem
  have hv := (Maps.liftX_bij s.angle).mapsTo hw
  change σ (Maps.liftX T w) = z + period at hg
  refine ⟨Maps.X L T σ,w,Maps.level T,period,Or.inl rfl,hw,Maps.level_re _,by simp [period],
    ⟨lt_trans (by linarith [Real.pi_pos] : T-π < T+π) hv.1,hv.2⟩,?_,?_,?_⟩
  · change σ (Maps.liftX T w) - period = z
    rw [hg,add_sub_cancel_right]
  · filter_upwards [isOpen_ball.eventually_mem hw] with u hu
    rw [Maps.X_eq _ _ (ball_subset_away _ hu)]
    exact (Maps.J_down _ _).symm
  · have hh : 5.5 < |(σ (Maps.liftX T w)).re| := by rw [hg]; simpa [period] using hr
    have hm := s.angular_margin hh (Ioo_subset_Icc_self (h₁ T)) (h₂ T) hv (hg.symm ▸ hz)
    rw [Maps.liftX,add_im,Maps.level_im] at hm
    constructor <;> linarith only [hm.1,hm.2]

theorem Y_window (hr : 5.5 < |z.re|) (hz : Safe σ (T-π) T z) :
    ∃ V w a b, Window L T σ z V w a b := by
  obtain ⟨w,hw,hg⟩ := (s.horizontal.imageY.comp (Maps.liftY_bij s.angle)).surjOn hz.mem
  have hv := (Maps.liftY_bij s.angle).mapsTo hw
  change σ (Maps.liftY T w) = z at hg
  refine ⟨image L (Maps.X L T σ),w,((T-π:ℝ):ℂ)*I,0,Or.inr rfl,hw,by simp,zero_re,
    ⟨hv.1,hv.2.trans (h₀ T).2⟩,?_,?_,?_⟩
  · change σ (Maps.liftY T w) - 0 = z
    rw [hg,sub_zero]
  · filter_upwards [isOpen_ball.eventually_mem hw] with u hu
    rw [s.Y_eq (ball_subset_away _ hu)]
    simp only [Function.comp_apply,coord,sub_zero,Maps.liftY]
  · have hh : 5.5 < |(σ (Maps.liftY T w)).re| := by rwa [hg]
    have hm := s.angular_margin hh (hneg T) (Ioo_subset_Icc_self (h₀ T)) hv (hg.symm ▸ hz)
    rw [Maps.liftY,add_im,mul_I_im,ofReal_re] at hm
    constructor <;> linarith only [hm.1,hm.2]

theorem hit_window (hz : Hit σ T z) : ∃ V w a b, Window L T σ z V w a b := by
  rcases s.choose_strip hz with h|h
  · exact s.X_window hz.1 h
  · exact s.Y_window hz.1 h

theorem hit_U (hz : Hit σ T z) : z ∈ regionU σ T := by
  rcases s.choose_strip hz with h|h
  · apply s.subX
    have hh := h.mem
    simp [band,period] at hh
    exact ⟨by linarith only [hh.1],by linarith only [hh.2]⟩
  · exact s.subY h.mem

theorem window_deriv (c : Window L T σ z V w a b) :
    HasDerivAt (coord T σ a b)
      (deriv σ (Maps.logParam T w + a) * deriv (Maps.logParam T) w) w := by
  have hl := (Maps.logParam_analytic s.angle (ball_subset_away _ c.disk_mem)).differentiableAt
  have hd := (s.analytic _ (flat_subset _ _ c.slab)).differentiableAt
  exact (hd.hasDerivAt.comp w (hl.hasDerivAt.add_const a)).sub_const b

theorem window_speed (p : Sewing L ψ D) (c : Window L T σ z V w a b)
    (hz : z ∈ basin L) (hu : z ∈ regionU σ T) :
    logSpeed (W L T σ ψ) (V w) * deriv V w =
      deriv (low L ψ) z * (deriv σ (Maps.logParam T w + a) * deriv (Maps.logParam T) w) := by
  have hr : Regular V := c.side.elim (fun e => e.symm ▸ s.X_regular_disk)
    (fun e => e.symm ▸ s.X_regular_disk.exp_image s.certificate.root.Lpos)
  have hm : V w ∈ region L (Maps.X L T σ) := by rw [c.value]; exact s.J_mem hu
  have hd := (s.logW_regular p hm).1.hasDerivAt.comp w
    (hr.1.differentiableAt (isOpen_ball.mem_nhds c.disk_mem)).hasDerivAt
  have he := (p.low_regular s.certificate hz).1.hasDerivAt.comp_of_eq w
    (s.window_deriv c) c.point.symm
  rw [s.W_speed p hm]
  apply hd.unique
  apply he.congr_of_eventuallyEq
  have hc := (s.window_deriv c).continuousAt
  have hj := (s.openU.inter (basin_open L)).eventually_mem (show coord T σ a b w ∈
    regionU σ T ∩ basin L by rw [c.point]; exact ⟨hu,hz⟩)
  filter_upwards [c.law,hc.eventually hj] with v hv hv'
  rw [Function.comp_apply,hv,Function.comp_apply,s.logW_J ψ hv'.1,lifted_low _ _ hv'.2.1]
  rfl

end Shape
end TetrationEnergy.Single.Orbit
