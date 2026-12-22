import TetrationEnergy.Single.Height.FlowSeed
import TetrationEnergy.Single.Height.HeightCompact

/-! Uniform convergence of all fixed derivatives at real heights,
including the integer seams. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Welding

variable {L : ℝ} {F : ℕ → ℝ → ℝ} {v : ℝ → ℝ}

theorem SmoothLimit.inverse (h : SmoothLimit F v (Icc 0 1))
    (hp : ∀ x ∈ Icc (0:ℝ) 1, 0 < v x) :
    SmoothLimit (fun n => flowSeed (F n)) (flowSeed v) (Icc (-1) 0) := by
  have hc := h.2.1.mono fun _ ha => ha.continuousOn
  obtain ⟨a,b,hv,hb⟩ := Recover.common_bounds hc h.uniform hp
  have ht := flowSeed_spec hv h.1
  have hu : ∀ᶠ n in atTop, InverseFlow (F n) (flowSeed (F n)) :=
    (hb.and h.2.1).mono fun _ hx => flowSeed_spec hx.1 hx.2
  refine h.flow (Recover.time_tendsto hc h.uniform hp) isCompact_Icc isCompact_Icc
    ht.analytic (hu.mono fun _ hx => hx.analytic) (ht.maps hv)
    ((hu.and hb).mono fun _ hx => hx.1.maps hx.2) ?_ ht.ode (hu.mono fun _ hx => hx.ode)
  exact (((Recover.uniform hc h.uniform hp).2).congr_right ht.same.symm).congr
    (hu.mono fun _ hx => fun _ hy => (hx.same hy).symm)

variable (hl : L = Real.log 2 ∨ L = 1)
include hl

theorem minimum_inverse_smooth :
    SmoothLimit (fun n => flowSeed (minimumSequence L n)) (flowSeed (kneserSpeed L))
      (Icc (-1) 0) :=
  (minimum_smooth hl).inverse ((kneser_spec hl).speed_pos hl)

theorem kneser_flow_same :
    EqOn (heightExtension L (flowSeed (kneserSpeed L)))
      (heightExtension L (kneserInverse L)) (Ioi (-2)) := by
  obtain ⟨_,_,hv⟩ := (kneser_spec hl).speed_bounds hl
  have ht := flowSeed_spec hv (kneser_speed_analytic hl)
  exact heightExtension_congr (certificate_of_base hl).root.Lpos (ht.seed hv)
    (ht.same.trans (kneser_inverse_recovered hl))

theorem kneser_height_analytic :
    AnalyticOnNhd ℝ (heightExtension L (kneserInverse L)) (Ioi (-2)) := by
  obtain ⟨_,_,hv⟩ := (kneser_spec hl).speed_bounds hl
  have ha := kneser_speed_analytic hl
  have ht := flowSeed_spec hv ha
  intro x hx
  exact (ht.analytic_extension hv (certificate_of_base hl).root.Lpos ha
    (kneser_speed_julia hl) x hx).congr
      ((isOpen_Ioi.eventually_mem hx).mono fun _ hy => kneser_flow_same hl hy)

theorem minimum_flow_data : ∀ᶠ n in atTop,
    HeightSeed (flowSeed (minimumSequence L n)) ∧
    EqOn (heightExtension L (flowSeed (minimumSequence L n)))
        (heightExtension L (recoveredInverse (minimumSequence L n))) (Ioi (-2)) ∧
    ∀ x ∈ Ioi (-2:ℝ), ContDiffAt ℝ (n+1:ℕ) (heightExtension L (flowSeed (minimumSequence L n))) x := by
  have hL := (certificate_of_base hl).root.Lpos
  obtain ⟨_,_,_,hb⟩ := minimum_speed_bounds hl
  filter_upwards [hb,(minimum_smooth hl).2.1] with n hv ha
  have ht := flowSeed_spec hv ha
  exact ⟨ht.seed hv,heightExtension_congr hL (ht.seed hv) ht.same,
    ht.finite hv hL ha (minimumSequence_minimizes hL n).1⟩

theorem minimum_height_contDiff : ∀ᶠ n in atTop,
    ContDiffOn ℝ (n+1:ℕ) (heightExtension L (recoveredInverse (minimumSequence L n))) (Ioi (-2)) := by
  filter_upwards [minimum_flow_data hl] with n hn
  have h : ContDiffOn ℝ (n+1:ℕ)
      (heightExtension L (flowSeed (minimumSequence L n))) (Ioi (-2)) :=
    fun x hx => (hn.2.2 x hx).contDiffWithinAt
  exact h.congr hn.2.1.symm

theorem minimum_height_jets (j : ℕ) {K : Set ℝ} (hK : IsCompact K) (hs : K ⊆ Ioi (-2)) :
    TendstoUniformlyOn (fun n => iteratedDeriv j
        (heightExtension L (recoveredInverse (minimumSequence L n))))
      (iteratedDeriv j (heightExtension L (kneserInverse L))) atTop K := by
  have hL := (certificate_of_base hl).root.Lpos
  obtain ⟨_,_,hv⟩ := (kneser_spec hl).speed_bounds hl
  have ha := kneser_speed_analytic hl
  have ht := flowSeed_spec hv ha
  have hu := ht.analytic_extension hv hL ha (kneser_speed_julia hl)
  have hb := minimum_flow_data hl
  have hj := height_jets_of_smooth hL (ht.seed hv) (hb.mono fun _ hn => hn.1)
    (minimum_inverse_smooth hl) j (fun x hx => (hu x hx).contDiffAt)
      ((hb.and (eventually_ge_atTop j)).mono fun n hn x hx =>
        (hn.1.2.2 x hx).of_le (by exact_mod_cast hn.2.trans (Nat.le_succ n))) hK hs
  have hg {f g : ℝ → ℝ} (e : EqOn f g (Ioi (-2))) :
      EqOn (iteratedDeriv j f) (iteratedDeriv j g) K := by
    intro x hx
    have he : f =ᶠ[𝓝 x] g := (isOpen_Ioi.eventually_mem (hs hx)).mono fun _ hy => e hy
    exact he.iteratedDeriv_eq j
  exact (hj.congr_right (hg (kneser_flow_same hl))).congr
    (hb.mono fun _ hn _ hx => hg hn.2.1 hx)

end TetrationEnergy.Single
