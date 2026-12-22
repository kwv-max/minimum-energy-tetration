import TetrationEnergy.Single.Orbit.OrbitReal
import Mathlib.Analysis.Complex.OpenMapping

/-! Rigidity on the universal covering plane. An injective entire map
fixing the positive multiples of a nonzero period and the origin is
the identity. Invert at infinity and use the identity theorem at zero. -/
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Filter Topology Complex
open scoped Real

variable {f : ℂ → ℂ}

theorem inv_extension (hf : Differentiable ℂ f) (hi : Function.Injective f)
    (hz : f 0 = 0) : ∃ g : ℂ → ℂ, AnalyticOnNhd ℂ g (Metric.ball 0 1) ∧
      ∀ z : ℂ, z ≠ 0 → g z = (f z⁻¹)⁻¹ := by
  have ha : AnalyticOnNhd ℂ f univ := hf.differentiableOn.analyticOnNhd isOpen_univ
  have ho : IsOpenMap f := ha.is_constant_or_isOpenMap.resolve_left (by
    rintro ⟨w,hw⟩
    exact one_ne_zero (hi ((hw 1).trans (hw 0).symm)))
  have hz' : f '' Metric.ball 0 1 ∈ 𝓝 (0:ℂ) := by
    exact (ho _ Metric.isOpen_ball).mem_nhds ⟨0,Metric.mem_ball_self one_pos,hz⟩
  obtain ⟨r,hr,hs⟩ := Metric.mem_nhds_iff.mp hz'
  let F (z : ℂ) := (f z⁻¹)⁻¹
  have hd : DifferentiableOn ℂ F (Metric.ball 0 1 \ {0}) := by
    intro z h
    have hn : z ≠ 0 := h.2
    exact (((hf z⁻¹).comp z (differentiableAt_id.inv hn)).inv
      (show f z⁻¹ ≠ 0 from (hi.ne (inv_ne_zero hn)).trans_eq hz)).differentiableWithinAt
  have hb : BddAbove (norm ∘ F '' (Metric.ball 0 1 \ {0})) := by
    refine ⟨r⁻¹,?_⟩
    rintro _ ⟨z,hz₁,rfl⟩
    change ‖(f z⁻¹)⁻¹‖ ≤ r⁻¹
    rw [norm_inv]
    apply inv_anti₀ hr
    by_contra! hc
    obtain ⟨w,hw,he⟩ := hs (show f z⁻¹ ∈ Metric.ball 0 r by simpa using hc)
    rw [hi he] at hw
    have hzp : z ≠ 0 := hz₁.2
    have hl : ‖z‖ < 1 := by simpa using hz₁.1
    have hu : ‖z‖⁻¹ < 1 := by simpa using hw
    exact hu.not_ge (one_le_inv₀ (norm_pos_iff.mpr hzp) |>.mpr hl.le)
  refine ⟨_,(Complex.differentiableOn_update_limUnder_of_bddAbove
    (Metric.ball_mem_nhds _ zero_lt_one) hd hb).analyticOnNhd Metric.isOpen_ball,?_⟩
  intro z hn
  rw [Function.update_of_ne hn]

theorem entire_nat (hf : Differentiable ℂ f) (hi : Function.Injective f)
    (hn : ∀ n : ℕ, f n = n) : f = id := by
  obtain ⟨g,hg,he⟩ := inv_extension hf hi (by simpa using hn 0)
  let v : ℕ → ℂ := fun n => ((n:ℂ)+1)⁻¹
  have hv : Tendsto v atTop (𝓝 (0:ℂ)) := by
    simpa [Function.comp_def,v,one_div] using
      (continuous_ofReal.tendsto 0).comp tendsto_one_div_add_atTop_nhds_zero_nat
  have hne (n : ℕ) : v n ≠ 0 := by
    rw [show v n = ((n+1:ℕ):ℂ)⁻¹ by simp [v]]
    exact inv_ne_zero (Nat.cast_ne_zero.mpr n.succ_ne_zero)
  have hfreq : ∃ᶠ z in 𝓝[≠] (0:ℂ), g z = id z := by
    intro hc
    have hv' := tendsto_nhdsWithin_iff.mpr
      (show Tendsto v atTop (𝓝 0) ∧ ∀ᶠ n in atTop, v n ∈ ({0}ᶜ : Set ℂ) from
        ⟨hv,Eventually.of_forall hne⟩)
    obtain ⟨n,h⟩ := (hv'.eventually hc).exists
    apply h
    rw [he _ (hne _),show v n = ((n+1:ℕ):ℂ)⁻¹ by simp [v],inv_inv,hn,id_eq]
  have hg' := hg.eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_id) (convex_ball (0:ℂ) 1).isPreconnected (Metric.mem_ball_self zero_lt_one) hfreq
  have hh : f =ᶠ[𝓝 (2:ℂ)] id := by
    have ht : (1:ℝ) < ‖(2:ℂ)‖ := by norm_num
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds ht)] with z hz
    have h' : z⁻¹ ∈ Metric.ball (0:ℂ) 1 := by
      rw [Metric.mem_ball,dist_zero_right,norm_inv]
      exact inv_lt_one_of_one_lt₀ hz
    have hq := hg' h'
    have hnz : z ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hz)
    rw [he _ (inv_ne_zero hnz),inv_inv,inv_inj] at hq
    exact hq
  exact funext fun z =>
    (hf.differentiableOn.analyticOnNhd isOpen_univ).eqOn_of_preconnected_of_eventuallyEq
      analyticOnNhd_id isPreconnected_univ (mem_univ 2) hh (mem_univ z)

theorem entire_shift (hf : Differentiable ℂ f) (hi : Function.Injective f)
    (hp : ∀ z, f (z + period) = f z + period) (z : ℂ) : f z = f 0 + z := by
  have he (n : ℕ) : f ((n:ℂ)*period) = f 0 + (n:ℂ)*period := by
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.cast_succ,add_mul,one_mul,hp,ih,add_assoc]
  let g := fun t : ℂ => (f (t*period) - f 0) / period
  have hd : Differentiable ℂ g := by
    unfold g
    fun_prop
  have hgi : Function.Injective g := by
    intro w v hv
    exact mul_right_cancel₀ period_ne (hi (sub_left_inj.mp ((div_left_inj' period_ne).mp hv)))
  have hn (n : ℕ) : g n = n := by
    unfold g
    rw [he,add_sub_cancel_left,mul_div_cancel_right₀ _ period_ne]
  have hh := congrFun (entire_nat hd hgi hn) (z/period)
  change (f (z/period*period)-f 0)/period = z/period at hh
  rw [div_mul_cancel₀ _ period_ne,div_left_inj' period_ne] at hh
  exact sub_eq_iff_eq_add'.mp hh

end TetrationEnergy.Single.Orbit
