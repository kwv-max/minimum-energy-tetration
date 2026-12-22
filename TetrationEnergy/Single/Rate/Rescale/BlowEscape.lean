import TetrationEnergy.Single.Rate.Rescale.BlowShift

/-!
# Vanishing along every sequence escaping down the half strip

A translated limit is bounded and periodic on the full horizontal strip.
Its only possible value is its tilted mean, which is zero. All ultrafilter
limits therefore agree, giving local uniform convergence of the translates.
-/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.BlowFamily
open Set Filter Topology
open Complex (I)

variable {a b R y y' : ℝ} {D : ℂ} {E : ℕ → ℂ → ℂ} {f : ℂ → ℂ}
    {x : ℕ → ℝ} {z : ℕ → ℂ} {l : Filter ℕ}

theorem shift_limit_zero [l.NeBot] (h : BlowFamily a b R y D E)
    (hl : l ≤ atTop) (hx : Tendsto x l atBot)
    (ha : AnalyticOnNhd ℂ f {z : ℂ | z.im ∈ Ioo a b})
    (ht : TendstoLocallyUniformlyOn (blowShift E x) f l {z : ℂ | z.im ∈ Ioo a b}) :
    ∀ z : ℂ, z.im ∈ Ioo a b → f z = 0 := by
  have hu (r : ℝ) : TendstoLocallyUniformlyOn (blowShift E x) f l (halfBand a b r) :=
    ht.mono fun _ hz => hz.1
  have hp (z : ℂ) (hz : z.im ∈ Ioo a b) (hw : (z+D).im ∈ Ioo a b) :
      f (z+D) = f z := by
    let r := max z.re (z+D).re + 1
    apply h.shift_periodic hl (blowShift_eventually hx R r) (hu r)
    · exact ⟨hz,by unfold r; linarith [le_max_left z.re (z+D).re]⟩
    · exact ⟨hw,by unfold r; linarith [le_max_right z.re (z+D).re]⟩
  obtain ⟨C,hC,hb⟩ := h.bound
  have hbf (z : ℂ) (hz : z.im ∈ Ioo a b) : ‖f z‖ ≤ C :=
    blowShift_bound hb (blowShift_eventually hx R (z.re+1)) (hu (z.re+1)) z ⟨hz,by linarith⟩
  obtain ⟨c,hc⟩ := periodic_strip_const h.period h.width ha hp ⟨C,hC,hbf⟩
  let r := |D.re|+1
  have hr : 0 < r - |D.re| := by unfold r; linarith
  have hm := h.shift_mean hl (blowShift_eventually hx R r) (hu r) 0 hr
  have hf : ContinuousOn f (halfBand a b r) := ha.continuousOn.mono fun _ hz => hz.1
  have he := blow_tilted_sub_le (c := c) (B := 0) h.period h.low h.high hr hf
    (fun w hw => by rw [hc _ hw.1,sub_self,norm_zero])
  rw [hm,zero_sub,norm_neg,norm_le_zero_iff] at he
  exact fun z hz => (hc z hz).trans he

private theorem eventually_of_ultras {P : ℕ → Prop}
    (h : ∀ p : Ultrafilter ℕ, (p : Filter ℕ) ≤ l → ∀ᶠ i in (p : Filter ℕ), P i) :
    ∀ᶠ i in l, P i := by
  change {i | P i} ∈ l
  rw [← le_principal_iff,le_iff_ultrafilter]
  exact fun p hp => le_principal_iff.mpr (h p hp)

/-- All translated fields converge to zero on compact subsets of the strip. -/
theorem shift_zero (h : BlowFamily a b R y D E) (hx : Tendsto x atTop atBot) :
    TendstoLocallyUniformlyOn (blowShift E x) 0 atTop {z : ℂ | z.im ∈ Ioo a b} := by
  have ho : IsOpen {z : ℂ | z.im ∈ Ioo a b} := isOpen_Ioo.preimage Complex.continuous_im
  apply (tendstoLocallyUniformlyOn_iff_forall_isCompact ho).mpr
  intro K hK hc
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  apply eventually_of_ultras
  intro p hp
  obtain ⟨f,ha,ht⟩ := montel_ultrafilter (h.shift_normal (hx.mono_left hp))
  have he := h.shift_limit_zero hp (hx.mono_left hp) ha ht
  have ht' : TendstoLocallyUniformlyOn (blowShift E x) 0 (p : Filter ℕ) K :=
    (ht.mono hK).congr_right (fun w hw => he w (hK hw))
  exact Metric.tendstoUniformlyOn_iff.mp
    ((tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hc).mp ht') _ hε

/-- The imaginary coordinates may vary in any fixed compact subset. -/
theorem escape_of_compact (h : BlowFamily a b R y D E)
    (hr : Tendsto (fun i => (z i).re) atTop atBot) {K : Set ℝ}
    (hc : IsCompact K) (hk : K ⊆ Ioo a b) (hi : ∀ᶠ i in atTop, (z i).im ∈ K) :
    Tendsto (fun i => E i (z i)) atTop (𝓝 0) := by
  let m := fun u : ℝ => (u:ℂ)*I
  have hm : Continuous m := Complex.continuous_ofReal.mul continuous_const
  have hs : m '' K ⊆ {z : ℂ | z.im ∈ Ioo a b} := by
    rintro _ ⟨u,hu,rfl⟩
    simpa only [mem_setOf_eq,m,Complex.mul_I_im,Complex.ofReal_re] using hk hu
  have ht := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact (hc.image hm)).mp
    ((h.shift_zero hr).mono hs)
  have hu : ∀ᶠ i in atTop, m (z i).im ∈ m '' K := hi.mono fun _ => mem_image_of_mem m
  apply (blow_small_apply ht le_rfl hu).congr'
  filter_upwards with i
  rw [blowShift,add_comm,show ((z i).re:ℂ) + m (z i).im = z i from Complex.re_add_im _]

theorem escape (h : BlowFamily a b R y D E)
    (hr : Tendsto (fun i => (z i).re) atTop atBot)
    (hi : Tendsto (fun i => (z i).im) atTop (𝓝 y')) (hy : y' ∈ Ioo a b) :
    Tendsto (fun i => E i (z i)) atTop (𝓝 0) := by
  obtain ⟨u,hu,hu'⟩ := exists_between hy.1
  obtain ⟨v,hv,hv'⟩ := exists_between hy.2
  exact h.escape_of_compact hr isCompact_Icc (Icc_subset_Ioo hu hv')
    (hi.eventually (Icc_mem_nhds hu' hv))

end TetrationEnergy.Single.Rate.BlowFamily
