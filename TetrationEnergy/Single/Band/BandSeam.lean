import TetrationEnergy.Single.Band.BandBase

/-! Differentiability across the two graph seams. Matching values along
a regular parametrized curve force the two complex derivatives to agree. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Band
open Complex Set Filter Topology Weld Fixed
open Fixed.Gluing (period down up region)
open scoped Real ComplexConjugate

private theorem curve_agree {f g : ℂ → ℂ} {γ : ℝ → ℂ} {s : ℝ} {d z : ℂ}
    (hf : DifferentiableAt ℂ f z) (hg : DifferentiableAt ℂ g z) (he : γ s = z)
    (hγ : HasDerivAt γ d s) (hn : d ≠ 0) (hh : ∀ t, f (γ t) = g (γ t)) :
    HasDerivAt f (deriv g z) z := by
  subst z
  have hfg : f ∘ γ = g ∘ γ := funext hh
  have ha := hf.hasDerivAt.comp s hγ
  rw [hfg] at ha
  exact hf.hasDerivAt.congr_deriv (mul_right_cancel₀ hn
    (ha.unique (hg.hasDerivAt.comp s hγ)))

private theorem split_deriv {f g : ℂ → ℂ} {z d : ℂ} (hf : HasDerivAt f d z)
    (hg : HasDerivAt g d z) (he : f z = g z)
    (P : ℂ → Prop) [DecidablePred P] :
    HasDerivAt (fun t => if P t then f t else g t) d z := by
  have hh : (if P z then f z else g z) = g z := by split <;> simp [he]
  rw [hasDerivAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Asymptotics.isLittleO_iff.mp hf.isLittleO hε,
    Asymptotics.isLittleO_iff.mp hg.isLittleO hε] with t ht hu
  simp only [hh]
  split
  · rw [← he]; exact ht
  · exact hu

variable {L c : ℝ} {u : Cb} {z : ℂ}

def lowerPatch (L : ℝ) (u : Cb) (c : ℝ) (z : ℂ) :=
  if gap u c z < 0 then down L (Φ L u c (z+period)) else Φ L u c z

def upperPatch (L : ℝ) (u : Cb) (c : ℝ) (z : ℂ) :=
  if 2*π < gap u c z then up L (Φ L u c (z-period)) else Φ L u c z

theorem lowerPatch_value (L : ℝ) (hz : z ∈ base u c) : lowerPatch L u c z = Φ L u c z :=
  if_neg (not_lt_of_ge (mem_base.mp hz).1)

theorem upperPatch_value (L : ℝ) (hz : z ∈ base u c) : upperPatch L u c z = Φ L u c z :=
  if_neg (not_lt_of_ge (mem_base.mp hz).2)

theorem base_diff (h : Certificate L) (p : Outside L u c) (hz : z ∈ base u c) :
    DifferentiableAt ℂ (Φ L u c) z := (base_deriv h p hz).differentiableAt

theorem lowerPatch_deriv (h : Certificate L) (p : Outside L u c) (hz : z ∈ base u c) :
    HasDerivAt (lowerPatch L u c) (deriv (Φ L u c) z) z := by
  have hd := base_diff h p hz
  rcases (mem_base.mp hz).1.eq_or_lt with he|ht
  · have ht' : gap u c (z+period) = 2*π := by rw [gap_add,← he,zero_add]
    let t := Warp.parameter (path u) z.re
    have hh : head u c t = z+period := by
      simpa only [add_re,Gluing.period_re,add_zero,t] using edge_rep p ht'
    let f := fun w => down L (Φ L u c (w+period))
    have hf : DifferentiableAt ℂ f z := by
      have hb : z+period ∈ base u c := mem_base.mpr (by rw [ht'];exact right_mem_Icc.mpr Real.two_pi_pos.le)
      have hu : Φ L u c (z+period)-period ∈ region := by
        rw [← hh,head_value p]
        exact Or.inl (by rw [sub_im,Warp.point_im,period_im,sub_self,abs_zero];norm_num)
      have hk : DifferentiableAt ℂ (fun w => Φ L u c (w+period)) z :=
        (base_diff h p hb).comp z (differentiableAt_id.add_const period)
      exact (h.down_range hu).1.differentiableAt.comp z hk
    have hg : ∀ s, f (head u c s-period) = Φ L u c (head u c s-period) := by
      intro s
      unfold f
      rw [sub_add_cancel,down_value h p]
    have ha : head u c t-period = z := by rw [hh,add_sub_cancel_right]
    have hu := curve_agree hf hd (γ := fun s => head u c s-period) ha
      ((head_deriv u c t).sub_const period) (exp_ne_zero _) hg
    exact split_deriv hu hd.hasDerivAt (by simpa only [ha] using hg t) (fun w => gap u c w < 0)
  · apply hd.hasDerivAt.congr_of_eventuallyEq
    filter_upwards [(gap_cont p).continuousAt.eventually (lt_mem_nhds ht)] with w hw
    exact if_neg (not_lt.mpr (le_of_lt hw))

theorem upperPatch_deriv (h : Certificate L) (p : Outside L u c) (hz : z ∈ base u c) :
    HasDerivAt (upperPatch L u c) (deriv (Φ L u c) z) z := by
  have hd := base_diff h p hz
  rcases (mem_base.mp hz).2.eq_or_lt with he|ht
  · let t := Warp.parameter (path u) z.re
    have hh : head u c t = z := edge_rep p he
    let f := fun w => up L (Φ L u c (w-period))
    have hf : DifferentiableAt ℂ f z := by
      have hb : z-period ∈ base u c := mem_base.mpr (by
        rw [gap_sub,he,sub_self];exact left_mem_Icc.mpr Real.two_pi_pos.le)
      have hu : |(Φ L u c (z-period)-(θ L : ℂ)*I).im| ≤ 0.73*θ L := by
        rw [← hh,tail_value h p,Warp.point,add_sub_cancel_right,ofReal_im,abs_zero]
        exact mul_nonneg (by norm_num) h.root.angle.1.le
      have hk : DifferentiableAt ℂ (fun w => Φ L u c (w-period)) z :=
        (base_diff h p hb).comp z (differentiableAt_id.sub_const period)
      have hi : DifferentiableAt ℂ (up L) ((fun w => Φ L u c (w-period)) z) :=
        (h.up_analytic hu).differentiableAt
      change DifferentiableAt ℂ (up L ∘ (fun w => Φ L u c (w-period))) z
      exact hi.comp z hk
    have hg : ∀ s, f (head u c s) = Φ L u c (head u c s) := up_value h p
    have hu := curve_agree hf hd hh (head_deriv u c t) (exp_ne_zero _) hg
    exact split_deriv hu hd.hasDerivAt (by simpa only [hh] using hg t) (fun w => 2*π < gap u c w)
  · apply hd.hasDerivAt.congr_of_eventuallyEq
    filter_upwards [(gap_cont p).continuousAt.eventually (gt_mem_nhds ht)] with w hw
    exact if_neg (not_lt.mpr (le_of_lt hw))

end TetrationEnergy.Single.Band
