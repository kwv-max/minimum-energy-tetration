import TetrationEnergy.Single.KneserCriterion
import TetrationEnergy.Single.Welding.WeldAperture

/-! Change of coordinate assuming only injectivity on the full lens. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Orbit
open Set Filter Topology Complex Warp Fixed Weld
open scoped Real

variable {L : ℝ} {u : Cb} {q D : ℂ → ℂ}

/-- Injective on one closed period, with no conditions on distant translates. -/
structure BandLift (b : ℝ → ℝ) (F : ℂ → ℂ) : Prop where
  lip : ∀ x y, |b x - b y| ≤ |x-y|
  diff : Differentiable ℂ F
  shift : ∀ z, F (z + period) = F z + period
  inj : InjOn F (closedBand b (upper b))

theorem inner_lip (h : Certificate L) (p : Inside h u) (x y : ℝ) :
    |baseGraph u x - baseGraph u y| ≤ |x-y| := by
  have hs : Slant 1 u := by
    intro t
    have hw := (p.solved.1 t).2.2
    change |(u t).im| ≤ 0.47 at hw
    have hc : |Real.sin (u t).im| ≤ Real.cos (u t).im := by
      have ht := sq_le_sq.mpr (hw.trans (le_abs_self _))
      linarith only [ht,Real.abs_sin_le_abs.trans hw,
        Real.one_sub_sq_div_two_le_cos (x := (u t).im)]
    rw [exp_im,exp_re,one_mul,abs_mul,abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left hc (Real.exp_pos _).le
  have hv := path_seam p.solved.1
  have hm (s t : ℝ) (hst : t ≤ s) :
      |baseGraph u s - baseGraph u t| ≤ |s-t| := by
    have hle := hv.re_bijective.1.le_iff_le.mp (show
        (path u (Warp.parameter (path u) t)).re ≤ (path u (Warp.parameter (path u) s)).re by
      rw [hv.parameter_spec,hv.parameter_spec]
      exact hst)
    have ht := hs.inc hle
    rw [sub_im,sub_re,hv.parameter_spec,hv.parameter_spec,one_mul] at ht
    rw [abs_of_nonneg (sub_nonneg.mpr hst)]
    exact ht
  rcases le_total x y with he|he
  · rw [abs_sub_comm,abs_sub_comm x]
    exact hm y x he
  · exact hm x y he

theorem change_of_injective (h : Certificate L) (p : Inside h u)
    (hd : ∀ z ∈ half L, DifferentiableAt ℂ (low L q) z)
    (hs : ∀ t : ℝ, q (advance L t) = q t + period)
    (hi : InjOn q (core L)) :
    ∃ F : ℂ → ℂ, BandLift (baseGraph u) F ∧ ∀ z ∈ core L, F (ψ L u z) = q z := by
  have hp := inside_sewing h p
  obtain ⟨g,hg,he⟩ := hp.delta_descends h hd
  let F := fun w : ℂ => w + g (exp w)
  have hper (w) : F (w + period) = F w + period := by
    unfold F
    rw [period,Complex.exp_periodic]
    ring
  have hh {z} (hz : z ∈ half L) : F (ψ L u z) = q z := by
    unfold F
    rw [he z hz]
    ring
  have hf : ∀ z ∈ core L, F (ψ L u z) = q z := by
    intro z hz
    rcases core_decompose h hz with hv|⟨t,rfl⟩
    · exact hh hv
    rw [hs,hp.seam,← period,hper,hh (real_half h t)]
  refine ⟨F,⟨inner_lip h p,?_,hper,?_⟩,hf⟩
  · intro w
    have ho : IsOpen (univ \ ({0} : Set ℂ)) := isOpen_univ.sdiff isClosed_singleton
    have hm := hg.differentiableAt (ho.mem_nhds ⟨mem_univ (exp w),exp_ne_zero w⟩)
    exact differentiableAt_id.add (hm.comp w differentiableAt_exp)
  · intro v hv w hw heq
    have hex (z) (hz : z ∈ closedBand (baseGraph u) (upper (baseGraph u))) :
        ∃ t ∈ core L, ψ L u t = z :=
      ⟨_,p.vert.maps_closed p.edges hz,p.vert.chi_closed_left p.edges hz⟩
    obtain ⟨x,hx,rfl⟩ := hex v hv
    obtain ⟨y,hy,rfl⟩ := hex w hw
    rw [hf _ hx,hf _ hy] at heq
    exact congrArg _ (hi hx hy heq)

end TetrationEnergy.Single.Orbit
