import TetrationEnergy.Single.KneserUniqueness

/-! # Real continuation of a univalent Abel coordinate

On the initial interval one exponential step puts the argument in the
lens. The two formulas agree with the same analytic coordinate across
the chord, including its germ at the end of the initial interval.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Complex Fixed Orbit

/-- The normalized real coordinate read from the physical lens. -/
def abelReal (L : ℝ) (A : ℂ → ℂ) (x : ℝ) : ℝ :=
  if x < m L then (A (exp ((L:ℂ)*x))).re - 1 else (A x).re

namespace UnivalentAbel
variable {L T x : ℝ} {A σ ψ D : ℂ → ℂ}
variable (q : UnivalentAbel L A) (s : Shape L T σ) (p : Sewing L ψ D)
include q

theorem real_value (h : Certificate L) (hx : x ∈ Icc (m L) ‖P L‖) :
    A x = (abelReal L A x : ℂ) := by
  have hh := q.reflect h ((fundamental_real h).mpr hx)
  rw [conj_ofReal] at hh
  rw [abelReal,if_neg (not_lt.mpr hx.1)]
  exact (conj_eq_iff_re.mp hh.symm).symm

include s p

theorem abel_real_chart :
    EqOn (abelReal L A) (fun t => alpha L T σ ψ t - 1) (Icc 0 ‖P L‖) := by
  have h := s.certificate
  have he := q.agrees h (p.kneser h)
  intro x hx
  rw [abelReal]
  split
  · next hm =>
    have hi : x ∈ Icc 0 (m L) := ⟨hx.1,hm.le⟩
    have ht := exp_mem_lens h hi
    rw [lens_eq_fundamental h] at ht
    rw [he ht]
    simpa only [sub_re,one_re,ofReal_re] using congrArg re (s.coreAbel_initial p hi)
  · next hm =>
    have hi : x ∈ Icc (m L) ‖P L‖ := ⟨not_lt.mp hm,hx.2⟩
    rw [he ((fundamental_real h).mpr hi),s.coreAbel_real p hi,ofReal_re]

/-- Near zero the exponential lands strictly inside the real lens.
Elsewhere on the unit segment equality on the larger interval suffices. -/
theorem abel_real_germ (hx : x ∈ Ico 0 ‖P L‖) :
    abelReal L A =ᶠ[𝓝 x] fun t => alpha L T σ ψ t - 1 := by
  rcases hx.1.eq_or_lt with he|he
  · subst x
    have h := s.certificate
    have ht : Tendsto (fun t => Real.exp (L*t)) (𝓝 0) (𝓝 1) := by
      simpa using (show ContinuousAt (fun t => Real.exp (L*t)) (0:ℝ) by fun_prop).tendsto
    have h₀ := s.real_mem_X (left_mem_Icc.mpr h.m_range.1.le)
    filter_upwards [gt_mem_nhds h.m_range.1,
      ht.eventually (Icc_mem_nhds h.m_range.2 (radius_gt h)),
      continuous_ofReal.continuousAt.eventually (s.X_regular_disk.open_image.eventually_mem h₀)]
      with y hy ht' h₁
    change Real.exp (L*y) ∈ Icc (m L) ‖P L‖ at ht'
    rw [abelReal,if_pos hy,← ofReal_mul,← ofReal_exp,
      q.agrees h (p.kneser h) ((fundamental_real h).mpr ht'),
      s.coreAbel_real p ht',ofReal_re,s.alpha_abel ψ h₁,add_sub_cancel_right]
  filter_upwards [Icc_mem_nhds he hx.2] with y hy using q.abel_real_chart s p hy

omit s p
variable (hl : L = Real.log 2 ∨ L = 1)
include hl

theorem isKneserReal : IsKneserReal L (abelReal L A) := by
  obtain ⟨u,c,v,h,_,hp,s,_⟩ := Weld.stripAtlas_exists hl
  have p := inside_sewing h hp
  refine (isKneserReal_iff_univalent h).mpr ⟨?_,A,q,fun _ hx =>
    q.real_value h ⟨hx.1,hx.2.trans (radius_gt h).le⟩⟩
  intro x hx
  exact ((s.real_kneser p).analytic x hx).congr
    (q.abel_real_germ s p ⟨hx.1,hx.2.trans_lt (radius_gt h)⟩).symm

theorem abel_real_eq : EqOn (abelReal L A) (kneser L) (Icc 0 1) :=
  (q.isKneserReal hl).unique (certificate_of_base hl) (kneser_spec hl)

/-- The first real step also holds at the seam x = m. -/
theorem real_initial (hx : x ∈ Icc 0 (m L)) :
    A (Real.exp (L*x)) = ((kneser L x + 1 : ℝ) : ℂ) := by
  obtain ⟨u,c,v,h,_,hp,s,_⟩ := Weld.stripAtlas_exists hl
  have p := inside_sewing h hp
  have h₁ : x ∈ Icc (0:ℝ) 1 := ⟨hx.1,hx.2.trans h.m_range.2.le⟩
  have h₂ := real_exp_mem_lens h hx
  rw [lens_eq_fundamental h] at h₂
  rw [q.agrees h (p.kneser h) h₂,s.coreAbel_real p ((fundamental_real h).mp h₂),
    s.alpha_initial (Weld.ψ L v) hx,← (s.real_kneser p).unique h (kneser_spec hl) h₁]
  simp

theorem minimum_jets_abelReal (f : ℕ → ℝ → ℝ)
    (hf : ∀ n, MinimizingFunction n L (f n)) (j : ℕ) :
    TendstoUniformlyOn (fun n => iteratedDerivWithin j (f n) (Icc 0 1))
      (iteratedDerivWithin j (fun t => deriv (abelReal L A) 0 / deriv (abelReal L A) t)
        (Icc 0 1)) atTop (Icc 0 1) :=
  (q.isKneserReal hl).uniform_jets hl f hf j

end UnivalentAbel
end TetrationEnergy.Single
