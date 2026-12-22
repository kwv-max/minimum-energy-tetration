import TetrationEnergy.Single.General.InsideLens
import TetrationEnergy.Single.Slit.Tower

/-! # Inversion on the slit plane from an interior certificate

Only heights represented by real points need a check on the number of
backward logarithms. A second logarithm can occur only above the real
point 1, and no third logarithm is needed.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed Orbit
open scoped ComplexConjugate

variable {L t : ℝ} {A : ℂ → ℂ} {z x : ℂ} {n : ℤ}
variable (q : IsKneserAbel L A) (h : Certificate L)
include q h

theorem Represents.allowed_of_certificate (hr : Represents L A z x n)
    (hz : z ∈ domain) : Allowed n x := by
  by_cases hi : x.im = 0
  · have he := conj_eq_iff_re.mp (conj_eq_iff_im.mpr hi)
    have hx := (half_condition h).mp hr.1
    obtain ⟨he',hu,hb⟩ := q.real_range_of_certificate h
      (show x.re ∈ Icc (m L) ‖P L‖ from ⟨hx.1,(re_le_norm _).trans hx.2.le⟩)
    rw [he] at he' hu hb
    have hzi : z.im = 0 := hr.imag.trans (congrArg im he')
    have hzr := Or.resolve_right (show -2 < z.re ∨ z.im ≠ 0 from hz) (not_not.mpr hzi)
    rw [hr.2,add_re,intCast_re] at hzr
    have hn : -3 < n := by exact_mod_cast (by linarith [hu.2] : (-3:ℝ) < (n:ℝ))
    rcases show 0 ≤ n ∨ n = -1 ∨ n = -2 by omega with hn|hn|hn
    · exact Or.inl hn
    · exact Or.inr (Or.inr (Or.inl ⟨hn,h.m_range.1.trans_le hx.1⟩))
    refine Or.inr (Or.inr (Or.inr ⟨hn,?_⟩))
    rw [hn] at hzr
    push_cast at hzr
    exact lt_of_not_ge (fun hx' => by linarith [hb hx'])
  exact Or.inr (Or.inl hi)

/-- A single allowed representative gives the local inverse, forward
translation and conjugation symmetry. -/
theorem tower_local_of_certificate (hz : z ∈ domain) :
    (AnalyticAt ℂ (tower L A) z ∧ deriv (tower L A) z ≠ 0) ∧
    tower L A (z+1) = exp ((L:ℂ)*tower L A z) ∧
    tower L A (conj z) = conj (tower L A z) := by
  obtain ⟨x,n,hr⟩ := represents_exists q z
  have hc := hr.allowed_of_certificate q h hz
  have hx := half_fundamental h hr.1
  refine ⟨?_,?_,?_⟩
  · have ha : AnalyticAt ℂ (fun y => A y + n) x := (q.analytic _ hx).add analyticAt_const
    have hd : deriv (fun y => A y + n) x ≠ 0 := by
      rw [deriv_add_const]; exact q.deriv_ne_zero h hx
    rw [hr.2]
    exact invert_germ (f := fun y => A y+n) (x := x) ha hd (iterate_analytic h hc)
      (iterate_deriv_ne_zero h hc) (translate_germ q h hr.1 n)
  · have ht : Represents L A (z+1) x (n+1) :=
      ⟨hr.1,by rw [hr.2,Int.cast_add,Int.cast_one,add_assoc]⟩
    rw [ht.value q,hr.value q]
    exact iterate_succ h hc
  rw [(hr.reflect q h).value q,hr.value q]
  exact iterate_conj h hc

/-- Circular edge points have a chord representative one level below. -/
theorem tower_inverse_of_certificate : LeftInvOn (tower L A) A (fundamental L) := by
  intro y hy
  obtain ⟨u,hu,rfl⟩ := (fundamental_bijective h).surjOn hy
  rcases core_decompose h hu with ht|⟨r,rfl⟩
  · exact tower_inverse_half q (mem_image_of_mem (J₀ L) ht)
  rw [q.jump h,advance_real h,← h.seam_identity]
  simpa only [Int.cast_one] using! tower_translate q (mem_image_of_mem (J₀ L) (real_half h r)) 1

/-- Along the initial interval, the representative is one step forward. -/
theorem tower_abel_of_certificate (ht : t ∈ Icc (0:ℝ) 1) :
    tower L A (kneser L t) = (t:ℂ) := by
  rcases lt_or_ge t (m L) with hm|hm
  · have hu : (Real.exp (L*t) : ℂ) ∈ lensHalf L := by
      rw [lensHalf_real h,radius h]
      exact ⟨h.m_range.2.le.trans (Real.one_le_exp (mul_nonneg h.root.Lpos.le ht.1)),
        Real.exp_lt_exp.mpr (mul_lt_mul_of_pos_left hm h.root.Lpos)⟩
    have hh := tower_translate q hu (-1)
    rw [q.real_initial_of_certificate h ⟨ht.1,hm.le⟩,ofReal_add,ofReal_one,Int.cast_neg,
      Int.cast_one,add_neg_cancel_right,ofReal_exp,ofReal_mul] at hh
    exact hh.trans (backward_forward h (by simp [Real.pi_pos]))
  rw [← q.real_eq_of_certificate h ⟨hm,ht.2⟩]
  exact tower_inverse_half q (real_mem_lensHalf h ⟨hm,ht.2⟩)

end TetrationEnergy.Single.Slit
