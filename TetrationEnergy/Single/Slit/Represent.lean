import TetrationEnergy.Single.Slit.SlitBasic

/-! The half-open lens gives a unique representative of any complex height. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Slit
open Set Filter Topology Complex Fixed Orbit
open scoped Real ComplexConjugate

variable {L : ℝ} {A : ℂ → ℂ} {z x : ℂ} {n : ℤ}


theorem exp_erase (a : ℂ) (n : ℤ) :
    exp (period*(a+n)) = exp (period*a) := by
  rw [mul_add,mul_comm period (n:ℂ),period]
  exact (Complex.exp_periodic.int_mul n) _

theorem represents_exists (q : IsKneserAbel L A) (z : ℂ) :
    ∃ x n, Represents L A z x n := by
  obtain ⟨x,hx,he⟩ := q.tiles.surjOn (show exp (period*z) ∈ ({0}ᶜ : Set ℂ)
    from exp_ne_zero _)
  obtain ⟨n,hn⟩ := exp_eq_exp_iff_exists_int.mp he.symm
  refine ⟨x,n,hx,mul_left_cancel₀ period_ne ?_⟩
  rw [mul_add,mul_comm period (n:ℂ)]
  exact hn

theorem Represents.unique (q : IsKneserAbel L A) {y : ℂ} {m : ℤ}
    (hx : Represents L A z x n) (hy : Represents L A z y m) : x = y ∧ n = m := by
  have h₁ : exp (period*z) = exp (period*A x) := by rw [hx.2,exp_erase]
  have h₂ : exp (period*z) = exp (period*A y) := by rw [hy.2,exp_erase]
  have hxy := q.tiles.injOn hx.1 hy.1 (h₁.symm.trans h₂)
  have h := hx.2.symm.trans hy.2
  rw [hxy] at h
  exact ⟨hxy,by exact_mod_cast add_left_cancel h⟩

theorem represents (q : IsKneserAbel L A) (z : ℂ) :
    Represents L A z (basePoint L A z) (level L A z) := by
  obtain ⟨x,n,h⟩ := represents_exists q z
  exact Classical.epsilon_spec (p := fun p : ℂ × ℤ => Represents L A z p.1 p.2) ⟨(x,n),h⟩

theorem Represents.value (q : IsKneserAbel L A) (h : Represents L A z x n) :
    tower L A z = iterate L n x := by
  obtain ⟨h₁,h₂⟩ := (represents q z).unique q h
  rw [tower,h₁,h₂]

theorem tower_translate (q : IsKneserAbel L A) (hx : x ∈ lensHalf L) (n : ℤ) :
    tower L A (A x + n) = iterate L n x :=
  Represents.value q ⟨hx,rfl⟩

theorem tower_inverse_half (q : IsKneserAbel L A) (hx : x ∈ lensHalf L) :
    tower L A (A x) = x := by
  simpa only [Int.cast_zero,add_zero,zero_iterate] using tower_translate q hx 0

theorem tower_zero (q : IsKneserAbel L A) (h : Certificate L) : tower L A 0 = 1 := by
  have hm : (1:ℂ) ∈ lensHalf L := by
    simpa using real_mem_lensHalf h (right_mem_Icc.mpr h.m_range.2.le)
  rw [← q.normalized,tower_inverse_half q hm]

end TetrationEnergy.Single.Slit
