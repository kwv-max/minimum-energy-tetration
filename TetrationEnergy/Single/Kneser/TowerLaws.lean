import TetrationEnergy.Single.Height.TowerJets

/-! The normalized limit on the whole unit interval and on the slit plane. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
open scoped ComplexConjugate
variable {L : ℝ}

theorem kneserTower_abel (hl : L = Real.log 2 ∨ L = 1) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    kneserTower L (kneser L x) = (x : ℂ) := by
  have ht : -2 < kneser L x := lt_of_lt_of_le (by norm_num)
    (((kneser_spec hl).bijective hl).mapsTo hx).1
  rw [kneserTower_real hl ht,kneser_height_left hl hx]

theorem kneserTower_neg_one (hl : L = Real.log 2 ∨ L = 1) :
    kneserTower L (-1) = 0 := by
  simpa only [((kneser_spec hl).data hl).1,Complex.ofReal_neg,Complex.ofReal_one,
    Complex.ofReal_zero] using kneserTower_abel hl (left_mem_Icc.mpr zero_le_one)

/-- Basic laws of the limit, including the precise uniqueness class. -/
structure KneserLaws (L : ℝ) : Prop where
  normalized : kneser L 0 = -1 ∧ kneser L 1 = 0 ∧ ∀ x ∈ Icc (0:ℝ) 1, 0 < deriv (kneser L) x
  bijective : BijOn (kneser L) (Icc 0 1) (Icc (-1) 0)
  realUnique : ∀ A, IsKneserReal L A → EqOn A (kneser L) (Icc 0 1)
  inverse : ∀ x ∈ Icc (0:ℝ) 1, kneserTower L (kneser L x) = (x : ℂ)
  values : kneserTower L (-1) = 0 ∧ kneserTower L 0 = 1
  step : ∀ z ∈ Slit.domain, kneserTower L (z+1) = Complex.exp ((L:ℂ)*kneserTower L z)
  regular : ∀ z ∈ Slit.domain, deriv (kneserTower L) z ≠ 0
  symmetry : ∀ z ∈ Slit.domain, kneserTower L (conj z) = conj (kneserTower L z)
  unique : ∀ T, IsKneserTower L T → EqOn T (kneserTower L) Slit.domain
  ends : ∀ B : ℝ, 0 ≤ B →
    Tendsto (kneserTower L) (comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ B})
      (𝓝 (Fixed.P L)) ∧
    Tendsto (kneserTower L) (comap Complex.im atBot ⊓ 𝓟 {z : ℂ | |z.re| ≤ B})
      (𝓝 (conj (Fixed.P L)))

theorem kneser_laws (hl : L = Real.log 2 ∨ L = 1) : KneserLaws L where
  normalized := (kneser_spec hl).data hl
  bijective := (kneser_spec hl).bijective hl
  realUnique _ h := h.unique (certificate_of_base hl) (kneser_spec hl)
  inverse _ hx := kneserTower_abel hl hx
  values := ⟨kneserTower_neg_one hl,kneserTower_zero hl⟩
  step _ hz := kneserTower_step hl hz
  regular _ hz := (kneserTower_regular hl hz).2
  symmetry _ hz := kneserTower_reflect hl hz
  unique _ h := h.unique hl (kneserTower_spec hl)
  ends B _ := kneserTower_ends hl B

end TetrationEnergy.Single
