import TetrationEnergy.Single.Rate.Estimates.ExponentBoundsRoot
import TetrationEnergy.Single.Rate.JetRate

/-! Numerically certified exponents at the two bases. The reported
eight-place values are rounded to nearest. The powers used in the
last two corollaries are rounded down. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Real Set Filter Topology

private theorem ratio_anti {x y u v : ℝ}
    (hu : 0 < u) (hu' : u ≤ v) (hx : u ≤ x) (hy : x ≤ y) :
    y / (v^2+y^2) ≤ x / (u^2+x^2) := by
  have hx' := hu.trans_le hx
  have hy' := hx'.trans_le hy
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have h₁ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.le hu' 2) hx'.le
  have h₂ := mul_nonneg (sub_nonneg.mpr hy)
    (sub_nonneg.mpr (mul_le_mul hx (hx.trans hy) hu.le hx'.le))
  linarith only [h₁,h₂]

private theorem enclose_exponent {L a b c d m n : ℝ}
    (h : Fixed.Box (Fixed.θ L) a b ∧ Fixed.Box (Fixed.ℓ L) c d)
    (hsep : d ≤ a)
    (hm : m < 2 * (2 * 3.14159265358979323846 * (b/(d^2+b^2)) - 1))
    (hn : 2 * (2 * 3.14159265358979323847 * (a/(c^2+a^2)) - 1) < n) :
    exponent L ∈ Ioo m n := by
  obtain ⟨ht,he⟩ := h
  have hb := ht.positive.trans_le ht.hi
  have hl := ratio_anti he.positive he.hi (he.hi.trans (hsep.trans ht.lo)) ht.hi
  have hu := ratio_anti he.pos he.lo (he.lo.trans (he.hi.trans hsep)) ht.lo
  have hp := mul_le_mul (mul_le_mul_of_nonneg_left pi_gt_d20.le zero_le_two) hl
    (by positivity) (by positivity)
  have hq := mul_le_mul (mul_le_mul_of_nonneg_left pi_lt_d20.le zero_le_two) hu
    (div_nonneg ht.positive.le (by positivity)) (by positivity)
  rw [exponent,Fixed.nu_eq,mul_div_assoc,mem_Ioo]
  exact ⟨by linarith only [hm,hp],by linarith only [hn,hq]⟩

theorem exponent_two : exponent (log 2) ∈ Ioo 9.1682848695 9.1682848728 := by
  apply enclose_exponent ExponentBounds.two_data <;> norm_num

theorem exponent_e : exponent 1 ∈ Ioo 6.8939014395 6.8939014408 := by
  apply enclose_exponent ExponentBounds.e_data <;> norm_num

theorem exponent_two_round : |exponent (log 2) - 9.16828487| < 0.000000005 := by
  rw [abs_lt]
  constructor <;> linarith only [exponent_two.1,exponent_two.2]

theorem exponent_e_round : |exponent 1 - 6.89390144| < 0.000000005 := by
  rw [abs_lt]
  constructor <;> linarith only [exponent_e.1,exponent_e.2]

theorem minimum_rate_of_le {L s : ℝ} (hl : L = log 2 ∨ L = 1) (hs : s ≤ exponent L)
    (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (minimumSequence L n) (Icc 0 1) x -
        iteratedDerivWithin j (kneserSpeed L) (Icc 0 1) x| ≤ C * decay s n := by
  obtain ⟨C,hC,hb⟩ := minimum_rate hl j
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with n hn x hx
  exact (hn x hx).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by simp : 1 ≤ (n:ℝ)+1) (neg_le_neg hs)) hC.le)

theorem minimum_rate_two (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (minimumSequence (log 2) n) (Icc 0 1) x -
        iteratedDerivWithin j (kneserSpeed (log 2)) (Icc 0 1) x| ≤ C * decay 9.16828 n :=
  minimum_rate_of_le (Or.inl rfl) (by linarith only [exponent_two.1]) j

theorem minimum_rate_e (j : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ Icc (0:ℝ) 1,
      |iteratedDerivWithin j (minimumSequence 1 n) (Icc 0 1) x -
        iteratedDerivWithin j (kneserSpeed 1) (Icc 0 1) x| ≤ C * decay 6.89390 n :=
  minimum_rate_of_le (Or.inr rfl) (by linarith only [exponent_e.1]) j

end TetrationEnergy.Single.Rate

