import TetrationEnergy.Single.Slit.TowerDomain

/-!
# Kneser tetration on the slit plane

The criterion uses the inverse relation on the original lens. Neither
the end limits nor the functional equation for the inverse are inputs.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Fixed Orbit
open scoped ComplexConjugate

def kneserAbel (L : ℝ) : ℂ → ℂ := Classical.epsilon (IsKneserAbel L)
def kneserTower (L : ℝ) : ℂ → ℂ := Slit.tower L (kneserAbel L)

structure IsKneserTower (L : ℝ) (F : ℂ → ℂ) : Prop where
  analytic : AnalyticOnNhd ℂ F Slit.domain
  inverse : ∃ A, UnivalentAbel L A ∧ LeftInvOn F A (fundamental L)

variable {L : ℝ} {A F G : ℂ → ℂ} {z : ℂ}
variable (hl : L = Real.log 2 ∨ L = 1)
include hl

theorem kneserAbel_spec : IsKneserAbel L (kneserAbel L) :=
  Classical.epsilon_spec (exists_kneser_abel (certificate_of_base hl))

theorem kneserTower_spec : IsKneserTower L (kneserTower L) :=
  ⟨fun _ hz => (Slit.tower_regular (kneserAbel_spec hl) hl hz).1,
    kneserAbel L,(kneserAbel_spec hl).univalent (certificate_of_base hl),
    Slit.tower_inverse (kneserAbel_spec hl) hl⟩

theorem IsKneserTower.inverse_of_univalent (hF : IsKneserTower L F)
    (hA : UnivalentAbel L A) : LeftInvOn F A (fundamental L) := by
  obtain ⟨B,hB,he⟩ := hF.inverse
  intro z hz
  rw [hA.unique (certificate_of_base hl) hB hz]
  exact he hz

theorem IsKneserTower.unique (hF : IsKneserTower L F) (hG : IsKneserTower L G) :
    EqOn F G Slit.domain := by
  have h := certificate_of_base hl
  have q := kneserAbel_spec hl
  have r := q.univalent h
  exact Slit.inverse_unique q h hF.analytic hG.analytic fun _ hx =>
    (hF.inverse_of_univalent hl r hx).trans (hG.inverse_of_univalent hl r hx).symm

theorem kneserTower_real {t : ℝ} (ht : -2 < t) :
    kneserTower L t = (heightExtension L (kneserInverse L) t : ℂ) :=
  Slit.tower_real (kneserAbel_spec hl) hl ht

theorem kneserTower_zero : kneserTower L 0 = 1 :=
  Slit.tower_zero (kneserAbel_spec hl) (certificate_of_base hl)

theorem kneserTower_step (hz : z ∈ Slit.domain) :
    kneserTower L (z+1) = Complex.exp ((L:ℂ)*kneserTower L z) :=
  Slit.tower_step (kneserAbel_spec hl) hl hz

theorem kneserTower_reflect (hz : z ∈ Slit.domain) :
    kneserTower L (conj z) = conj (kneserTower L z) :=
  Slit.tower_reflect (kneserAbel_spec hl) hl hz

theorem kneserTower_regular (hz : z ∈ Slit.domain) :
    AnalyticAt ℂ (kneserTower L) z ∧ deriv (kneserTower L) z ≠ 0 :=
  Slit.tower_regular (kneserAbel_spec hl) hl hz

theorem kneserTower_inverse :
    LeftInvOn (kneserTower L) (kneserAbel L) (fundamental L) :=
  Slit.tower_inverse (kneserAbel_spec hl) hl

theorem kneserTower_ends (B : ℝ) :
    Tendsto (kneserTower L) (comap Complex.im atTop ⊓ 𝓟 {z : ℂ | |z.re| ≤ B})
      (𝓝 (P L)) ∧
    Tendsto (kneserTower L) (comap Complex.im atBot ⊓ 𝓟 {z : ℂ | |z.re| ≤ B})
      (𝓝 (conj (P L))) :=
  ⟨Slit.tower_upper (kneserAbel_spec hl) (certificate_of_base hl) B,
    Slit.tower_lower (kneserAbel_spec hl) hl B⟩

end TetrationEnergy.Single
