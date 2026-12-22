import TetrationEnergy.Single.RealFixed.Uniform.Heights

/-! Joint convergence for arbitrary sequences of bases between 1 and the critical base. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Set Filter Topology Welding Recover

/-- Each parameter is chosen once, independently of the degree. -/
def byBase (a : ℝ) (h : a ∈ Ioc (1:ℝ) (exp (1 / exp 1))) : Param (log a) :=
  Classical.choice (param_of_le (Real.log_pos h.1)
    ((Real.log_le_iff_le_exp (zero_lt_one.trans h.1)).mpr h.2))

theorem byBase_spec {a : ℝ} (ha : a ∈ Ioc (1:ℝ) (exp (1 / exp 1))) :
    let p := byBase a ha
    Results (log a) (exp p.t) p.speed ∧
    StrictAntiOn p.speed (Icc 0 (exp p.t)) ∧
    Speed (log a) 1 p.speed :=
  ⟨(byBase a ha).result,(byBase a ha).decreases,(byBase a ha).unit_speed⟩

/-- The base may vary arbitrarily with k, even tending to 1 or crossing to the
double fixed point infinitely often. Always compare to the solution at the same base.
D = 0 gives the usual absolute error for the velocity and all its jets up to J. -/
theorem uniform_real_fixed {M : ℝ} (hM : 0 ≤ M) (J D : ℕ) :
    ∃ C > (0:ℝ), ∀ᶠ k : ℕ in atTop, J < k ∧
    ∀ a : ℝ, ∀ ha : a ∈ Ioc (1:ℝ) (exp (1 / exp 1)),
    ∀ g, Trial (log a) k g →
      energyAt k g ≤ M * energyAt k (minimumAt (log a) k) →
      let H := (byBase a ha).speed
      Recovers (log a) k g ∧
      (∀ j ≤ J, ∀ x ∈ Icc (0:ℝ) 1,
        (1/log a)^D * |iteratedDerivWithin j g (Icc 0 1) x -
          iteratedDerivWithin j H (Icc 0 1) x| ≤ C / k) ∧
      ∀ h ∈ Ioi (-2:ℝ),
        |recoveredTower (log a) g h - recoveredTower (log a) H h| ≤ C/k := by
  obtain ⟨A,hA,ha⟩ := uniform_jets hM J D
  obtain ⟨B,hB,hb⟩ := uniform_heights hM
  refine ⟨A+B,by positivity,?_⟩
  filter_upwards [ha,hb] with k hx hy
  refine ⟨hx.1,fun a h g hg he => ?_⟩
  have h₁ := hx.2 (byBase a h) g hg he
  have h₂ := hy (byBase a h) g hg he
  exact ⟨h₂.1,fun j hj x h' => (h₁ j hj x h').trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hB.le) (by positivity)),
    fun t ht => (h₂.2 t ht).trans
      (div_le_div_of_nonneg_right (le_add_of_nonneg_left hA.le) (by positivity))⟩

/-- Direct statement for the original minimizers, with no competitor argument. -/
theorem uniform_minimum :
    ∃ C > (0:ℝ), ∀ᶠ k : ℕ in atTop,
    ∀ a : ℝ, ∀ ha : a ∈ Ioc (1:ℝ) (exp (1 / exp 1)),
      let H := (byBase a ha).speed
      let G := minimumAt (log a) k
      Recovers (log a) k G ∧
      (∀ x ∈ Icc (0:ℝ) 1, |G x - H x| ≤ C/k) ∧
      ∀ h ∈ Ioi (-2:ℝ),
        |recoveredTower (log a) G h - recoveredTower (log a) H h| ≤ C/k := by
  obtain ⟨C,hC,hb⟩ := uniform_real_fixed zero_le_one 0 0
  refine ⟨C,hC,?_⟩
  filter_upwards [hb] with k hk a ha
  have h' := hk.2 a ha _ (minimumAt_least (Real.log_pos ha.1) hk.1).1 (by simp)
  exact ⟨h'.1,by simpa using h'.2.1 0 le_rfl,h'.2.2⟩

end TetrationEnergy.Single.RealFixed
