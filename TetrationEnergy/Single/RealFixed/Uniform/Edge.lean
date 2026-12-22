import TetrationEnergy.Single.RealFixed.Uniform.Small
import TetrationEnergy.Single.RealFixed.Uniform.Absorb

/-! Uniform estimates at the open end a ↓ 1. Arbitrary fixed inverse powers are allowed. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Finset


open Set Filter Topology
variable {L s R x : ℝ} (p : Param L) {n : ℕ} {d : Data n}

def edgeJet (R : ℝ) (j : ℕ) := R*18 + jetScale j * edgeCost R

theorem Param.edge_raw (ht : p.t ≤ 1/4) (hR : 0 ≤ R)
    (hs : 4 ≤ s) (hk : 1 ≤ s*p.t) (he : p.F s = s)
    (j : ℕ) (hj : j ≤ n) (hn : 1 ≤ n) (hd : Cap L R d) (hx : x ∈ Icc (0:ℝ) 1) :
    |iteratedDerivWithin j d.raw.value (Icc 0 1) x -
      iteratedDerivWithin j p.speed (Icc 0 1) x| ≤
    R*18 * (((n:ℝ)+1)^j * (s^3 * profile s n)) +
      jetScale j * edgeCost R * (s^(j+7) * profile s n) := by
  have h₀ : 1 < s := by linarith
  have hl : p.t < 1 := by linarith
  have hp := (profile_pos (zero_lt_one.trans h₀) n).le
  have ha : ((n+1).descFactorial (j+1):ℝ) ≤ ((n:ℝ)+1)^j * (((n:ℝ)+1)*scaleTop p.t n) := by
    have hv : ((n+1).descFactorial (j+1):ℝ) ≤ (((n+1:ℕ):ℝ))^(j+1) := by
      exact_mod_cast Nat.descFactorial_le_pow (n+1) (j+1)
    rw [Nat.cast_add_one,pow_succ] at hv
    exact hv.trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right (by positivity) (p.one_top n)) (by positivity))
  have hv := (jet_remainder_le d hx hj).trans (mul_le_mul ha (tail_le_density hd.1)
    (norm_nonneg _) (by have := p.top_pos n; positivity))
  rw [mul_assoc,mul_assoc] at hv
  have hh := p.approx_exp_at hl h₀ he hR hn (edge_mono hs n) hd
  have hn' := mul_nonneg (p.expError_nn h₀ hR) hp
  have hl' := p.left_scaled hn' hh j hx
  refine (abs_sub_le _ (iteratedDeriv j d.left x) _).trans (add_le_add ?_ ?_)
  · have hh' := (p.density_exp hl h₀ he hR hd hn).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (p.small_top ht hs hk he) hR) hp)
    exact (hv.trans (mul_le_mul_of_nonneg_left hh' (by positivity))).trans_eq (by ring)
  · have hh' := mul_le_mul_of_nonneg_right (p.small_error ht hs hk he hR) hp
    exact (hl'.trans (mul_le_mul (p.factor_control hk j) hh' hn'
      (by have := jetScale_pos j; have := zero_lt_one.trans h₀; positivity))).trans_eq
        (by rw [show j+7 = j+3+4 by omega, pow_add s (j+3) 4]; ring)

theorem edge_all (hR : 0 ≤ R) (j D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ {L : ℝ} (p : Param L), p.t ≤ 1/4 →
      ∀ d : Data n, Cap L R d → ∀ x ∈ Icc (0:ℝ) 1,
      (1/p.t)^D * |iteratedDerivWithin j d.raw.value (Icc 0 1) x -
        iteratedDerivWithin j p.speed (Icc 0 1) x| ≤ edgeJet R j * (1/2:ℝ)^n := by
  filter_upwards [uniform_absorb j (D+3), uniform_absorb 0 (D+(j+7)),
    eventually_ge_atTop 1, eventually_ge_atTop j] with n hr ha hn hj L p ht d hd x hx
  obtain ⟨s,hs,hk,he⟩ := p.small_pair ht
  have hh := p.edge_raw ht hR hs hk he j hj hn hd hx
  have ht' := p.pos
  have hp := p.inv_scale hk
  refine (mul_le_mul (pow_le_pow_left₀ (by positivity) hp.2.2.1 D) hh
    (abs_nonneg _) (pow_nonneg hp.1.le D)).trans ?_
  have hl := ha hs
  rw [pow_zero,one_mul,pow_add] at hl
  have hb := hr hs
  rw [pow_add] at hb
  rw [edgeJet,add_mul,mul_add]
  refine add_le_add ?_ ?_
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hb
      (show 0 ≤ R*18 by positivity))
  · have hw : 0 ≤ jetScale j * edgeCost R := by
      have := jetScale_pos j
      unfold edgeCost
      positivity
    exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left hl hw)

end TetrationEnergy.Single.RealFixed
