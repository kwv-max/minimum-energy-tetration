import TetrationEnergy.Single.Certificates.CertMesh

/-! Translation of the integer tests to inequalities on a tile. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real Set
open Complex (I)

noncomputable section

def micro (n : ℕ) : ℝ := (n:ℝ)/1000000

private theorem micro_norm {v : CBox} {z : ℂ} {n : ℕ} (h : v.Holds z)
    (h' : v.magSq ≤ (n*100000000:ℤ)^2) : ‖z‖ ≤ micro n := by
  apply le_of_mul_le_mul_right _ Npos'
  have hp : 0 ≤ micro n * N := mul_nonneg (by unfold micro; positivity) Npos'.le
  apply le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hp
  have he : (v.magSq : ℝ) ≤ (n*100000000:ℝ)^2 := by exact_mod_cast h'
  refine (h.magSq.trans he).trans_eq ?_
  unfold micro
  norm_num [N]
  ring

private theorem weight_mesh (k : ℕ) :
    weight ((k:ℝ)/4) * (29:ℝ)^k ≤ 4*(25:ℝ)^k := by
  have he : 29/25 ≤ exp 0.15 := exp_lower (by norm_num) (by norm_num)
    (by norm_num [ePoly])
  have ht := pow_le_pow_left₀ (by norm_num) he k
  rw [← exp_nat_mul,div_pow,div_le_iff₀ (by positivity)] at ht
  apply (mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) _) (by positivity : 0 ≤ (29:ℝ)^k)).trans
  rw [show -0.60*((k:ℝ)/4) = -((k:ℝ)*0.15) by ring,exp_neg, mul_assoc,
    inv_mul_eq_div,mul_div_assoc',div_le_iff₀ (by positivity)]
  linarith only [ht]

namespace Tile

def time (b : Tile) (k i : ℕ) : ℝ := (↑(k*b.steps+i):ℝ)/b.denom

structure Safe (b : Tile) (k : ℕ) : Prop where
  pos : 0 < b.steps
  slope : micro b.slope + micro b.rise < 0.002
  total : micro b.value + (micro b.slope + micro b.rise)*(1/b.denom)/2 ≤ micro b.cost
  cap : micro b.cost < 0.0005
  rise : (6.25*weight ((k:ℝ)/4))*(1/b.denom)^2/8 ≤ micro b.rise

variable {k i : ℕ} {b : Tile}

theorem denom_pos (hp : 0 < b.steps) : 0 < b.denom := Nat.mul_pos (by decide) hp

theorem safe (h : b.budget k = true) : b.Safe k := by
  simp only [budget,decide_eq_true_eq] at h
  obtain ⟨hp,hd,hu,hz,hc⟩ := h
  have hn : (0:ℝ) < b.denom := by exact_mod_cast denom_pos hp
  refine ⟨hp,?_,?_,?_,?_⟩
  · have he : (b.slope:ℝ)+b.rise < 2000 := by exact_mod_cast hd
    unfold micro
    linarith only [he]
  · have he : (2:ℝ)*b.denom*b.value+(b.slope+b.rise:ℝ) ≤ 2*b.denom*b.cost := by
      exact_mod_cast hu
    unfold micro
    field_simp
    linarith only [he]
  · have he : (b.cost:ℝ) < 500 := by exact_mod_cast hz
    unfold micro
    linarith only [he]
  · have he : 6250000*weight ((k:ℝ)/4) ≤ (8:ℝ)*b.denom^2*b.rise := by
      rcases hc with hc|hc
      · have ha : 6250000 ≤ (8:ℝ)*b.denom^2*b.rise := by exact_mod_cast hc
        linarith only [ha,weight_le ((k:ℝ)/4)]
      have ha : (25000000:ℝ)*25^k ≤ 8*(b.denom:ℝ)^2*b.rise*29^k := by exact_mod_cast hc
      apply le_of_mul_le_mul_right _ (by positivity : 0 < (29:ℝ)^k)
      linarith only [ha,weight_mesh k]
    unfold micro
    field_simp
    linarith only [he]

theorem start (hp : 0 < b.steps) (k : ℕ) : b.time k 0 = (k:ℝ)/4 := by
  have hu : (0:ℝ) < b.steps := by exact_mod_cast hp
  simp only [time,Nat.add_zero,Nat.cast_mul,denom,Nat.cast_ofNat]
  field_simp

theorem finish (hp : 0 < b.steps) (k : ℕ) :
    b.time k b.steps = ((k:ℝ)+1)/4 := by
  have hu : (0:ℝ) < b.steps := by exact_mod_cast hp
  simp only [time,Nat.cast_add,Nat.cast_mul,denom,Nat.cast_ofNat]
  field_simp

theorem width (b : Tile) (k i : ℕ) : b.time k (i+1) - b.time k i = 1/b.denom := by
  simp only [time,Nat.cast_add,Nat.cast_one]
  ring

theorem mono (b : Tile) (k : ℕ) : Monotone (b.time k) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hij _) (by positivity)

theorem rows_node {m : Params} {l : Pairs} {n : ℕ}
    (h : rows m l k b n = true) (hi : i ≤ n) : node m l k b i = true := by
  induction n with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact h
  | succ n ih =>
    rw [rows,Bool.and_eq_true] at h
    rcases hi.eq_or_lt with rfl | hi
    · exact h.1
    exact ih h.2 (Nat.le_of_lt_succ hi)

theorem node_ok {L : ℝ} {m : Params} {l : Pairs}
    (h : Certificate L) (hm : m.Valid L l) (hp : 0 < b.steps) (hk : k < 64)
    (hi : i ≤ b.steps) (hh : node m l k b i = true) :
    ‖E L l (b.time k i)‖ ≤ micro b.value ∧ ‖deriv (E L l) (b.time k i)‖ ≤ micro b.slope := by
  have ht : (b.center k i).Holds (b.time k i) := by
    unfold center time
    simpa using RBox.rat_ok (↑(k*b.steps+i)) (denom_pos hp)
  have hx : b.time k i ∈ Icc (0:ℝ) 16 := by
    refine ⟨by unfold time; positivity, (b.mono k hi).trans ?_⟩
    rw [finish hp]
    have hc' : (k:ℝ)+1 ≤ 64 := by exact_mod_cast (Nat.succ_le_iff.mpr hk)
    linarith only [hc']
  obtain ⟨hu,hd⟩ := point_ok h hm ht hx
  rw [node,decide_eq_true_eq] at hh
  exact ⟨micro_norm hu hh.1,micro_norm hd hh.2⟩

end Tile

end

end TetrationEnergy.Single.Fixed.Cert

