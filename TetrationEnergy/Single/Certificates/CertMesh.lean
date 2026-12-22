import TetrationEnergy.Single.Certificates.CertInterpolation

/-! A tile covers one quarter unit of the real line. It is divided into
equal steps. All five fields are natural numbers. The final four quantities
are expressed in millionths to make the integral budget an integer sum. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

open Set

structure Tile where
  steps : ℕ
  value : ℕ
  slope : ℕ
  rise : ℕ
  cost : ℕ

namespace Tile

def denom (b : Tile) : ℕ := 4*b.steps

def center (b : Tile) (k i : ℕ) : RBox := RBox.rat (↑(k*b.steps+i)) b.denom

def node (m : Params) (l : Pairs) (k : ℕ) (b : Tile) (i : ℕ) : Bool :=
  let z := point m l (b.center k i)
  decide (z.val.magSq ≤ (b.value*100000000:ℤ)^2 ∧
    z.der.magSq ≤ (b.slope*100000000:ℤ)^2)

def budget (k : ℕ) (b : Tile) : Bool :=
  let r := 8*b.denom^2*b.rise
  decide (0 < b.steps ∧ b.slope+b.rise < 2000 ∧
    2*b.denom*b.value+(b.slope+b.rise) ≤ 2*b.denom*b.cost ∧ b.cost < 500 ∧
    (6250000 ≤ r ∨ 25000000*25^k ≤ r*29^k))

def rows (m : Params) (l : Pairs) (k : ℕ) (b : Tile) : ℕ → Bool
  | 0 => node m l k b 0
  | i+1 => node m l k b (i+1) && rows m l k b i

def check (m : Params) (l : Pairs) (k : ℕ) (b : Tile) : Bool :=
  b.budget k && rows m l k b b.steps

end Tile

def checkList (m : Params) (l : Pairs) : ℕ → List Tile → Bool
  | _,[] => true
  | k,b::bs => b.check m l k && checkList m l (k+1) bs

def costs : List Tile → ℕ
  | [] => 0
  | b::bs => b.cost+costs bs

theorem check_append {m : Params} {l : Pairs} {k : ℕ} {a b : List Tile}
    (ha : checkList m l k a = true) (hb : checkList m l (k+a.length) b = true) :
    checkList m l k (a++b) = true := by
  induction a generalizing k with
  | nil => simpa using hb
  | cons v a ih =>
    rw [checkList,Bool.and_eq_true] at ha
    rw [List.cons_append,checkList,Bool.and_eq_true]
    refine ⟨ha.1,ih ha.2 ?_⟩
    rw [List.length_cons,← Nat.add_assoc,add_right_comm] at hb
    exact hb

end TetrationEnergy.Single.Fixed.Cert

