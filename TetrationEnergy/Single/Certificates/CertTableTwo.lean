import TetrationEnergy.Single.Certificates.CertMesh

/-! Rational witnesses for the bounded part of the residual. Each group
checks a short consecutive run of tiles by kernel reduction. Grouping
bounds the live expression graph without changing the statement. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

structure Checked (m : Params) (l : Pairs) (k : ℕ) (bs : List Tile) : Prop where
  ok : checkList m l k bs = true

theorem Checked.concat {m : Params} {l : Pairs} {k : ℕ} {a b : List Tile}
    (ha : Checked m l k a) (hb : Checked m l (k+a.length) b) :
    Checked m l k (a++b) :=
  ⟨check_append ha.ok hb.ok⟩

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private def tTwo0 : List Tile :=
  [⟨7,76,769,997,108⟩, ⟨7,71,770,997,103⟩, ⟨7,75,756,997,107⟩,
   ⟨7,75,740,997,107⟩, ⟨7,57,740,997,89⟩]

private theorem tTwo0_ok : Checked paramsTwo dataTwo 0 tTwo0 := by
  constructor
  decide +kernel

private def tTwo5 : List Tile :=
  [⟨7,77,697,997,108⟩, ⟨7,71,666,997,101⟩, ⟨6,81,622,1357,123⟩,
   ⟨6,48,590,1357,89⟩, ⟨6,92,590,1357,133⟩]

private theorem tTwo5_ok : Checked paramsTwo dataTwo 5 tTwo5 := by
  constructor
  decide +kernel

private def tTwo10 : List Tile :=
  [⟨6,81,536,1230,118⟩, ⟨5,53,445,1527,103⟩, ⟨5,103,476,1317,148⟩,
   ⟨5,112,308,1135,149⟩, ⟨4,87,397,1529,148⟩, ⟨4,69,360,1318,122⟩,
   ⟨4,70,206,1136,112⟩]

private theorem tTwo10_ok : Checked paramsTwo dataTwo 10 tTwo10 := by
  constructor
  decide +kernel

private def tTwo17 : List Tile :=
  [⟨4,49,297,980,89⟩, ⟨3,92,297,1501,167⟩, ⟨3,136,242,1294,200⟩,
   ⟨3,150,123,1116,202⟩, ⟨3,150,96,962,195⟩, ⟨3,138,141,829,179⟩,
   ⟨3,110,155,715,147⟩, ⟨3,74,155,616,107⟩, ⟨2,39,147,1195,123⟩,
   ⟨2,28,128,1030,101⟩]

private theorem tTwo17_ok : Checked paramsTwo dataTwo 17 tTwo17 := by
  constructor
  decide +kernel

private def tTwo27 : List Tile :=
  [⟨2,49,103,888,111⟩, ⟨2,63,79,766,116⟩, ⟨2,72,56,660,117⟩,
   ⟨2,78,37,569,116⟩, ⟨2,79,22,491,112⟩, ⟨2,79,16,423,107⟩,
   ⟨2,78,22,365,103⟩, ⟨2,76,26,315,98⟩, ⟨2,72,28,271,91⟩,
   ⟨2,67,29,234,84⟩, ⟨2,62,29,202,77⟩, ⟨2,57,29,174,70⟩]

private theorem tTwo27_ok : Checked paramsTwo dataTwo 27 tTwo27 := by
  constructor
  decide +kernel

private def tTwo39 : List Tile :=
  [⟨2,52,29,150,64⟩, ⟨2,47,28,129,57⟩, ⟨1,43,26,445,102⟩,
   ⟨1,38,25,384,90⟩, ⟨1,34,24,331,79⟩, ⟨1,31,22,285,70⟩,
   ⟨1,28,21,246,62⟩, ⟨1,25,20,212,54⟩, ⟨1,22,18,183,48⟩,
   ⟨1,20,17,158,42⟩, ⟨1,18,16,136,37⟩, ⟨1,16,15,117,33⟩]

private theorem tTwo39_ok : Checked paramsTwo dataTwo 39 tTwo39 := by
  constructor
  decide +kernel

private def tTwo51 : List Tile :=
  [⟨1,14,14,101,29⟩, ⟨1,13,14,87,26⟩, ⟨1,12,13,75,23⟩,
   ⟨1,11,13,65,21⟩, ⟨1,10,12,56,19⟩, ⟨1,9,12,48,17⟩,
   ⟨1,8,11,42,15⟩, ⟨1,7,11,36,13⟩, ⟨1,7,10,31,13⟩,
   ⟨1,6,10,27,11⟩, ⟨1,6,10,23,11⟩, ⟨1,6,10,20,10⟩]

private theorem tTwo51_ok : Checked paramsTwo dataTwo 51 tTwo51 := by
  constructor
  decide +kernel

private def tTwo63 : List Tile :=
  [⟨1,5,10,17,9⟩]

private theorem tTwo63_ok : Checked paramsTwo dataTwo 63 tTwo63 := by
  constructor
  decide +kernel

def tilesTwo : List Tile :=
  tTwo0 ++
  tTwo5 ++
  tTwo10 ++
  tTwo17 ++
  tTwo27 ++
  tTwo39 ++
  tTwo51 ++
  tTwo63

theorem tilesTwo_checked : checkList paramsTwo dataTwo 0 tilesTwo = true := by
    have h := Checked.concat tTwo0_ok tTwo5_ok
    have h := Checked.concat h tTwo10_ok
    have h := Checked.concat h tTwo17_ok
    have h := Checked.concat h tTwo27_ok
    have h := Checked.concat h tTwo39_ok
    have h := Checked.concat h tTwo51_ok
    have h := Checked.concat h tTwo63_ok
    exact (show Checked paramsTwo dataTwo 0 tilesTwo from h).ok

theorem tilesTwo_shape : tilesTwo.length = 64 ∧ costs tilesTwo = 5635 := by
  decide +kernel

end TetrationEnergy.Single.Fixed.Cert

