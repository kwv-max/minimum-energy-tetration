import TetrationEnergy.Single.Certificates.CertTableTwo

/-! Rational witnesses for the bounded part of the residual. Each group
checks a short consecutive run of tiles by kernel reduction. Grouping
bounds the live expression graph without changing the statement. -/

set_option autoImplicit false
namespace TetrationEnergy.Single.Fixed.Cert
open Real
open Complex (I)

set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 4096

private def tE0 : List Tile :=
  [⟨10,137,1439,489,162⟩, ⟨10,129,1440,489,154⟩, ⟨10,131,1419,489,155⟩]

private theorem tE0_ok : Checked paramsE dataE 0 tE0 := by
  constructor
  decide +kernel

private def tE3 : List Tile :=
  [⟨9,124,1393,603,152⟩, ⟨9,111,1327,603,138⟩, ⟨9,121,1302,603,148⟩,
   ⟨9,130,1255,603,156⟩]

private theorem tE3_ok : Checked paramsE dataE 3 tE3 := by
  constructor
  decide +kernel

private def tE7 : List Tile :=
  [⟨8,130,1183,763,161⟩, ⟨9,113,1122,603,137⟩, ⟨8,154,975,763,182⟩,
   ⟨8,117,1027,692,144⟩]

private theorem tE7_ok : Checked paramsE dataE 7 tE7 := by
  constructor
  decide +kernel

private def tE11 : List Tile :=
  [⟨8,117,914,597,141⟩, ⟨7,199,895,672,227⟩, ⟨7,199,758,579,223⟩,
   ⟨7,100,767,500,123⟩]

private theorem tE11_ok : Checked paramsE dataE 11 tE11 := by
  constructor
  decide +kernel

private def tE15 : List Tile :=
  [⟨7,134,455,431,150⟩, ⟨6,127,540,505,149⟩, ⟨6,128,571,436,149⟩,
   ⟨6,232,528,376,251⟩, ⟨5,277,314,466,297⟩]

private theorem tE15_ok : Checked paramsE dataE 15 tE15 := by
  constructor
  decide +kernel

private def tE20 : List Tile :=
  [⟨5,279,149,402,293⟩, ⟨5,265,257,347,281⟩, ⟨5,216,295,299,231⟩,
   ⟨5,149,296,258,163⟩, ⟨5,79,284,222,92⟩, ⟨5,49,247,192,60⟩]

private theorem tE20_ok : Checked paramsE dataE 20 tE20 := by
  constructor
  decide +kernel

private def tE26 : List Tile :=
  [⟨4,89,198,258,104⟩, ⟨4,117,147,222,129⟩, ⟨4,135,102,192,145⟩,
   ⟨4,145,64,165,153⟩, ⟨3,147,35,253,159⟩, ⟨3,147,26,218,158⟩,
   ⟨3,145,37,188,155⟩, ⟨3,140,43,162,149⟩, ⟨3,132,47,140,140⟩]

private theorem tE26_ok : Checked paramsE dataE 26 tE26 := by
  constructor
  decide +kernel

private def tE35 : List Tile :=
  [⟨3,123,49,121,131⟩, ⟨3,113,49,104,120⟩, ⟨3,103,49,90,109⟩,
   ⟨3,93,47,78,99⟩, ⟨3,84,45,67,89⟩, ⟨2,75,43,129,86⟩,
   ⟨2,66,40,112,76⟩, ⟨2,59,37,96,68⟩, ⟨2,52,34,83,60⟩,
   ⟨2,46,31,72,53⟩, ⟨2,41,29,62,47⟩]

private theorem tE35_ok : Checked paramsE dataE 35 tE35 := by
  constructor
  decide +kernel

private def tE46 : List Tile :=
  [⟨2,36,27,53,41⟩, ⟨2,32,24,46,37⟩, ⟨2,28,22,40,32⟩,
   ⟨2,25,21,34,29⟩, ⟨2,22,19,30,26⟩, ⟨2,19,18,26,22⟩,
   ⟨2,17,17,22,20⟩, ⟨2,15,16,19,18⟩, ⟨2,14,15,17,16⟩,
   ⟨2,12,14,14,14⟩, ⟨1,11,13,48,19⟩, ⟨1,10,12,42,17⟩]

private theorem tE46_ok : Checked paramsE dataE 46 tE46 := by
  constructor
  decide +kernel

private def tE58 : List Tile :=
  [⟨1,9,12,36,15⟩, ⟨1,8,11,31,14⟩, ⟨1,8,11,27,13⟩,
   ⟨1,7,11,23,12⟩, ⟨1,6,10,20,10⟩, ⟨1,6,10,17,10⟩]

private theorem tE58_ok : Checked paramsE dataE 58 tE58 := by
  constructor
  decide +kernel

def tilesE : List Tile :=
  tE0 ++
  tE3 ++
  tE7 ++
  tE11 ++
  tE15 ++
  tE20 ++
  tE26 ++
  tE35 ++
  tE46 ++
  tE58

theorem tilesE_checked : checkList paramsE dataE 0 tilesE = true := by
    have h := Checked.concat tE0_ok tE3_ok
    have h := Checked.concat h tE7_ok
    have h := Checked.concat h tE11_ok
    have h := Checked.concat h tE15_ok
    have h := Checked.concat h tE20_ok
    have h := Checked.concat h tE26_ok
    have h := Checked.concat h tE35_ok
    have h := Checked.concat h tE46_ok
    have h := Checked.concat h tE58_ok
    exact (show Checked paramsE dataE 0 tilesE from h).ok

theorem tilesE_shape : tilesE.length = 64 ∧ costs tilesE = 7114 := by
  decide +kernel

end TetrationEnergy.Single.Fixed.Cert

