import TetrationEnergy.Single.Matrix
import TetrationEnergy.SmoothJets

/-! n indexes the order k = n+1. We put the mean of g^(k)/k! into
the degree-k coefficient. The remaining L² density has zero mean. -/
noncomputable section
namespace TetrationEnergy.Single
open Jets MeasureTheory Set Matrix
open scoped RealInnerProductSpace

variable {n : ℕ} {L : ℝ}

def mon (j : ℕ) : H := (mem_unit (show Continuous (fun t : ℝ => t^j) by fun_prop)).toLp _

theorem mon_ae (j : ℕ) : (⇑(mon j)) =ᵐ[μ] (fun t : ℝ => t^j) :=
  (mem_unit (show Continuous (fun t : ℝ => t^j) by fun_prop)).coeFn_toLp

theorem mass_one : ⟪mon 0, mon 0⟫ = (1:ℝ) := by
  rw [L2.inner_def]
  have h : (fun x => ⟪mon 0 x, mon 0 x⟫) =ᵐ[μ] (fun _ => (1:ℝ)) := by
    filter_upwards [mon_ae 0] with t ht
    simp [ht]
  rw [integral_congr_ae h]
  simp [μ]

def center (v : H) := v - ⟪mon 0,v⟫ • mon 0

theorem centered (v : H) : ⟪mon 0,center v⟫ = 0 := by
  rw [center,inner_sub_right, real_inner_smul_right,mass_one,mul_one,sub_self]

def kRow (n : ℕ) (i : Fin (n+1)) : H :=
  ∑ j : Fin (n+1), (((n:ℝ)+1) * (n.choose j.val : ℝ) * (-1:ℝ)^(n-j.val) *
    ((j.val : ℝ)-1)^i.val) • mon (n-j.val)

def rhs (n : ℕ) (L : ℝ) : Vec n :=
  fun i => (if i.val = 0 then L else 0) - (-1:ℝ)^i.val

def perturb (v : H) : Vec n := fun i => ⟪kRow n i,v⟫

def compare (n : ℕ) (L : ℝ) := (system n L)⁻¹ *ᵥ rhs n L
def lead (n : ℕ) (L : ℝ) := compare n L (Fin.last n)
def row (n : ℕ) (L : ℝ) : H :=
  ∑ i : Fin (n+1), ((system n L)⁻¹ (Fin.last n) i) • kRow n i
def direction (n : ℕ) (L : ℝ) := center (row n L)

structure Data (n : ℕ) where
  coeff : Vec n
  tail : H

def Data.Fits (d : Data n) (L : ℝ) : Prop :=
  ⟪mon 0,d.tail⟫ = 0 ∧ system n L *ᵥ d.coeff = rhs n L - perturb d.tail

def Data.density (d : Data n) := d.coeff (Fin.last n) • mon 0 + d.tail
def Data.energy (d : Data n) := ‖d.density‖ ^ 2

def solved (n : ℕ) (L : ℝ) (v : H) : Data n :=
  ⟨(system n L)⁻¹ *ᵥ (rhs n L - perturb v), v⟩

theorem solved_fits (hL : 0 < L) {v : H} (hv : ⟪mon 0,v⟫ = 0) :
    (solved n L v).Fits L := by
  refine ⟨hv,?_⟩
  simp only [solved, mulVec_mulVec, mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp (system_unit n hL)),one_mulVec]

theorem Data.eq_solved {d : Data n} (hd : d.Fits L) (hL : 0 < L) :
    d = solved n L d.tail := by
  unfold solved
  rw [← hd.2, mulVec_mulVec, nonsing_inv_mul _
    ((isUnit_iff_isUnit_det _).mp (system_unit n hL)),one_mulVec]

theorem Data.lead_eq {d : Data n} (hd : d.Fits L) (hL : 0 < L) :
    d.coeff (Fin.last n) = lead n L - ⟪direction n L,d.tail⟫ := by
  have he : ⟪direction n L,d.tail⟫ = ((system n L)⁻¹ *ᵥ perturb d.tail) (Fin.last n) := by
    rw [direction,center,inner_sub_left,real_inner_smul_left,hd.1,mul_zero,sub_zero]
    simp only [row,sum_inner,real_inner_smul_left,mulVec,dotProduct,perturb]
  rw [he]
  conv => lhs; rw [Data.eq_solved hd hL]
  simp only [solved,mulVec_sub,Pi.sub_apply,lead,compare]

theorem Data.energy_eq {d : Data n} (hd : d.Fits L) :
    d.energy = d.coeff (Fin.last n)^2 + ‖d.tail‖^2 := by
  rw [energy,density,norm_add_sq_real,real_inner_smul_left,hd.1,
    norm_smul, mul_pow,Real.norm_eq_abs,sq_abs,← real_inner_self_eq_norm_sq (mon 0),
    mass_one]
  ring


def factor (n : ℕ) (L : ℝ) := lead n L / (1 + ‖direction n L‖^2)
def best (n : ℕ) (L : ℝ) := solved n L (factor n L • direction n L)
def polyData (n : ℕ) (L : ℝ) : Data n := ⟨compare n L,0⟩

theorem poly_fits (n : ℕ) (hL : 0 < L) : (polyData n L).Fits L := by
  have h : (perturb 0 : Vec n) = 0 := by ext; simp [perturb]
  simp [Data.Fits,polyData,compare,h,mulVec_mulVec,mul_nonsing_inv _
    ((isUnit_iff_isUnit_det _).mp (system_unit n hL))]

theorem best_fits (n : ℕ) (hL : 0 < L) : (best n L).Fits L := by
  apply solved_fits hL
  rw [real_inner_smul_right,direction,centered,mul_zero]

theorem best_lead (n : ℕ) (hL : 0 < L) :
    (best n L).coeff (Fin.last n) = factor n L := by
  rw [Data.lead_eq (best_fits n hL) hL]
  change lead n L - ⟪direction n L, factor n L • direction n L⟫ = _
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq]
  have h : 0 < 1 + ‖direction n L‖^2 := by positivity
  unfold factor
  field_simp
  ring

theorem exact_gap (hL : 0 < L) {d : Data n} (hd : d.Fits L) :
    d.energy = (best n L).energy + ‖d.tail - (best n L).tail‖^2 +
      (d.coeff (Fin.last n) - factor n L)^2 := by
  have h : ⟪direction n L, (best n L).tail⟫ = lead n L - factor n L := by
    linarith [Data.lead_eq (best_fits n hL) hL, best_lead n hL]
  have he : ‖(best n L).tail‖^2 = factor n L * (lead n L - factor n L) := by
    rw [← real_inner_self_eq_norm_sq, ← h]
    exact real_inner_smul_left (direction n L) (best n L).tail (factor n L)
  have hcross : ⟪d.tail,(best n L).tail⟫ =
      factor n L * ⟪direction n L,d.tail⟫ := by
    rw [real_inner_comm]
    exact real_inner_smul_left _ _ _
  rw [Data.energy_eq hd, Data.energy_eq (best_fits n hL), best_lead n hL,
    norm_sub_sq_real, hcross, he, Data.lead_eq hd hL]
  ring

theorem minimum_le (hL : 0 < L) {d : Data n} (hd : d.Fits L) :
    (best n L).energy ≤ d.energy := by
  rw [exact_gap hL hd]
  exact le_trans (le_add_of_nonneg_right (sq_nonneg _)) (le_add_of_nonneg_right (sq_nonneg _))

theorem unique_minimum (n : ℕ) (hL : 0 < L) :
    ∃! d : Data n, d.Fits L ∧ ∀ u : Data n, u.Fits L → d.energy ≤ u.energy := by
  refine ⟨best n L,⟨best_fits n hL, fun _ hu => minimum_le hL hu⟩,?_⟩
  rintro d ⟨hd,hm⟩
  have h := hm _ (best_fits n hL)
  rw [exact_gap hL hd] at h
  have he : ‖d.tail - (best n L).tail‖^2 = 0 := by
    linarith [sq_nonneg (d.coeff (Fin.last n) - factor n L), sq_nonneg ‖d.tail - (best n L).tail‖]
  have ht := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp he))
  exact (Data.eq_solved hd hL).trans (congrArg (solved n L) ht)

theorem competitor_bound (n : ℕ) (hL : 0 < L) :
    ‖(best n L).density‖ ≤ |lead n L| := by
  have he := minimum_le hL (poly_fits n hL)
  rw [Data.energy_eq (poly_fits n hL)] at he
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_abs]
  simpa [polyData,lead,Data.energy] using he

def powers (n : ℕ) := Submodule.span ℝ (mon '' Iic n)

theorem mon_mem {j : ℕ} (hj : j ≤ n) : mon j ∈ powers n :=
  Submodule.subset_span ⟨j,hj,rfl⟩

theorem best_polynomial (n : ℕ) (L : ℝ) : (best n L).density ∈ powers n := by
  have h0 := mon_mem (Nat.zero_le n)
  apply (powers n).add_mem ((powers n).smul_mem _ h0)
  change factor n L • direction n L ∈ powers n
  apply (powers n).smul_mem
  apply (powers n).sub_mem _ ((powers n).smul_mem _ h0)
  unfold row
  apply Submodule.sum_mem
  intro i _
  apply Submodule.smul_mem
  unfold kRow
  apply Submodule.sum_mem
  intro j _
  exact (powers n).smul_mem _ (mon_mem (Nat.sub_le _ _))

end TetrationEnergy.Single
