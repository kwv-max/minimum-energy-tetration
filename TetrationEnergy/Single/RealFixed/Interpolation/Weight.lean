import TetrationEnergy.Single.RealFixed.Interpolation.Tail

/-! An interpolation weight valid at both endpoints, with no logarithms at zero. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x b v : ℝ} (p : Param L)

def correctedWeight (b v : ℝ) := exp (v/2)*b/(1-b+exp (v/2)*b)

@[simp] theorem correctedWeight_zero (v : ℝ) : correctedWeight 0 v = 0 := by
  simp [correctedWeight]

@[simp] theorem correctedWeight_one (v : ℝ) : correctedWeight 1 v = 1 := by
  simp [correctedWeight,(exp_pos _).ne']

theorem correctedWeight_mem (hb : b ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    correctedWeight b v ∈ Ioo (0:ℝ) 1 := by
  have hp := mul_pos (exp_pos (v/2)) hb.1
  have hd := add_pos (sub_pos.mpr hb.2) hp
  exact ⟨div_pos hp hd,(div_lt_one hd).mpr (lt_add_of_pos_left _ (sub_pos.mpr hb.2))⟩

theorem phase_correctedWeight (hb : b ∈ Ioo (0:ℝ) 1) (v : ℝ) :
    phaseWeight (correctedWeight b v) = phaseWeight b + v/2 := by
  have hp := mul_pos (exp_pos (v/2)) hb.1
  have hd := add_pos (sub_pos.mpr hb.2) hp
  have hv : 1-correctedWeight b v = (1-b)/(1-b+exp (v/2)*b) := by
    rw [correctedWeight,eq_div_iff hd.ne',sub_mul,div_mul_cancel₀ _ hd.ne']
    ring
  rw [phaseWeight,hv,correctedWeight,log_div hp.ne' hd.ne',log_div (sub_pos.mpr hb.2).ne' hd.ne',
    log_mul (exp_pos _).ne' hb.1.ne',log_exp,phaseWeight]
  ring

def corrected (L μ : ℝ) (n : ℕ) (x : ℝ) :=
  (fun z : ℝ => log z/L)^[n]
    (node L n + correctedWeight (piece μ x) (remaining L μ n) * (node L (n+1)-node L n))

theorem Param.corrected_match (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    ∃ y ∈ Ioo (0:ℝ) 1, corrected L p.t n x = p.tower y ∧
      p.logOdds n y = phaseWeight (piece p.t x) + remaining L p.t n/2 := by
  have hc : ContinuousOn (piece p.t) (Icc (0:ℝ) 1) :=
    fun t _ => (p.piece_deriv t).continuousAt.continuousWithinAt
  have hu := correctedWeight_mem (p.piece_mem hx) (remaining L p.t n)
  obtain ⟨u,_,he⟩ := intermediate_value_Icc zero_le_one hc
    (by rw [piece_zero,p.piece_one]; exact Ioo_subset_Icc_self hu)
  have hv : u ∈ Ioo (0:ℝ) 1 := by
    rw [← he] at hu
    exact ⟨p.piece_strict.lt_iff_lt.mp ((piece_zero p.t).trans_lt hu.1),
      p.piece_strict.lt_iff_lt.mp (hu.2.trans_eq p.piece_one.symm)⟩
  obtain ⟨y,hy,hh,hf⟩ := p.match_sample hv n
  refine ⟨y,hy,?_,?_⟩
  · rw [pullback,he] at hh
    exact hh
  · rw [p.phase_fraction hy,hf,he,phase_correctedWeight (p.piece_mem hx)]

end TetrationEnergy.Single.RealFixed
