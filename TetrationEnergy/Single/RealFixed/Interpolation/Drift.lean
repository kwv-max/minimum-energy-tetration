import TetrationEnergy.Single.RealFixed.Interpolation.Span

/-! Log odds after subtracting the first-order drift. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.RealFixed
open Real Set Filter Topology Welding Recover


variable {L x : ℝ} (p : Param L)

def phaseWeight (s : ℝ) := log s - log (1-s)

theorem phase_ratio {a b c : ℝ} (h : b ∈ Ioo a c) :
    phaseWeight ((b-a)/(c-a)) = odds a b c := by
  have hd := sub_pos.mpr (h.1.trans h.2)
  rw [phaseWeight,show 1-(b-a)/(c-a)=(c-b)/(c-a) by
    field_simp; ring,
    log_div (sub_pos.mpr h.1).ne' hd.ne',log_div (sub_pos.mpr h.2).ne' hd.ne',odds]
  ring

theorem Param.phase_fraction (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    p.logOdds n x = phaseWeight (fractionAt p.tower x n) := by
  rw [logOdds,← phase_ratio (p.offset_mem hx n),p.sample,p.sample,Nat.cast_add_one]
  rfl

theorem Param.rem_limit : Tendsto (remaining L p.t) atTop (𝓝 0) := by
  have h := p.real_tower.2.2.comp (tendsto_natCast_atTop_atTop (R:=ℝ))
  have ht := (h.const_mul L).const_sub p.t
  rw [p.fixed,sub_self] at ht
  exact ht.congr (fun n => by simp [remaining,p.sample])

def Param.drift (x : ℝ) (n : ℕ) := p.logOdds n x - remaining L p.t n/2

theorem Param.drift_limit (hx : x ∈ Ioo (0:ℝ) 1) :
    Tendsto (p.drift x) atTop (𝓝 (phaseWeight (piece p.t x))) := by
  have ht := p.fraction_limit p.real_tower.1 p.lower_chords hx
  have hb := p.piece_mem hx
  have hu := (ht.log hb.1.ne').sub ((ht.const_sub 1).log (sub_pos.mpr hb.2).ne')
  have hr := hu.sub (p.rem_limit.div_const 2)
  rw [zero_div,sub_zero] at hr
  exact hr.congr (fun n => by rw [drift,p.phase_fraction hx]; rfl)

theorem Param.drift_step (hx : x ∈ Ioo (0:ℝ) 1) (n : ℕ) :
    |p.drift x (n+1)-p.drift x n| ≤ (spanAt L n)^2/24 := by
  obtain ⟨ha,hb⟩ := p.offset_mem hx n
  have hstep := odds_step p.Lpos ha hb
  rw [← node_succ,← node_succ,← p.translate hx] at hstep
  rw [drift,drift,logOdds,logOdds,hstep,remaining_step L p.t n,spanAt]
  have h₁ := mul_pos p.Lpos (sub_pos.mpr ha)
  have h₂ := mul_pos p.Lpos (sub_pos.mpr hb)
  have h₃ := (bend_range (p.span_pos n)).2
  unfold spanAt at h₃
  have hu := (bend_mono h₁ (mul_le_mul_of_nonneg_left
      (sub_le_sub_right hb.le _) p.Lpos.le)).trans h₃
  have hv := (bend_mono h₂ (mul_le_mul_of_nonneg_left
      (sub_le_sub_left ha.le _) p.Lpos.le)).trans h₃
  rw [abs_le]
  constructor <;> linarith only [hu,hv,(bend_range h₁).1,(bend_range h₂).1]

end TetrationEnergy.Single.RealFixed
