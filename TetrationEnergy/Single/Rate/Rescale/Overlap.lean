import TetrationEnergy.Single.Rate.Rescale.WeightWindow

/-! The closure of the physical overlap lies in a strictly smaller
tube. The resulting geometric factor absorbs the linear factor of
the remainder estimate and leaves exponential decay in the order. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real Metric

variable {L κ T d u δ ν : ℝ} {X U W S : ℂ → ℂ} {D : ℝ → ℝ}

theorem compact_of_tube {K : Set ℂ} (hm : closure K ⊆ tube κ) :
    IsCompact (closure K) := by
  apply (isCompact_closedBall (0:ℂ) κ).of_isClosed_subset isClosed_closure
  intro z hz
  exact mem_closedBall_zero_iff.mpr ((le_max_left _ _).trans (le_of_lt (hm hz)))

theorem smaller_tube {K : Set ℂ} (hκ : 1 < κ) (hm : closure K ⊆ tube κ) :
    ∃ R ∈ Ico (1:ℝ) κ, ∀ z ∈ K, max ‖z‖ ‖z-1‖ ≤ R := by
  rcases K.eq_empty_or_nonempty with hK|hK
  · exact ⟨1,⟨le_rfl,hκ⟩,fun _ hz => by simp [hK] at hz⟩
  have hc : Continuous (fun z : ℂ => max ‖z‖ ‖z-1‖) := by fun_prop
  obtain ⟨z,hz,he⟩ := (compact_of_tube hm).exists_isMaxOn hK.closure hc.continuousOn
  exact ⟨max 1 (max ‖z‖ ‖z-1‖),⟨le_max_left _ _,max_lt hκ (hm hz)⟩,
    fun _ hw => (he (subset_closure hw)).trans (le_max_right _ _)⟩

theorem geometric_decay {q : ℝ} (hq : q ∈ Ioo (0:ℝ) 1) :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ n : ℕ,
      ((n:ℝ)+1) * q^n ≤ C * exp (-a*((n:ℝ)+1)) := by
  let a := -log q / 2
  have ha : 0 < a := half_pos (neg_pos.mpr (log_neg hq.1 hq.2))
  refine ⟨exp (2*a)/a,a,div_pos (exp_pos _) ha,ha,fun n => ?_⟩
  have hb : (n:ℝ)+1 ≤ exp (a*((n:ℝ)+1))/a := by
    rw [le_div_iff₀ ha]
    linarith only [add_one_le_exp (a*((n:ℝ)+1))]
  apply (mul_le_mul_of_nonneg_right hb (pow_nonneg hq.1.le n)).trans_eq
  have he : q^n = exp ((n:ℝ)*log q) := by rw [exp_nat_mul,exp_log hq.1]
  rw [he,div_mul_eq_mul_div,div_mul_eq_mul_div (exp (2*a)),← exp_add,← exp_add]
  unfold a
  congr 2
  ring

namespace Escape
variable (e : Escape L κ T ν X S) (h : Atlas L κ T d u δ X U W D)
include h

theorem overlap_bound :
    ∃ C a : ℝ, 0 < C ∧ 0 < a ∧ ∀ i, ∀ z ∈ X '' disk ∩ (image L X) '' disk,
      ‖(e.data i).B z - (e.data i).A z‖ ≤
        C * decay ν (e.order i) * exp (-a*((e.order i:ℝ)+1)) := by
  obtain ⟨R,hR,hr⟩ := smaller_tube h.radius h.margin
  have hκ := zero_lt_one.trans h.radius
  have hq : R/κ ∈ Ioo (0:ℝ) 1 :=
    ⟨div_pos (zero_lt_one.trans_le hR.1) hκ,(div_lt_one hκ).mpr hR.2⟩
  obtain ⟨B,a,hB,ha,hb⟩ := geometric_decay hq
  obtain ⟨C,hC,hc⟩ := e.bounds
  refine ⟨B*C,a,mul_pos hB hC,ha,fun i z hz => ?_⟩
  have ht : 1 * (κ^(e.order i) * ‖(e.data i).tail‖) ≤ C * decay ν (e.order i) := by
    rw [one_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ h.radius.le (Nat.le_succ _))
      (norm_nonneg _)).trans (hc i).2
  have he := scaled_rem_bound (e.data i) hκ zero_le_one ht (hr z hz)
  rw [Complex.ofReal_one,one_mul,one_mul] at he
  apply he.trans
  have hd : 0 ≤ C * decay ν (e.order i) := by unfold decay; positivity
  exact (mul_le_mul_of_nonneg_right (hb _) hd).trans_eq (by ring)

theorem overlap_small :
    TendstoUniformlyOn (fun i z => (e.c i:ℂ) * ((e.data i).B z - (e.data i).A z))
      0 atTop (X '' disk ∩ (image L X) '' disk) := by
  have ht := rem_plane_limit h.radius e.grows e.positive (e.tail_bound h.radius)
  have hu := (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact
    (compact_of_tube h.margin)).mp (ht.mono h.margin)
  simpa only [mul_sub] using hu.mono subset_closure

end Escape
end TetrationEnergy.Single.Rate
