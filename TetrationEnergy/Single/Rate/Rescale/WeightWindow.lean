import TetrationEnergy.Single.Rate.Rescale.WeightBase
import TetrationEnergy.Single.Rate.Estimates.CompactRemainder

/-! The weight is positive on every compact subset of the disk. It cancels
the square-root singularity in the Hardy evaluation bound exactly. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric Real
open scoped ComplexConjugate

variable {T p B : ℝ} {w : ℂ} {F : ℂ → ℂ}

@[fun_prop] theorem depth_continuous : Continuous depth := by
  unfold depth
  fun_prop

theorem depth_pos (hw : w ∈ disk) : 0 < depth w :=
  sub_pos.mpr (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.mp hw) (by decide))

theorem depth_le_one (w : ℂ) : depth w ≤ 1 := sub_le_self _ (sq_nonneg _)

theorem depth_le_gap (w : ℂ) : depth w ≤ 2 * (1 - ‖w‖) := by
  unfold depth
  nlinarith only [sq_nonneg (1 - ‖w‖)]

@[simp] theorem depth_conj (w : ℂ) : depth (conj w) = depth w := by simp [depth]

@[simp] theorem window_conj (T p : ℝ) (w : ℂ) : window T p (conj w) = window T p w := by
  have he : diskFactor T (conj w) = conj (diskFactor T w) := by
    simp only [diskFactor, map_mul, map_sub, conj_circleMap_zero, neg_neg, mul_comm]
  simp [window, he]

theorem window_pos (T p : ℝ) (hw : w ∈ disk) : 0 < window T p w :=
  mul_pos (Real.rpow_pos_of_pos (depth_pos hw) _)
    (Real.sqrt_pos.2 (div_pos (depth_pos hw) (diskFactor_pos (not_corner_of_mem_ball T hw))))

theorem window_continuous (T p : ℝ) : ContinuousOn (window T p) disk := by
  intro w hw
  have hn := diskFactor_pos (not_corner_of_mem_ball T hw)
  exact ((depth_continuous.continuousAt.rpow_const (Or.inl (depth_pos hw).ne')).mul
    (depth_continuous.continuousAt.div (diskFactor_cont T).norm.continuousAt
      hn.ne').sqrt).continuousWithinAt

/-- Away from the corners this is ordinary continuity of the formula. -/
theorem window_zero (hp : 1 < p) (hw : w ∈ away T) (hn : w ∉ disk) :
    Tendsto (window T p) (𝓝 w) (𝓝 0) := by
  have hr : ‖w‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp hw.1)
    (le_of_not_gt (mt mem_ball_zero_iff.mpr hn))
  have hc : ContinuousAt (window T p) w :=
    (depth_continuous.continuousAt.rpow_const (Or.inr (zero_le_one.trans hp.le))).mul
      (depth_continuous.continuousAt.div (diskFactor_cont T).norm.continuousAt
        (diskFactor_pos hw.2).ne').sqrt
  have he : window T p w = 0 := by simp [window, depth, hr]
  exact he ▸ hc.tendsto

theorem window_mul_sqrt (T p : ℝ) (hw : w ∈ disk) :
    window T p w * √(‖diskFactor T w‖ / depth w) = (depth w)^p := by
  have h₁ := depth_pos hw
  have h₂ := diskFactor_pos (not_corner_of_mem_ball T hw)
  rw [window, mul_assoc, ← Real.sqrt_mul (div_nonneg h₁.le h₂.le),
    div_mul_div_cancel₀ h₂.ne', div_self h₁.ne', Real.sqrt_one, mul_one]

theorem window_growth (h : DiskGrowth T B F) (hB : 0 ≤ B) (p : ℝ) (hw : w ∈ disk) :
    window T p w * ‖F w‖ ≤ (depth w)^p * B := by
  refine (mul_le_mul_of_nonneg_left (h.norm_le hB hw) (window_pos T p hw).le).trans_eq ?_
  change window T p w * (B * √(‖diskFactor T w‖ / depth w)) = _
  rw [mul_left_comm, window_mul_sqrt T p hw, mul_comm]

theorem controlled_of_growth (h : DiskGrowth T B F) (hB : 0 ≤ B) (hp : 0 ≤ p) :
    Controlled T p B F := by
  intro w hw
  exact (window_growth h hB p hw).trans (mul_le_of_le_one_left hB
    (Real.rpow_le_one (depth_pos hw).le (depth_le_one _) hp))

theorem Controlled.mono {A : ℝ} (h : Controlled T p B F) (hle : B ≤ A) :
    Controlled T p A F := fun z hz => (h z hz).trans hle

theorem Controlled.nonneg (h : Controlled T p B F) : 0 ≤ B := by
  have hw : (0 : ℂ) ∈ disk := mem_ball_self zero_lt_one
  exact (mul_nonneg (window_pos _ _ hw).le (norm_nonneg _)).trans (h 0 hw)

theorem Controlled.norm_le (h : Controlled T p B F) (hw : w ∈ disk) :
    ‖F w‖ ≤ B / window T p w := (le_div_iff₀' (window_pos _ _ hw)).mpr (h w hw)

theorem Controlled.of_limit {f : ℕ → ℂ → ℂ} (ht : TendstoLocallyUniformlyOn f F atTop disk)
    (hb : ∀ᶠ i in atTop, Controlled T p B (f i)) : Controlled T p B F := by
  intro w hw
  exact le_of_tendsto ((ht.tendsto_at hw).norm.const_mul (window T p w))
    (hb.mono fun _ hi => hi w hw)

theorem bounded_of_controlled {f : ℕ → ℂ → ℂ} (hb : ∀ i, Controlled T p B (f i)) :
    BoundedOnCompacts f disk := by
  intro K hk hK
  have hc := ((window_continuous T p).mono hk).inv₀ (fun _ hz => (window_pos _ _ (hk hz)).ne')
  obtain ⟨M, hm⟩ := hK.exists_bound_of_continuousOn hc
  refine ⟨B * M, fun i w hw => ((hb i).norm_le (hk hw)).trans ?_⟩
  rw [div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hm w hw)) (hb i).nonneg

namespace Escape
variable {L κ ν : ℝ} {X S : ℂ → ℂ} (e : Escape L κ T ν X S)

theorem bounded_first : BoundedOnCompacts e.F disk :=
  bounded_of_controlled e.first_bound

theorem bounded_second : BoundedOnCompacts e.G disk :=
  bounded_of_controlled e.second_bound

theorem limit_upper : 0 ≤ e.limit.im :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds (Complex.continuous_im.continuousAt.tendsto.comp
    e.converges) e.upper

/-- After normalization both estimates have at most polynomial growth
in the order. Thus the remainders still vanish on every smaller tube. -/
theorem scaled_bounds : ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in atTop,
    e.c i * gauge L T X S (e.order i) (e.data i) ≤ C * ((e.order i : ℝ)+1)^(ν-2) ∧
    e.c i * (κ^(e.order i+1) * ‖(e.data i).tail‖) ≤ C * ((e.order i : ℝ)+1)^(ν-2) := by
  obtain ⟨C, hC, hb⟩ := e.bounds
  refine ⟨C, hC, ?_⟩
  filter_upwards [e.small.eventually (gt_mem_nhds zero_lt_one)] with i hi
  have he : decay ν (e.order i) =
      decay (2*(ν-1)) (e.order i) * ((e.order i : ℝ)+1)^(ν-2) := by
    unfold decay
    rw [← Real.rpow_add (by positivity), show -(2*(ν-1)) + (ν-2) = -ν by ring]
  have h (b : ℝ) (h : b ≤ C * decay ν (e.order i)) :
      e.c i * b ≤ C * ((e.order i : ℝ)+1)^(ν-2) := by
    refine (mul_le_mul_of_nonneg_left h (e.positive i).le).trans ?_
    rw [he, mul_left_comm, ← mul_assoc (e.c i)]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (by positivity) hi.le) hC.le
  exact ⟨h _ (hb i).1, h _ (hb i).2⟩

theorem tail_bound (_hκ : 1 < κ) : TailBound κ e.data e.c := by
  obtain ⟨C, hC, hb⟩ := e.scaled_bounds
  apply TailBound.of_polynomial (C := C) (k := ⌈ν-2⌉₊) e.grows e.positive
  filter_upwards [hb] with i hi
  refine hi.2.trans (mul_le_mul_of_nonneg_left ?_ hC.le)
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by simp) (Nat.le_ceil _)

end Escape
end TetrationEnergy.Single.Rate
