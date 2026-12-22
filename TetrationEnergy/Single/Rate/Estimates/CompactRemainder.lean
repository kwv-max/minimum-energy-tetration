import TetrationEnergy.Single.Rate.Basic

/-!
# Tail estimates inside the overlap tube

An eventual bound at each strictly smaller radius suffices. In
particular the bound at the outer radius may grow polynomially in the
order. The estimates use only the remainder, even when the rescaling
of the common part of the fields diverges.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Metric
variable {κ : ℝ} {φ : ℕ → ℕ} {v : ∀ i, Data (φ i)} {c : ℕ → ℝ}

def TailBound (κ : ℝ) {φ : ℕ → ℕ} (v : ∀ i, Data (φ i)) (c : ℕ → ℝ) : Prop :=
  ∀ r ∈ Ico 1 κ, ∃ B : ℝ, ∀ᶠ i in atTop, c i * (r^(φ i) * ‖(v i).tail‖) ≤ B

theorem TailBound.subseq (h : TailBound κ v c) {ψ : ℕ → ℕ} (hψ : Tendsto ψ atTop atTop) :
    TailBound κ (φ := φ ∘ ψ) (fun i => v (ψ i)) (c ∘ ψ) := by
  intro r hr
  obtain ⟨B,hB⟩ := h r hr
  exact ⟨B,hψ.eventually hB⟩

theorem TailBound.of_tendsto
    (h : ∀ r ∈ Ico 1 κ, Tendsto (fun i => c i * (r^(φ i) * ‖(v i).tail‖)) atTop (𝓝 0)) :
    TailBound κ v c :=
  fun r hr => ⟨1,((h r hr).eventually (gt_mem_nhds zero_lt_one)).mono fun _ hi => hi.le⟩

theorem TailBound.of_bound {B : ℝ} (hc : ∀ i, 0 < c i)
    (hb : ∀ᶠ i in atTop, c i * (κ^(φ i+1) * ‖(v i).tail‖) ≤ B) :
    TailBound κ v c := by
  intro r hr
  refine ⟨B,?_⟩
  filter_upwards [hb] with i hi
  have hR := pow_le_pow_left₀ (zero_le_one.trans hr.1) hr.2.le (φ i)
  have hκ := hr.1.trans hr.2.le
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (hR.trans (pow_le_pow_right₀ hκ (Nat.le_succ _))) (norm_nonneg _)) (hc i).le).trans hi

theorem TailBound.of_polynomial {C : ℝ} {k : ℕ} (hφ : Tendsto φ atTop atTop)
    (hc : ∀ i, 0 < c i) (hb : ∀ᶠ i in atTop,
      c i * (κ^(φ i+1) * ‖(v i).tail‖) ≤ C * ((φ i:ℝ)+1)^k) :
    TailBound κ v c := by
  intro r hr
  have hr' := zero_lt_one.trans_le hr.1
  have hκ := hr'.trans hr.2
  have hq := div_pos hr' hκ
  have hm : Tendsto (fun i => φ i + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_succ _) hφ
  have ht : Tendsto (fun i => C * (((φ i:ℝ)+1)^k * (r/κ)^(φ i+1))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,Nat.cast_add,Nat.cast_one,mul_zero] using!
      ((tendsto_pow_const_mul_const_pow_of_lt_one k hq.le ((div_lt_one hκ).mpr hr.2)).comp
        hm).const_mul C
  refine ⟨1,?_⟩
  filter_upwards [hb,ht.eventually (gt_mem_nhds zero_lt_one)] with i hi hi'
  calc
    _ ≤ c i * (r^(φ i+1) * ‖(v i).tail‖) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hr.1 (Nat.le_succ _)) (norm_nonneg _))
      (hc i).le
    _ = (c i * (κ^(φ i+1)*‖(v i).tail‖)) * (r/κ)^(φ i+1) := by rw [div_pow]; field_simp
    _ ≤ (C * ((φ i:ℝ)+1)^k) * (r/κ)^(φ i+1) :=
      mul_le_mul_of_nonneg_right hi (pow_nonneg hq.le _)
    _ ≤ 1 := by rw [mul_assoc]; exact hi'.le

theorem scaled_rem_bound {n : ℕ} (v : Data n) {c B r R : ℝ} (hr : 0 < r)
    (hc : 0 ≤ c) (hb : c * (r^n * ‖v.tail‖) ≤ B) {z : ℂ} (hz : max ‖z‖ ‖z-1‖ ≤ R) :
    ‖(c:ℂ)*v.B z - (c:ℂ)*v.A z‖ ≤ ((n:ℝ)+1)*(R/r)^n * B := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ((le_max_left _ _).trans hz)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (rem_bound v z (segment_bound hz)) hc).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb (by positivity))
  rw [div_pow]
  field_simp

theorem rem_plane_limit (hκ : 1 < κ) (hφ : Tendsto φ atTop atTop)
    (hc : ∀ i, 0 < c i) (hb : TailBound κ v c) :
    TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*(v i).B z - (c i:ℂ)*(v i).A z)
      0 atTop (tube κ) := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr ?_
  intro ε hε z hz
  obtain ⟨R,hR,hR'⟩ := exists_between (show max ‖z‖ ‖z-1‖ < κ from hz)
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt hκ hR')
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  obtain ⟨B,hB⟩ := hb r ⟨h₁.le,hr'⟩
  have hp := zero_lt_one.trans h₁
  have hR0 : 0 < R := lt_of_le_of_lt ((norm_nonneg _).trans (le_max_left _ _)) hR
  have hq : R / r < 1 := (div_lt_one hp).mpr h₂
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(R/r)^n * B) atTop (𝓝 0) := by
    have h := ((tendsto_self_mul_const_pow_of_lt_one (div_pos hR0 hp).le hq).add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hR0 hp).le hq)).mul_const B
    simpa [add_mul] using h
  refine ⟨tube R,mem_nhdsWithin_of_mem_nhds ((tube_open R).mem_nhds hR),?_⟩
  filter_upwards [hB,(hlim.comp hφ).eventually (gt_mem_nhds hε)] with i hi hl
  intro u hu
  rw [Pi.zero_apply,dist_zero_left]
  exact (scaled_rem_bound (v i) hp (hc i).le hi
    (le_of_lt (show max ‖u‖ ‖u-1‖ < R from hu))).trans_lt hl

end TetrationEnergy.Single.Rate
