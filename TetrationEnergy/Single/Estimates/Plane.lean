import TetrationEnergy.Single.Estimates.ComplexRemainder
import TetrationEnergy.Single.Boundary
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv

/-! Transport of a disk limit to the physical plane through a regular chart. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology Metric
variable {X : ℂ → ℂ} {L κ : ℝ}

abbrev disk := ball (0:ℂ) 1

def Regular (X : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ X disk ∧ ∀ z ∈ disk, deriv X z ≠ 0

theorem Regular.local_map (h : Regular X) {z : ℂ} (hz : z ∈ disk) :
    map X (𝓝 z) = 𝓝 (X z) :=
  ((h.1.analyticOnNhd isOpen_ball) z hz).hasStrictDerivAt.map_nhds_eq (h.2 z hz)

theorem Regular.open_image (h : Regular X) : IsOpen (X '' disk) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro _ ⟨z,hz,rfl⟩
  rw [← h.local_map hz]
  exact image_mem_map (isOpen_ball.mem_nhds hz)

theorem Regular.exp_image (h : Regular X) (hL : 0 < L) : Regular (image L X) := by
  unfold image
  have hx := h.1
  refine ⟨by fun_prop,?_⟩
  intro z hz
  have he := (((hx.differentiableAt (isOpen_ball.mem_nhds hz)).hasDerivAt.const_mul
    (L:ℂ)).cexp).deriv
  rw [he]
  exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero
    (Complex.ofReal_ne_zero.mpr hL.ne') (h.2 z hz))

/-- A point in two charts has the same value, by uniqueness of limits. -/
theorem transport_disk {P : ℕ → ℂ → ℂ} {F : ℂ → ℂ} {c : ℕ → ℝ}
    (hX : Regular X)
    (ht : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ)*pull (P i) X w) F atTop disk) :
    ∃ H : ℂ → ℂ, (∀ w ∈ disk, H (X w) = F w * deriv X w) ∧
      TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*P i z) H atTop (X '' disk) := by
  let H := fun z => limUnder atTop (fun i => (c i:ℂ)*P i z)
  have he (w : ℂ) (hw : w ∈ disk) (i : ℕ) :
      (c i:ℂ)*P i (X w) = (c i*pull (P i) X w)*deriv X w := by
    rw [pull,mul_assoc,div_mul_cancel₀ _ (hX.2 w hw)]
  have hH (w : ℂ) (hw : w ∈ disk) : H (X w) = F w * deriv X w := by
    apply Tendsto.limUnder_eq
    exact ((ht.tendsto_at hw).mul_const (deriv X w)).congr'
      (Eventually.of_forall fun i => (he w hw i).symm)
  refine ⟨H,hH,Metric.tendstoLocallyUniformlyOn_iff.mpr ?_⟩
  intro ε hε z hz
  obtain ⟨w,hw,rfl⟩ := hz
  let M := ‖deriv X w‖+1
  have hM : 0 < M := by unfold M; positivity
  have hb : {u | ‖deriv X u‖ < M} ∈ 𝓝 w :=
    (((hX.1.deriv isOpen_ball).continuousOn.continuousAt
      (isOpen_ball.mem_nhds hw)).norm).eventually (gt_mem_nhds (by unfold M; linarith))
  obtain ⟨s,hs,h⟩ := Metric.tendstoLocallyUniformlyOn_iff.mp ht (ε/M) (div_pos hε hM) w hw
  rw [isOpen_ball.nhdsWithin_eq hw] at hs
  refine ⟨X '' (disk ∩ s ∩ {u | ‖deriv X u‖ < M}),mem_nhdsWithin_of_mem_nhds ?_,?_⟩
  · rw [← hX.local_map hw]
    exact image_mem_map (inter_mem (inter_mem (isOpen_ball.mem_nhds hw) hs) hb)
  filter_upwards [h] with i hi
  rintro _ ⟨u,⟨⟨hu,hsu⟩,hmu⟩,rfl⟩
  rw [hH u hu,he u hu,dist_eq_norm,← sub_mul,norm_mul,← dist_eq_norm]
  exact (mul_le_mul_of_nonneg_left (le_of_lt hmu) dist_nonneg).trans_lt
    ((lt_div_iff₀ hM).mp (hi u hsu))

def tube (κ : ℝ) := {z : ℂ | max ‖z‖ ‖z-1‖ < κ}

theorem tube_open (κ : ℝ) : IsOpen (tube κ) :=
  isOpen_lt (by fun_prop) continuous_const

theorem segment_in_tube (hκ : 1 < κ) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    (x:ℂ) ∈ tube κ := by
  unfold tube
  simp only [mem_setOf,Complex.norm_real, ← Complex.ofReal_one, ← Complex.ofReal_sub,
    Real.norm_eq_abs, abs_of_nonneg hx.1,abs_of_nonpos (sub_nonpos.mpr hx.2)]
  exact max_lt (hx.2.trans_lt hκ) (by linarith [hx.1])

theorem segment_bound {z : ℂ} {R : ℝ} (hz : max ‖z‖ ‖z-1‖ ≤ R)
    (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : ‖z - t‖ ≤ R := by
  rcases max_le_iff.mp hz with ⟨ha,hb⟩
  calc
    _ = ‖((1-t:ℝ):ℂ)*z + (t:ℂ)*(z-1)‖ := by push_cast; ring_nf
    _ ≤ ‖((1-t:ℝ):ℂ)*z‖ + ‖(t:ℂ)*(z-1)‖ := norm_add_le _ _
    _ ≤ (1-t)*R + t*R := by
      rw [norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
        Real.norm_eq_abs,abs_of_nonneg ht.1,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact add_le_add (mul_le_mul_of_nonneg_left ha (sub_nonneg.mpr ht.2))
        (mul_le_mul_of_nonneg_left hb ht.1)
    _ = R := by ring

theorem scaled_rem_bound (hκ : 1 < κ) {n : ℕ} (d : Data n) {c B R : ℝ}
    (hc : 0 ≤ c) (hb : c * cost κ d ≤ B) {z : ℂ} (hz : max ‖z‖ ‖z-1‖ ≤ R) :
    ‖(c:ℂ)*d.B z - (c:ℂ)*d.A z‖ ≤ ((n:ℝ)+1)*(R/κ)^n * B := by
  have hR : 0 ≤ R := (norm_nonneg _).trans ((le_max_left _ _).trans hz)
  have hk : 0 < κ := zero_lt_one.trans hκ
  have hb' : c * (κ^n * ‖d.tail‖) ≤ B := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc) hb
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hκ.le (Nat.le_succ n))
      (norm_nonneg d.tail)).trans (le_add_of_nonneg_left zero_le_one)
  rw [← mul_sub,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left (rem_bound d z (segment_bound hz)) hc).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hb' (by positivity))
  rw [div_pow]
  field_simp

theorem rem_plane_limit (hκ : 1 < κ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {d : ∀ i, Data (φ i)} {c : ℕ → ℝ} {B : ℝ} (hc : ∀ i, 0 < c i)
    (hb : ∀ᶠ i in atTop, c i * cost κ (d i) ≤ B) :
    TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*(d i).B z - (c i:ℂ)*(d i).A z)
      0 atTop (tube κ) := by
  refine Metric.tendstoLocallyUniformlyOn_iff.mpr ?_
  intro ε hε z hz
  obtain ⟨R,hR,hR'⟩ := exists_between (show max ‖z‖ ‖z-1‖ < κ from hz)
  have hp := zero_lt_one.trans hκ
  have hR0 : 0 < R := lt_of_le_of_lt ((norm_nonneg _).trans (le_max_left _ _)) hR
  have hp' : R / κ < 1 := (div_lt_one hp).mpr hR'
  have hlim : Tendsto (fun n : ℕ => ((n:ℝ)+1)*(R/κ)^n * B) atTop (𝓝 0) := by
    have h := ((tendsto_pow_const_mul_const_pow_of_lt_one 1 (div_pos hR0 hp).le hp').add
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_pos hR0 hp).le hp')).mul_const B
    simpa [add_mul] using h
  refine ⟨tube R, mem_nhdsWithin_of_mem_nhds ((tube_open R).mem_nhds hR),?_⟩
  filter_upwards [hb,(hlim.comp hφ).eventually (gt_mem_nhds hε)] with i hi hlim'
  intro u hu
  rw [Pi.zero_apply,dist_zero_left]
  exact (scaled_rem_bound hκ (d i) (hc i).le hi
    (le_of_lt (show max ‖u‖ ‖u-1‖ < R from hu))).trans_lt hlim'

theorem patch_limits {A B : ℕ → ℂ → ℂ} {U V : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hUV : U ∩ V ⊆ tube κ)
    (ha : TendstoLocallyUniformlyOn A f atTop U)
    (hb : TendstoLocallyUniformlyOn B g atTop V)
    (hr : TendstoLocallyUniformlyOn (B-A) 0 atTop (tube κ)) :
    ∃ H : ℂ → ℂ, EqOn H f U ∧ EqOn H g V ∧
      TendstoLocallyUniformlyOn A H atTop (U ∪ (V ∩ tube κ)) ∧
      TendstoLocallyUniformlyOn B H atTop (V ∪ (U ∩ tube κ)) := by
  classical
  have hab : TendstoLocallyUniformlyOn A g atTop (V ∩ tube κ) := by
    simpa using (hb.mono inter_subset_left).sub (hr.mono inter_subset_right)
  have hba : TendstoLocallyUniformlyOn B f atTop (U ∩ tube κ) := by
    simpa using (hr.mono inter_subset_right).add (ha.mono inter_subset_left)
  let H := fun z => if z ∈ U then f z else g z
  have he : EqOn H f U := fun z hz => if_pos hz
  have he' : EqOn H g V := by
    intro z hz
    by_cases hu : z ∈ U
    · exact (he hu).trans (tendsto_nhds_unique (ha.tendsto_at hu)
        (hab.tendsto_at ⟨hz,hUV ⟨hu,hz⟩⟩))
    · exact if_neg hu
  refine ⟨H,he,he',?_,?_⟩
  · exact (ha.congr_right he.symm).union hU (hV.inter (tube_open κ))
      (hab.congr_right (he'.symm.mono inter_subset_left))
  · exact (hb.congr_right he'.symm).union hV (hU.inter (tube_open κ))
      (hba.congr_right (he.symm.mono inter_subset_left))

def region (L : ℝ) (X : ℂ → ℂ) := X '' disk ∪ image L X '' disk

def field (L : ℝ) (X H : ℂ → ℂ) : Prop :=
  DifferentiableOn ℂ H (region L X) ∧
  ∀ z ∈ X '' disk, H (Complex.exp (L*z)) = (L:ℂ) * Complex.exp (L*z) * H z

theorem field_of_disk {F H : ℂ → ℂ} (hx : Regular X)
    (hd : DifferentiableOn ℂ H (region L X))
    (ha : ∀ w ∈ disk, H (X w) = F w * deriv X w)
    (hb : ∀ w ∈ disk, H (image L X w) = F w * deriv (image L X) w) :
    field L X H := by
  refine ⟨hd,?_⟩
  rintro _ ⟨w,hw,rfl⟩
  have he := (((hx.1.differentiableAt (isOpen_ball.mem_nhds hw)).hasDerivAt.const_mul
    (L:ℂ)).cexp).deriv
  change H (image L X w) = _
  rw [hb w hw,ha w hw]
  unfold image
  rw [he]
  ring

/-- The two limiting fields agree on the overlap, even though neither
sequence is required to converge on the far side of the other image. -/
theorem plane_field {F : ℂ → ℂ}
    (hκ : 1 < κ) (hL : 0 < L) (hx : Regular X)
    (ho : X '' disk ∩ image L X '' disk ⊆ tube κ)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {d : ∀ i, Data (φ i)}
    {c : ℕ → ℝ} {B : ℝ} (hc : ∀ i, 0 < c i)
    (hb : ∀ᶠ i in atTop, c i * cost κ (d i) ≤ B)
    (ha : TendstoLocallyUniformlyOn (fun i w => (c i:ℂ)*pull (d i).A X w) F atTop disk)
    (hb' : TendstoLocallyUniformlyOn
      (fun i w => (c i:ℂ)*pull (d i).B (image L X) w) F atTop disk) :
    ∃ H, field L X H ∧
      (∀ w ∈ disk, H (X w) = F w * deriv X w) ∧
      (∀ w ∈ disk, H (image L X w) = F w * deriv (image L X) w) ∧
      TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*(d i).A z)
        H atTop (X '' disk ∪ (image L X '' disk ∩ tube κ)) ∧
      TendstoLocallyUniformlyOn (fun i z => (c i:ℂ)*(d i).B z)
        H atTop (image L X '' disk ∪ (X '' disk ∩ tube κ)) := by
  have hy := hx.exp_image hL
  obtain ⟨f,hf,hf'⟩ := transport_disk hx ha
  obtain ⟨g,hg,hg'⟩ := transport_disk hy hb'
  obtain ⟨H,h1,h2,h3,h4⟩ := patch_limits hx.open_image hy.open_image ho hf' hg'
    (rem_plane_limit hκ hφ hc hb)
  have e₁ := fun w (hw : w ∈ disk) => (h1 (mem_image_of_mem X hw)).trans (hf w hw)
  have e₂ := fun w (hw : w ∈ disk) => (h2 (mem_image_of_mem (image L X) hw)).trans (hg w hw)
  refine ⟨H,field_of_disk hx ?_ e₁ e₂,e₁,e₂,h3,h4⟩
  have df : DifferentiableOn ℂ f (X '' disk) :=
    hf'.differentiableOn (Eventually.of_forall (fun _ => by unfold Data.A; fun_prop)) hx.open_image
  have dg : DifferentiableOn ℂ g (image L X '' disk) :=
    hg'.differentiableOn (Eventually.of_forall (fun _ => by unfold Data.B Data.A; fun_prop)) hy.open_image
  intro z hz
  rcases hz with hz|hz
  · exact ((df.congr h1).differentiableAt (hx.open_image.mem_nhds hz)).differentiableWithinAt
  · exact ((dg.congr h2).differentiableAt (hy.open_image.mem_nhds hz)).differentiableWithinAt

end TetrationEnergy.Single
