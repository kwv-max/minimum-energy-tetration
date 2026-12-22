import TetrationEnergy.Single.Rate.Rescale.BlowMeanLimit
import TetrationEnergy.Single.Rate.Rescale.BlowEstimate
import TetrationEnergy.Single.Rate.Estimates.CompactFields
import TetrationEnergy.Single.Rate.Rescale.WeightGap

/-! The jump bound before normalization implies both uniform conditions
for a blow-up family. The jump and its tilted mean have the same decay
power, namely ν + (ν-2), before the final rescaling. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate.EndParam
open Set Filter Topology Metric Real
open Complex (I)
variable {T a b R y q B c C L κ ν d : ℝ} {D σ : ℂ} {X Y F H S : ℂ → ℂ}

private theorem exp_decay (hq : 0 < q) (hc : 0 < c) (n : ℕ) (x : ℝ) :
    exp (q*x) * exp (-c*((n:ℝ)+1)*exp x) ≤ (q/c)^q * decay q n := by
  let k := (n:ℝ)+1
  have hk : 0 < k := by unfold k; positivity
  have he := Welding.exp_envelope hq hc (mul_pos hk (exp_pos x)).le
  rw [decay,Real.rpow_neg hk.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hk q)]
  calc
    _ = (k*exp x)^q * exp (-c*k*exp x) := by
      rw [Real.mul_rpow hk.le (exp_pos x).le,← Real.exp_mul,mul_comm x]
      unfold k
      ring
    _ ≤ ((q/c)^q * exp (c*(k*exp x))) * exp (-c*k*exp x) :=
      mul_le_mul_of_nonneg_right he (exp_pos _).le
    _ = _ := by
      rw [mul_assoc,← Real.exp_add,show c*(k*exp x) + -c*k*exp x = 0 by ring,exp_zero,mul_one]

variable (p : EndParam T D X (image L X)) (e : Escape L κ T ν X S)

private theorem normalized_vanish {α : Type*} {V : Set α} {f g : ℕ → α → ℂ}
    (he : ∀ i x, f i x = (e.c i:ℂ) * g i x)
    (hb : ∀ i, ∀ x ∈ V, ‖g i x‖ ≤ B * decay (2*(ν-1)) (e.order i)) :
    TendstoUniformlyOn f 0 atTop V := by
  have ht := e.small.const_mul B
  rw [mul_zero] at ht
  apply Metric.tendstoUniformlyOn_iff.mpr
  intro ε hε
  filter_upwards [ht.eventually (gt_mem_nhds hε)] with i hi
  intro x hx
  rw [Pi.zero_apply,dist_zero_left,he,norm_mul,Complex.norm_real,Real.norm_of_nonneg
    (e.positive i).le]
  apply (mul_le_mul_of_nonneg_left (hb i x hx) (e.positive i).le).trans_lt
  rw [mul_left_comm]
  exact hi

private theorem scaled_weight (i : ℕ) (z : ℂ) :
    p.weighted σ (e.F i) z =
      (e.c i:ℂ) * p.weighted σ (first X S (e.data i)) z := by
  simp only [weighted,Escape.F,scaledFirst]
  ring

theorem weighted_jump_small
    (hj : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ i, ∀ z ∈ halfBand a b R, z+D ∈ halfBand a b R →
      ‖p.weighted σ (first X S (e.data i)) (z+D) - p.weighted σ (first X S (e.data i)) z‖ ≤
        C * decay ν (e.order i) * exp ((ν-2)*z.re) *
          exp (-c * ((e.order i:ℝ)+1) * exp z.re)) :
    TendstoUniformlyOn (fun i z => p.weighted σ (e.F i) (z+D) - p.weighted σ (e.F i) z)
      0 atTop {z | z ∈ halfBand a b R ∧ z+D ∈ halfBand a b R} := by
  obtain ⟨c,C,hc,hC,hj⟩ := hj
  have hq : 0 < ν-2 := by linarith [e.exponent]
  apply normalized_vanish e (B := C*((ν-2)/c)^(ν-2)) (g := fun i z =>
    p.weighted σ (first X S (e.data i)) (z+D) - p.weighted σ (first X S (e.data i)) z)
  · intro i z
    rw [scaled_weight,scaled_weight,mul_sub]
  intro i z hz
  apply (hj i z hz.1 hz.2).trans
  rw [mul_assoc (C * decay ν (e.order i)),← decay_product]
  apply (mul_le_mul_of_nonneg_left (exp_decay hq hc _ _)
    (by unfold decay; positivity : 0 ≤ C * decay ν (e.order i))).trans_eq
  ring

theorem weighted_mean (hx : DiskGeometry T d X) (hL : 0 < L) (hs : Profile L T d X H S)
    (hσ : σ.re = (ν-2)+1) (h : p.RegularBand a b R)
    (ha : 0 < a) (hb : b < π) (hd : 0 < D.im) (hl : a < y) (hh : y+D.im < b)
    (hj : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ i, ∀ z ∈ halfBand a b R, z+D ∈ halfBand a b R →
      ‖p.weighted σ (first X S (e.data i)) (z+D) - p.weighted σ (first X S (e.data i)) z‖ ≤
        C * decay ν (e.order i) * exp ((ν-2)*z.re) *
          exp (-c * ((e.order i:ℝ)+1) * exp z.re)) :
    TendstoUniformlyOn (fun i => tilted D (fun w => p.weighted σ (e.F i) (w + (y:ℂ)*I)))
      0 atTop (Iio (R - |D.re|)) := by
  obtain ⟨c,C,hc,hC,hj⟩ := hj
  have hq : 1 < ν-2 := by linarith [e.exponent]
  apply normalized_vanish e (B := tiltedConstant D (ν-2) c C)
    (g := fun i => tilted D (fun w => p.weighted σ (first X S (e.data i)) (w + (y:ℂ)*I)))
  · intro i x
    simp only [tilted,scaled_weight,intervalIntegral.integral_const_mul]
  intro i x hx'
  have hg := (fields_growth hx hL hs (e.data i)).1
  have hf := (fields_differentiable hx hL hs (e.data i)).1.analyticOnNhd isOpen_ball
  have hp : 0 < C * decay ν (e.order i) := by unfold decay; positivity
  apply (h.weighted_tilted_bound ha hb hd hl hh hq hσ hg hf (e.order i) hc hp
    (hj i) x hx').trans_eq
  rw [← decay_product,tiltedConstant,tiltedConstant]
  ring

/-- Once the jump estimate is available, moving the right cutoff a
finite distance left if necessary gives a complete blow-up family. -/
theorem blow_of_jump (hx : DiskGeometry T d X) (hL : 0 < L) (hs : Profile L T d X H S)
    (hσ : σ.re = (ν-2)+1) (h : p.RegularBand a b R)
    (ha : 0 < a) (hb : b < π) (hd : 0 < D.im) (hl : a < y) (hh : y+D.im < b)
    (hj : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ i, ∀ z ∈ halfBand a b R, z+D ∈ halfBand a b R →
      ‖p.weighted σ (first X S (e.data i)) (z+D) - p.weighted σ (first X S (e.data i)) z‖ ≤
        C * decay ν (e.order i) * exp ((ν-2)*z.re) *
          exp (-c * ((e.order i:ℝ)+1) * exp z.re)) :
    ∃ r ≤ R, BlowFamily a b r y D (fun i => p.weighted σ (e.F i)) := by
  obtain ⟨K,hK,hm⟩ := p.multiplier_upper ha hb (by linarith [e.exponent] : 0 < ν-2) hσ
  obtain ⟨r,hr⟩ := cut_left hm
  have hR := min_le_left R r
  have h' := h.mono hR
  have hj' : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ i, ∀ z ∈ halfBand a b (min R r), z+D ∈ halfBand a b (min R r) →
      ‖p.weighted σ (first X S (e.data i)) (z+D) - p.weighted σ (first X S (e.data i)) z‖ ≤
        C * decay ν (e.order i) * exp ((ν-2)*z.re) *
          exp (-c * ((e.order i:ℝ)+1) * exp z.re) := by
    obtain ⟨c,C,hc,hC,hj⟩ := hj
    exact ⟨c,C,hc,hC,fun i z hz hz' => hj i z (halfBand_mono hR hz) (halfBand_mono hR hz')⟩
  refine ⟨min R r,hR,hd,hl,hh,?_,⟨K*2,mul_pos hK two_pos,?_⟩,
    p.weighted_jump_small e hj',p.weighted_mean e hx hL hs hσ h' ha hb hd hl hh hj'⟩
  · intro i
    apply h'.weighted_analytic
    intro w hw
    have hf := (fields_differentiable hx hL hs (e.data i)).1.analyticOnNhd isOpen_ball w hw
    exact analyticAt_const.mul hf
  intro i z hz
  rw [weighted,multiplier,norm_mul]
  apply (mul_le_mul_of_nonneg_right (hr z (hz.2.trans_le (min_le_right _ _)) hz.1)
    (norm_nonneg _)).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (e.first_bound i _ (h' z hz).1) hK.le

/-- Every interior band wider than the vertical part of the period admits
a cutoff and a complete family satisfying the tilted mean condition. -/
theorem blow_family {u δ : ℝ} {U W : ℂ → ℂ} {D₀ : ℝ → ℝ}
    (h : Atlas L κ T d u δ X U W D₀) (hL : 0 < L) (hs : Profile L T d X H S)
    (hσ : σ.re = (ν-2)+1) (he : σ*D = 2*(π:ℂ)*I) (hd : D.im ∈ Ioo 0 π)
    (a b : ℝ) (ha : 0 < a) (hb : b < π) (hw : D.im < b-a) :
    ∃ R y : ℝ, p.RegularBand a b R ∧
      BlowFamily a b R y D (fun i => p.weighted σ (e.F i)) := by
  obtain ⟨R,c,C,hR,hc,hC,hj⟩ := p.jump_estimate e h hL hs hσ he ha hb
  obtain ⟨y,hl,hh⟩ := exists_between (show a < b-D.im by linarith)
  obtain ⟨r,hr,hf⟩ := p.blow_of_jump e h.inside hL hs hσ hR ha hb hd.1 hl
    (lt_sub_iff_add_lt.mp hh) ⟨c,C,hc,hC,hj⟩
  exact ⟨r,y,hR.mono hr,hf⟩

end TetrationEnergy.Single.Rate.EndParam

