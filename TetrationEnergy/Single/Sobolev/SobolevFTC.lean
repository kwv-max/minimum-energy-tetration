import TetrationEnergy.UnitParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-! The one-dimensional weak derivative and its absolutely continuous
representative. Every test in this file is a C¹ function vanishing at 0 and 1. -/

set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Sobolev
open Jets MeasureTheory Set Filter Topology
open scoped RealInnerProductSpace

variable {k i : ℕ} {u : Space k}

theorem integrable (v : H) : IntervalIntegrable v volume (0:ℝ) 1 :=
  (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).2
    ((Lp.memLp v).integrable (by norm_num))

def anti (c : ℝ) (v : H) (x : ℝ) := c + ∫ t in (0:ℝ)..x, v t

theorem anti_ac (c : ℝ) (v : H) : AbsolutelyContinuousOnInterval (anti c v) 0 1 :=
  (show ContDiffOn ℝ 1 (fun _ : ℝ => c) (uIcc 0 1) by fun_prop).absolutelyContinuousOnInterval.add
    ((integrable v).absolutelyContinuousOnInterval_intervalIntegral (c := 0) (by simp))

theorem anti_continuous (c : ℝ) (v : H) : ContinuousOn (anti c v) (Icc 0 1) := by
  simpa only [uIcc_of_le zero_le_one] using (anti_ac c v).continuousOn

theorem anti_mem (c : ℝ) (v : H) : MemLp (anti c v) 2 μ := by
  have h := anti_continuous c v
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn h
  refine MemLp.of_bound (h.aestronglyMeasurable measurableSet_Icc) B ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
  exact hB x hx

def integrated (c : ℝ) (v : H) : H := (anti_mem c v).toLp _

theorem integrated_ae (c : ℝ) (v : H) : ⇑(integrated c v) =ᵐ[μ] anti c v :=
  (anti_mem c v).coeFn_toLp

lemma ae_inside : ∀ᵐ x ∂μ, x ∈ Ioo (0:ℝ) 1 := by
  rw [μ, ← Measure.restrict_congr_set Ioo_ae_eq_Icc]
  exact ae_restrict_mem measurableSet_Ioo

theorem ae_deriv_integral {f : ℝ → ℝ} (h : IntervalIntegrable f volume 0 1) :
    ∀ᵐ x ∂μ, HasDerivAt (fun t => ∫ y in (0:ℝ)..t, f y) (f x) x := by
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_restrict_of_ae h.ae_hasDerivAt_integral]
    with x hx he
  exact he (by rwa [uIcc_of_le zero_le_one]) 0 (by simp)

theorem anti_deriv (c : ℝ) (v : H) : ∀ᵐ x ∂μ, HasDerivAt (anti c v) (v x) x := by
  filter_upwards [ae_deriv_integral (integrable v)] with x hx
  exact hx.const_add c

/-- A pair of L² functions related by the weak derivative identity. -/
def WeakStep (f g : H) : Prop :=
  ∀ q : Test, ⟪q.mem'.toLp _, f⟫ + ⟪q.mem.toLp _, g⟫ = 0

theorem inner_integral {f g : H} {a b : ℝ → ℝ}
    (hf : ⇑f =ᵐ[μ] a) (hg : ⇑g =ᵐ[μ] b) :
    ⟪f, g⟫ = ∫ x in (0:ℝ)..1, a x * b x := by
  rw [intervalIntegral.integral_of_le zero_le_one, ← integral_Icc_eq_integral_Ioc, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf,hg] with x hx hy
  rw [Real.inner_apply, hx, hy]

theorem integrated_parts (c : ℝ) (v : H) {p p' : H} {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) (hp : ⇑p =ᵐ[μ] φ) (hp' : ⇑p' =ᵐ[μ] deriv φ) :
    ⟪p', integrated c v⟫ + ⟪p, v⟫ =
      φ 1 * anti c v 1 - φ 0 * anti c v 0 := by
  have ha : AbsolutelyContinuousOnInterval φ 0 1 :=
    hφ.contDiffOn.absolutelyContinuousOnInterval
  have hv : ⇑v =ᵐ[μ] deriv (anti c v) := by
    filter_upwards [anti_deriv c v] with x hx
    exact hx.deriv.symm
  rw [inner_integral hp' (integrated_ae c v), inner_integral hp hv,
      ha.integral_mul_deriv_eq_deriv_mul (anti_ac c v)]
  ring

theorem integrated_weak (c : ℝ) (v : H) : WeakStep (integrated c v) v := by
  intro q
  rw [integrated_parts c v q.smooth q.mem.coeFn_toLp q.mem'.coeFn_toLp,
      q.atLeft, q.atRight, zero_mul, zero_mul, sub_zero]

theorem integrated_trace (c : ℝ) (v : H) :
    ⟪oneH, integrated c v⟫ + ⟪K 0, v⟫ = c := by
  have h : ⇑(K 0) =ᵐ[μ] fun x => x - 1 := by
    filter_upwards [(kernel_mem 0).coeFn_toLp, ae_inside] with x hx he
    exact hx.trans (if_pos he.1)
  have h' : ⇑oneH =ᵐ[μ] deriv (fun x : ℝ => x - 1) := by
    filter_upwards [(memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp] with x hx
    exact hx.trans ((hasDerivAt_id' x).sub_const 1).deriv.symm
  rw [integrated_parts c v (by fun_prop) h h']
  simp [anti]

/-- Each jet is the primitive of the corresponding derivative entry on the unit interval. -/
theorem jet_anti (hu : Weak u) (hi : i < k) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    jetValue u x i = anti (jetValue u 0 i) (entry k i u) x := by
  have h := partsOnUnit k u hu i hi (fun _ => 1) 0 (fun y => hasDerivAt_const y 1)
    continuous_const (fun _ => rfl) 0 (by simp) x hx
  simp only [moment, Pi.zero_apply, zero_mul, one_mul, intervalIntegral.integral_zero,
    ite_self, add_zero, intervalIntegral.integral_ofReal] at h
  have he : jetValue u x i - jetValue u 0 i = ∫ y in (0:ℝ)..x, entry k i u y := by
    exact_mod_cast h
  unfold anti
  linarith

lemma first_moment (hu : Weak u) (hi : i+1 < k) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    x * anti (traceAt k i 0 u) (entry k (i+1) u) x =
      (∫ t in (0:ℝ)..x, t * entry k (i+1) u t) +
      (∫ t in (0:ℝ)..x, entry k i u t) := by
  have h := partsOnUnit k u hu (i+1) hi (fun y => ↑y) (fun _ => 1)
    (fun y => (hasDerivAt_id' y).ofReal_comp) continuous_const (by simp) 0 (by simp) x hx
  rw [jet_anti hu hi hx] at h
  simp only [jetValue, Complex.ofReal_zero,zero_mul,sub_zero,Nat.succ_ne_zero,if_false,
    moment, Nat.add_sub_cancel, one_mul, ← Complex.ofReal_mul, intervalIntegral.integral_ofReal] at h
  exact_mod_cast h

/-- Weakness forces the continuous jet to represent the actual L² entry.
Differentiate the first-moment identity on the open interval. -/
theorem entry_integrated (hu : Weak u) (hi : i+1 < k) :
    entry k i u = integrated (traceAt k i 0 u) (entry k (i+1) u) := by
  let v := entry k (i+1) u
  let c := traceAt k i 0 u
  have h : IntervalIntegrable (fun t => t * v t) volume 0 1 :=
    (integrable v).continuousOn_mul continuous_id'.continuousOn
  apply Lp.ext
  filter_upwards [ae_inside, anti_deriv c v, ae_deriv_integral h,
    ae_deriv_integral (integrable (entry k i u)), integrated_ae c v] with x hx ha hb hd he
  have heq : (fun y => y * anti c v y) =ᶠ[𝓝 x] fun y =>
      (∫ t in (0:ℝ)..y, t * v t) + ∫ t in (0:ℝ)..y, entry k i u t := by
    filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
    exact first_moment hu hi hy
  have hm := ((hasDerivAt_id' x).mul ha).unique ((hb.add hd).congr_of_eventuallyEq heq)
  change entry k i u x = integrated c v x
  rw [he]
  linarith

theorem weakStep_iff (f g : H) :
    WeakStep f g ↔ ∃ c : ℝ, f = integrated c g := by
  constructor
  · intro h
    let w : Space 2 := WithLp.toLp 2 ![f, g]
    have hw : Weak w := by
      intro j hj q
      have : j = 0 := by omega
      subst j
      exact h q
    exact ⟨traceAt 2 0 0 w, entry_integrated hw (show 0+1 < 2 by decide)⟩
  · rintro ⟨c,rfl⟩
    exact integrated_weak c g

theorem integrated_injective {c d : ℝ} {f g : H} (h : integrated c f = integrated d g) :
    c = d ∧ f = g := by
  have e : anti c f =ᵐ[μ] anti d g := by
    have h₁ := integrated_ae c f
    rw [h] at h₁
    exact h₁.symm.trans (integrated_ae d g)
  have he := Measure.eqOn_Icc_of_ae_eq volume zero_ne_one e
    (anti_continuous c f) (anti_continuous d g)
  refine ⟨by simpa [anti] using he (left_mem_Icc.mpr zero_le_one), ?_⟩
  apply Lp.ext
  filter_upwards [ae_inside, anti_deriv c f, anti_deriv d g] with x hx hf hg
  apply hf.unique (hg.congr_of_eventuallyEq ?_)
  filter_upwards [Icc_mem_nhds hx.1 hx.2] with y hy
  exact he hy

theorem weakStep_unique {f g h : H} (hg : WeakStep f g) (hh : WeakStep f h) : g = h := by
  obtain ⟨c,hc⟩ := (weakStep_iff f g).mp hg
  obtain ⟨d,hd⟩ := (weakStep_iff f h).mp hh
  exact (integrated_injective (hc.symm.trans hd)).2

end TetrationEnergy.Single.Sobolev
