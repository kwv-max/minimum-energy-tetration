import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.Polynomial.Fourier

/-! 열린 원판 위의 유계 정칙함수에 대한 유한 파르세발 상한.
경계의 값은 사용하지 않는다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Disk
open Filter Topology Polynomial

set_option maxHeartbeats 500000 in
private theorem partial_bound (a : ℕ → ℂ) (B : ℝ) (ha : Summable (fun i => ‖a i‖))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖∑' i, a i * z ^ i‖ ≤ B) (k : ℕ) :
    ∑ i ∈ Finset.range k, ‖a i‖ ^ 2 ≤ B ^ 2 := by
  have ht : Tendsto (fun n : ℕ => (B + ∑' i, ‖a (i+n)‖) ^ 2) atTop (𝓝 (B ^ 2)) := by
    simpa using ((tendsto_const_nhds (x := B)).add
      (tendsto_sum_nat_add (fun i => ‖a i‖))).pow 2
  apply ge_of_tendsto ht
  filter_upwards [eventually_ge_atTop k] with n hn
  let p : ℂ[X] := ∑ i ∈ Finset.range n, monomial i (a i)
  have he (i : ℕ) (hi : i ∈ Finset.range k) : p.coeff i = a i := by
    have hi' := (Finset.mem_range.mp hi).trans_le hn
    simp [p, finsetSum_coeff, coeff_monomial, hi']
  calc
    _ = ∑ i ∈ Finset.range k, ‖p.coeff i‖ ^ 2 := by
      exact Finset.sum_congr rfl fun i hi => by rw [he i hi]
    _ ≤ ∑ i ∈ p.support, ‖p.coeff i‖ ^ 2 := by
      calc
        _ ≤ ∑ i ∈ p.support ∪ Finset.range k, ‖p.coeff i‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_right
            fun _ _ _ => sq_nonneg _
        _ = _ := by
          symm
          apply Finset.sum_subset Finset.subset_union_left
          intro i _ hi
          simp [notMem_support_iff.mp hi]
    _ = _ := p.sum_sq_norm_coeff_eq_circleAverage
    _ ≤ _ := by
      apply Real.circleAverage_mono_on_of_le_circle
        (ContinuousOn.circleIntegrable' (p.continuous.norm.pow 2).continuousOn)
      intro z hz
      have hz1 : ‖z‖ = 1 := by simpa [Metric.mem_sphere] using hz
      let f := fun i : ℕ => a i * z ^ i
      have hf : Summable (fun i => ‖f i‖) := by simpa [f, norm_mul, norm_pow, hz1] using ha
      have hsum := (summable_norm_iff.mp hf).sum_add_tsum_nat_add n
      have htail := norm_tsum_le_tsum_norm (f := fun i => f (i + n)) ((summable_nat_add_iff n).mpr hf)
      have hp : p.eval z = (∑' i, f i) - ∑' i, f (i+n) := by
        rw [← hsum, add_sub_cancel_right]
        simp [p, eval_finsetSum, f]
      apply pow_le_pow_left₀ (norm_nonneg _) _ 2
      rw [hp]
      apply (norm_sub_le _ _).trans
      exact add_le_add (hb z hz1) (by simpa [f, norm_mul, norm_pow, hz1] using htail)

def coeff (f : ℂ → ℂ) (c : ℂ) (n : ℕ) : ℂ :=
  (n.factorial : ℂ)⁻¹ * iteratedDeriv n f c

theorem disk_bound {f : ℂ → ℂ} {c : ℂ} {Y B : ℝ} (hY : 0 < Y)
    (hf : DifferentiableOn ℂ f (Metric.ball c Y))
    (hb : ∀ w ∈ Metric.ball c Y, ‖f w‖ ≤ B) (k : ℕ) :
    ∑ i ∈ Finset.range k, (‖coeff f c i‖ * Y ^ i) ^ 2 ≤ B ^ 2 := by
  have hc : Continuous (fun r : ℝ => ∑ i ∈ Finset.range k,
      (‖coeff f c i‖ * r ^ i) ^ 2) := by fun_prop
  apply le_of_tendsto (hc.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio Y)))
  filter_upwards [self_mem_nhdsWithin, (lt_mem_nhds hY).filter_mono nhdsWithin_le_nhds] with r hr hr0
  let a := fun i : ℕ => coeff f c i * (r : ℂ) ^ i
  have hser (z : ℂ) (hz : ‖z‖ = 1) :
      HasSum (fun i => a i * z ^ i) (f (c + r * z)) ∧ ‖f (c + r * z)‖ ≤ B := by
    have hw : c + (r : ℂ) * z ∈ Metric.ball c Y := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_mul, hz, abs_of_pos hr0] using (show r < Y from hr)
    refine ⟨?_, hb _ hw⟩
    refine (Complex.hasSum_taylorSeries_on_ball hf hw).congr_fun ?_
    intro i
    simp only [a, coeff, smul_eq_mul, add_sub_cancel_left, mul_pow]
    ring
  have ha : Summable (fun i => ‖a i‖) := by
    apply summable_norm_iff.mpr
    simpa using (hser 1 norm_one).1.summable
  have h := partial_bound a B ha (fun z hz => (hser z hz).1.tsum_eq.symm ▸ (hser z hz).2) k
  simpa only [a, norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hr0] using h

end TetrationEnergy.Disk
