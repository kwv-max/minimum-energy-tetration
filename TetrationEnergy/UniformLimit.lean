import TetrationEnergy.ScaleExistence
import TetrationEnergy.CornerBound
import TetrationEnergy.PointEstimate
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! 실제 함수의 [0,1] 균등수렴으로 가는 충분조건.
전달의 해석학적 추정은 입력이며 다중 에너지 모형에 한정한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.RealScale
open Set MeasureTheory Filter Topology
variable (M : RealMultiOrderModel ℝ)

/-- u는 Y^j g^(j)/j!, v는 그 약도함수에 해당한다. -/
structure TraceData (k : ℕ) (g : M.Fn) (m : ℝ) : Prop where
  interior : m ∈ Icc (0:ℝ) 1
  jets : ∀ j, 1 ≤ j → j < k → ∃ u v : ℝ → ℝ,
    M.taylorCoeff g j = |u m| ∧
    IntegrableOn u (Icc 0 1) ∧ IntegrableOn v (Icc 0 1) ∧
    IntegrableOn (fun x => u x ^ 2) (Icc 0 1) ∧ IntegrableOn (fun x => v x ^ 2) (Icc 0 1) ∧
    (∫ x in Icc 0 1, u x ^ 2) = (M.derivNorm g j * M.Y^j)^2 ∧
    (∫ x in Icc 0 1, v x ^ 2) =
      (M.invY * ((↑(j+1) : ℝ) * (M.derivNorm g (j+1) * M.Y^(j+1))))^2 ∧
    ∀ x ∈ Icc (0:ℝ) 1, ∀ y ∈ Icc (0:ℝ) 1, x ≤ y →
      u y - u x = ∫ t in Ioc x y, v t

theorem point_of_trace {k : ℕ} {g : M.Fn} {m : ℝ} (D : TraceData M k g m) :
    M.PointBound k g := by
  intro j hj hk
  obtain ⟨u,v,he,hu,hv,hu2,hv2,hA,hB,hac⟩ := D.jets j hj hk
  rw [he, ← RealMultiOrderModel.pow_eq_rec M.Y (j+1), ← RealMultiOrderModel.pow_eq_rec M.Y j,
    power_eq, power_eq, cast_eq]
  have ha : 0 ≤ M.derivNorm g j := M.derivNorm_nonneg _ _
  have hb : 0 ≤ M.derivNorm g (j+1) := M.derivNorm_nonneg _ _
  have hy : 0 < M.Y := M.Y_pos
  have hi : 0 < M.invY := M.invY_pos
  exact Point.eval_le D.interior hu hv hu2 hv2 (by positivity : 0 ≤ M.derivNorm g j * M.Y^j)
    (by positivity : 0 ≤ M.invY * ((↑(j+1) : ℝ) * (M.derivNorm g (j+1) * M.Y^(j+1))))
    hA.le hB.le hac

/-- 노트 VIII에서 남은 정량적 전달 추정. 감쇠의 극한은 별도로 증명한다. -/
def RateEstimate (C p : ℝ) : Prop :=
  ∀ k g, M.k0 ≤ k → M.admissible k g →
    M.quadEnergy k M.invY g ≤ M.logScale k * M.logScale k →
    M.LowBound k g → M.supErr g ≤ C * (Real.log (k : ℝ) / (k : ℝ)^p)

def transferOfRate {C p : ℝ} (hp : 0 < p) (h : RateEstimate M C p) : M.Transfer where
  decay k := C * (Real.log (k : ℝ) / (k : ℝ)^p)
  note8_transfer := h
  decay_to_zero := by
    have ht : Tendsto (fun k : ℕ => C * (Real.log (k : ℝ) / (k : ℝ)^p)) atTop (𝓝 0) := by
      simpa using (((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop).const_mul C)
    intro ε hε
    exact eventually_atTop.1 (ht.eventually_lt_const hε)

/-- 차수별 최소쌍의 존재 및 유일성, 이어서 실제 구간 위 균등수렴.
값 함수와 도함수의 동일시는 구체적 모형을 만들 때 확인해야 한다. -/
theorem exists_unique_uniform_of_point
    {E : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    [∀ k, CompleteSpace (E k)] {C p B : ℝ} {G : ℂ → ℂ}
    (D : ∀ k, M.k0 ≤ k → HilbertImage M k (E k))
    (Dtr : ∀ k g, M.k0 ≤ k → M.admissible k g → M.PointBound k g)
    (hlog : ∀ k, M.k0 ≤ k → M.logScale k = Real.log (k : ℝ))
    (rep : Represents M G)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ G (Metric.ball (x : ℂ) M.Y))
    (hr : ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Metric.ball (x : ℂ) M.Y, LocalRemainder G z B)
    (hp : 0 < p) (ht : RateEstimate M C p)
    (value : M.Fn → ℝ → ℝ)
    (hv : ∀ g x, x ∈ Icc (0:ℝ) 1 → dist (G x).re (value g x) ≤ M.supErr g) :
    ∃ (r : ℕ → ℝ) (g : ℕ → M.Fn),
      (∀ k, M.k0 ≤ k → IsLeastScale M k (r k) (g k)) ∧
      (∀ k, M.k0 ≤ k → ∀ s h, IsLeastScale M k s h → r k = s ∧ g k = h) ∧
      TendstoUniformlyOn (fun k => value (g k)) (fun x => (G x).re) atTop (Icc 0 1) := by
  have allk : ∀ k, ∃ r g, M.k0 ≤ k → IsLeastScale M k r g := by
    intro k
    by_cases hk : M.k0 ≤ k
    · obtain ⟨r,g,h⟩ := exists_leastScale M (D k hk) (M.k0_ge_three.trans hk)
      exact ⟨r,g,fun _ => h⟩
    · exact ⟨1,M.kneser, fun h => (hk h).elim⟩
  choose r g hm using allk
  refine ⟨r, g, hm, fun k hk s h hs =>
    unique_pair M (M.k0_ge_three.trans hk) (hlog k hk) (hm k hk) hs, ?_⟩
  have hn (k : ℕ) (_ : M.k0 ≤ k) : 0 ≤ M.supErr (g k) :=
    dist_nonneg.trans (hv (g k) 0 (by simp))
  have ht' := tendsto_of_second M rep (second_of_disks M hd hr) r g (transferOfRate M hp ht)
    (fun k hk => Dtr k _ hk (hm k hk).1.2.1) hlog hm hn
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [ht'.eventually_lt_const hε] with k hk x hx
  exact (hv (g k) x hx).trans_lt hk

theorem exists_unique_uniform
    {E : ℕ → Type} [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℝ (E k)]
    [∀ k, CompleteSpace (E k)] {C p m B : ℝ} {G : ℂ → ℂ}
    (D : ∀ k, M.k0 ≤ k → HilbertImage M k (E k))
    (Dtr : ∀ k g, M.k0 ≤ k → M.admissible k g → TraceData M k g m)
    (hlog : ∀ k, M.k0 ≤ k → M.logScale k = Real.log (k : ℝ))
    (rep : Represents M G)
    (hd : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ G (Metric.ball (x : ℂ) M.Y))
    (hr : ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Metric.ball (x : ℂ) M.Y, LocalRemainder G z B)
    (hp : 0 < p) (ht : RateEstimate M C p)
    (value : M.Fn → ℝ → ℝ)
    (hv : ∀ g x, x ∈ Icc (0:ℝ) 1 → dist (G x).re (value g x) ≤ M.supErr g) :
    ∃ (r : ℕ → ℝ) (g : ℕ → M.Fn),
      (∀ k, M.k0 ≤ k → IsLeastScale M k (r k) (g k)) ∧
      (∀ k, M.k0 ≤ k → ∀ s h, IsLeastScale M k s h → r k = s ∧ g k = h) ∧
      TendstoUniformlyOn (fun k => value (g k)) (fun x => (G x).re) atTop (Icc 0 1) := by
  exact exists_unique_uniform_of_point M D
    (fun k g hk hg => point_of_trace M (Dtr k g hk hg)) hlog rep hd hr hp ht value hv

end TetrationEnergy.RealScale
