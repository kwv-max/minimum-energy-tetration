import TetrationEnergy.DirectBudget
import TetrationEnergy.Cylinder

/-! 접합식, 저차 모멘트, 두 모서리의 적분을 한 식으로 연결한다.
원통의 잔여정리와 바깥 호의 지수 감쇠는 아직 해석학적 입력이다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set RealScale Sector MeasureTheory Filter Topology

variable (Y : ℝ)
def cost (L m : ℝ) :=
  rawBudget Y + |L| * (Y + ‖(m:ℂ)‖) * rawBudget Y

/-- 한쪽 끝. 예상되는 지수 감쇠 상수 b와 장벽 계수 q는 독립적으로 고른다. -/
structure EndInfo (L m H : ℝ) where
  P : ℂ
  center : P.re = m
  height : |P.im| = Y
  s : ℝ
  radius : Radius L P s
  q : ℝ
  b : ℝ
  positive : 0 < q
  cap : q * (‖(L:ℂ)*P‖ * s^2) ≤ b
  cylinder : Cylinder
  cont : ContinuousOn cylinder.kernel (Icc 0 1)
  constants : 2*cylinder.C^5 ≤ H*q*((L:ℂ)*P).re*s^2

variable {Y} {L m H : ℝ} {k : ℕ}

def EndInfo.Outer (a : EndInfo Y L m H) (u : Space k) : Prop :=
  ∀ z ∈ wedge a.P ((L:ℂ)*a.P) a.s, ‖z-a.P‖ = |a.s| →
    ‖defect k (m:ℂ) (taylor u m) L z‖ ≤ cost Y L m * Real.log k / Real.exp (k*a.b)

def EndInfo.integral (a : EndInfo Y L m H) (u : Space k) : ℂ :=
  ∫ t in Icc (0:ℝ) 1, a.cylinder.kernel t *
    defect k (m:ℂ) (taylor u m) L (line a.P a.s t)

theorem end_bound (hy : 0 < Y) (u : Space k) (hk : 3 ≤ k) (hh : 0 ≤ H)
    (he : energy Y⁻¹ u ≤ (Real.log k)^2)
    (a : EndInfo Y L m H) (ho : a.Outer u) :
    ‖a.integral u‖ ≤ H * (cost Y L m * Real.log k) / k := by
  let E : Arc k L (taylor (u) m) (cost Y L m * Real.log k) H :=
    { P := a.P
      s := a.s
      q := a.q
      b := a.b
      B := rawBudget Y * Real.log k
      K := a.cylinder.kernel
      radius := a.radius
      pos := a.positive
      cap := a.cap
      size := by rw [a.height]; exact polynomial_bound hy u hk he m
      scale := by rw [a.height, a.center]; unfold cost; exact le_of_eq (by ring)
      outer := by rw [a.center]; exact ho
      continuous := a.cont
      kernel := fun t ht => (a.cylinder.estimate ht).trans
        (mul_le_mul_of_nonneg_right a.constants (sq_nonneg _)) }
  have h := residue_bound E (by omega) hh
  change ‖∫ t in Icc (0:ℝ) 1, a.cylinder.kernel t *
    defect k (a.P.re:ℂ) (taylor (u) m) L (line a.P a.s t)‖ ≤ _ at h
  rw [a.center] at h
  exact h

/-- 두 원통 적분으로의 실제 분해, 바깥 호 감쇠, 나머지 상한이 남은 입력이다. -/
def Representation (Y L m H D : ℝ) (G : ℂ → ℂ) (N : ℕ) : Prop :=
  ∀ k, N ≤ k → ∀ u ∈ Admissible k L, energy Y⁻¹ u ≤ (Real.log k)^2 →
    ∀ x ∈ Icc (0:ℝ) 1, ∃ (a b : EndInfo Y L m H) (e : ℂ),
      0 < a.P.im ∧ b.P.im < 0 ∧ a.Outer u ∧ b.Outer u ∧
      (↑(primitive u x) - G x = a.integral u + b.integral u + e) ∧
      ‖e‖ ≤ D * (Real.log k / k)

theorem uniform_error {D : ℝ} {G : ℂ → ℂ} {N : ℕ}
    (hy : 0 < Y) (hr : Representation Y L m H D G N) (hh : 0 ≤ H)
    (hk : 3 ≤ k) (hn : N ≤ k) {u : Space k} (hu : u ∈ Admissible k L)
    (he : energy Y⁻¹ u ≤ (Real.log k)^2) {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) :
    dist (G x).re (primitive u x) ≤ (2*H*cost Y L m + D) * (Real.log k / k) := by
  obtain ⟨a,b,e,_,_,ha,hb,hrep,herr⟩ := hr k hn u hu he x hx
  have h1 := end_bound hy u hk hh he a ha
  have h2 := end_bound hy u hk hh he b hb
  rw [dist_comm, Real.dist_eq]
  apply le_trans (show |primitive u x - (G x).re| ≤ ‖↑(primitive u x) - G x‖ from
    Complex.abs_re_le_norm (↑(primitive u x) - G x))
  rw [hrep]
  apply (norm_add_le _ _).trans
  exact (add_le_add ((norm_add_le _ _).trans (add_le_add h1 h2)) herr).trans (le_of_eq (by ring))

/-- 비교함수에 관한 해석학 입력. 4차 감쇠나 미리 주어진 에너지 상한은 요구하지 않는다. -/
structure Comparison (Y L B : ℝ) (G : ℂ → ℂ) : Prop where
  analytic : ∀ x ∈ Icc (0:ℝ) 1, DifferentiableOn ℂ G (Metric.ball (x:ℂ) Y)
  local_bound : ∀ x ∈ Icc (0:ℝ) 1, ∀ z ∈ Metric.ball (x:ℂ) Y, LocalRemainder G z B
  int : ∀ j, IntegrableOn (fun x : ℝ => ‖Disk.coeff G x j‖^2) (Icc 0 1)
  jets : ∀ k, 3 ≤ k → ∃ v ∈ Admissible k L,
    ∀ i, i < k → normal v i ^ 2 = ∫ x : ℝ in Icc 0 1, ‖Disk.coeff G x (i+1)‖^2

theorem competitor {G : ℂ → ℂ} {B : ℝ} (hy : 0 < Y) (C : Comparison Y L B G) :
    ∀ᶠ k : ℕ in atTop, ∃ v : Space k, Fits L Y⁻¹ v := by
  let A := (∫ x : ℝ in Icc 0 1, ‖Disk.coeff G x 1‖^2)*Y^2 + 4*Y^4*(2*B)^2
  have ht : Tendsto (fun k : ℕ => Real.log (k : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop (max 1 A))] with k hk hc
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hc
  obtain ⟨v,hv,hn⟩ := C.jets k hk
  have h := disk_energy (G := G) (B := 2*B) hy (fun x hx =>
    ⟨((C.analytic x hx).deriv Metric.isOpen_ball).deriv Metric.isOpen_ball,
      fun z hz => second_of_remainder (C.local_bound x hx z hz)⟩) C.int k (normal v) hn
  refine ⟨v,inv_pos.mpr hy,hv,?_⟩
  rw [energy_formula _ (inv_pos.mpr hy), scaledSum]
  simp only [inv_inv]
  rw [mul_pow (normal v 0),hn 0 (by omega)] at h
  exact h.trans (h₂.trans (le_self_pow₀ h₁ (by decide : (2:ℕ) ≠ 0)))

def Minimizes (L r : ℝ) (u : Space k) : Prop :=
  Fits L r u ∧ ∀ (s : ℝ) (v : Space k), Fits L s v → r ≤ s

/-- 원래 추상 모형이나 supErr 없이 L² 최소해의 원시함수를 직접 비교한다. -/
theorem jet_limit {D B : ℝ} {G : ℂ → ℂ} {N : ℕ}
    (hy : 0 < Y) (hh : 0 ≤ H) (C : Comparison Y L B G)
    (hr : Representation Y L m H D G N) :
    ∃ (r : ℕ → ℝ) (u : (k : ℕ) → Space k),
      (∀ k, 3 ≤ k → Minimizes L (r k) (u k)) ∧
      (∀ k, 3 ≤ k → ∀ (s : ℝ) (w : Space k), Minimizes L s w → r k = s ∧ u k = w) ∧
      TendstoUniformlyOn (fun k => primitive (u k)) (fun x => (G x).re) atTop (Icc 0 1) := by
  have allk : ∀ k, ∃ (r : ℝ) (u : Space k), 3 ≤ k → Minimizes L r u := by
    intro k
    by_cases hk : 3 ≤ k
    · obtain ⟨r,u,hu,hm,_⟩ := real_minimum L hk
      exact ⟨r,u,fun _ => ⟨hu,hm⟩⟩
    · exact ⟨1,0,fun h => (hk h).elim⟩
  choose r u hmin using allk
  refine ⟨r,u,hmin,?_,?_⟩
  · intro k hk s w hw
    have hm := hmin k hk
    have he := le_antisymm (hm.2 s w hw.1) (hw.2 _ _ hm.1)
    subst s
    exact ⟨rfl, unique_at_least hm.1 hw.1 hm.2⟩
  have ht : Tendsto (fun k : ℕ => (2*H*cost Y L m+D) * (Real.log k / k)) atTop (𝓝 0) := by
    simpa using (((isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1)).tendsto_div_nhds_zero.comp
      tendsto_natCast_atTop_atTop).const_mul (2*H*cost Y L m+D))
  refine Metric.tendstoUniformlyOn_iff.mpr ?_
  intro ε hε
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop N,competitor hy C,
    ht.eventually_lt_const hε] with k hk hn hv hsmall x hx
  obtain ⟨v,hv⟩ := hv
  have hm := hmin k hk
  have hle := hm.2 _ _ hv
  have hscale := (comparison k (normal (u k)) hm.1.1 hle).1
  have h0 : 0 < r k := hm.1.1
  have he : energy Y⁻¹ (u k) ≤ energy (r k) (u k) := by
    rw [energy_formula _ (inv_pos.mpr hy), energy_formula _ h0]
    apply le_of_mul_le_mul_left _ (pow_pos h0 2)
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0.le hle 2)
      (by unfold scaledSum; positivity)).trans hscale
  exact (uniform_error hy hr hh hk hn hm.1.2.1 (he.trans hm.1.2.2) hx).trans_lt hsmall

end TetrationEnergy.Jets
