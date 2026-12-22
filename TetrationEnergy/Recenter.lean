import TetrationEnergy.EndpointDecay

/-! 최고 도함수에 대한 테일러 나머지에서 중심 접합 오차의 지수 감쇠를 얻는다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set Metric Filter Topology Sector

variable {k : ℕ} {Y L m r : ℝ} {u : Space k}

def shiftError (u : Space k) (m t : ℝ) (z : ℂ) :=
  poly k (m:ℂ) (taylor u m) z - poly k (t:ℂ) (taylor u t) z

/-- 중심 이동에 필요한 L² 나머지. 차수별 지수 감쇠나 에너지 상한을 가정하지 않는다. -/
def TaylorShift (m : ℝ) : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ u : Space k, Weak u → ∀ t : ℝ, t = 0 ∨ t = 1 →
    ∀ (z : ℂ) (r : ℝ), ‖z-(m:ℂ)‖ ≤ r → ‖z-(t:ℂ)‖ ≤ r →
    ‖shiftError u m t z‖ ≤ ‖entry k (k-1) u‖ / ((k-1).factorial : ℝ) * r^(k-1)

theorem shift_decay_of_bound (hy : 0 < Y) (hr : Y/2 ≤ r)
    (hk : 3 ≤ k) (he : energy Y⁻¹ u ≤ (Real.log k)^2)
    {t : ℝ} {z : ℂ} (hs : ‖shiftError u m t z‖ ≤
      ‖entry k (k-1) u‖ / ((k-1).factorial : ℝ) * r^(k-1)) :
    ‖shiftError u m t z‖ ≤ rawBudget Y * Real.log k / Real.exp (k * Real.log (Y/r)) := by
  have hr0 : 0 < r := by linarith
  have ha := (Finset.single_le_sum (f := major u Y) (s := Finset.range k)
    (fun i _ => by unfold major normal; positivity)
    (Finset.mem_range.mpr (by omega : k-1 < k))).trans (sum_major hy u hk he)
  have hR : 2 ≤ r * rawBudget Y := by
    apply le_trans _ (mul_le_mul_of_nonneg_right hr (by unfold rawBudget; positivity))
    unfold rawBudget
    field_simp
    nlinarith
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))
  apply hs.trans
  rw [le_div_iff₀ (Real.exp_pos _),Real.exp_nat_mul,Real.exp_log (by positivity)]
  apply le_of_mul_le_mul_left _ hr0
  calc
    _ = major u Y (k-1) := by
      generalize hk' : k-1 = j
      rw [show (Y/r)^k = (Y/r)^(j+1) by congr 1; omega,major,normal,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,
        div_pow,pow_succ r]
      field_simp
    _ ≤ 2*Real.log k := ha
    _ ≤ _ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hR hlog

theorem shift_decay (hy : 0 < Y) (hr : Y/2 ≤ r)
    (hk : 3 ≤ k) (he : energy Y⁻¹ u ≤ (Real.log k)^2)
    (hs : TaylorShift m) (hu : Weak u) {t : ℝ} (ht : t = 0 ∨ t = 1)
    {z : ℂ} (hm : ‖z-(m:ℂ)‖ ≤ r) (hz : ‖z-(t:ℂ)‖ ≤ r) :
    ‖shiftError u m t z‖ ≤ rawBudget Y * Real.log k / Real.exp (k * Real.log (Y/r)) := by
  exact shift_decay_of_bound hy hr hk he (hs k hk u hu t ht z r hm hz)

private lemma combine {x y a b : ℂ} {R M : ℝ} (hx : ‖x‖ ≤ R) (hy : ‖y‖ ≤ R)
    (ha : ‖a‖ ≤ M) (hb : 0 ≤ R) (h : b = x - a*y) :
    ‖b‖ ≤ R + M*R := by
  rw [h]
  apply (norm_sub_le _ _).trans
  rw [norm_mul]
  exact add_le_add hx ((mul_le_mul_of_nonneg_left hy (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_right ha hb))

private def near (Y L m : ℝ) : Set ℂ :=
  {z | z ∈ lens Y L m ∧ ‖z‖ < Y ∧ ‖expMap L z - 1‖ < Y}

private lemma near_ball (hr : 0 < r) (h0 : 0 ∈ lens r L m) :
    ∃ R > 0, closedBall 0 R ⊆ near r L m := by
  have hop : IsOpen (near r L m) := by
    unfold near
    simp only [setOf_and,setOf_mem_eq]
    exact (lens_open _ _ _).inter ((isOpen_lt continuous_norm continuous_const).inter
      (isOpen_lt (by unfold expMap; fun_prop) continuous_const))
  exact nhds_basis_closedBall.mem_iff.mp (hop.mem_nhds (show 0 ∈ near r L m from
    ⟨h0,by simpa using hr,by simpa [expMap] using hr⟩))

private lemma both_bounds (hy : 0 < Y) (hr : Y/2 ≤ r) (hr' : r < Y)
    (hk : 3 ≤ k) (he : energy Y⁻¹ u ≤ (Real.log k)^2)
    (hs : TaylorShift m) (hu : Weak u) {z : ℂ} (hz : z ∈ near r L m) :
    ‖endpointError u L z‖ ≤ cost Y L m * Real.log k ∧
    ‖defect k (m:ℂ) (taylor u m) L z - endpointError u L z‖ ≤
      cost Y L m * Real.log k / Real.exp (k * Real.log (Y/r)) := by
  obtain ⟨⟨h₁,h₂⟩,h₃,h₄⟩ := hz
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))
  have hp : 0 ≤ rawBudget Y * Real.log k := by unfold rawBudget; positivity
  have hM : ‖(L:ℂ)*expMap L z‖ ≤ |L| * (Y + ‖(m:ℂ)‖) := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left ((norm_le_norm_sub_add _ (m:ℂ)).trans
      (add_le_add (h₂.trans hr').le le_rfl)) (abs_nonneg _)
  have hz0 : ‖z-((0:ℝ):ℂ)‖ ≤ r := by simpa using h₃.le
  have hz1 : ‖expMap L z-((1:ℝ):ℂ)‖ ≤ r := by simpa using h₄.le
  constructor
  · have hb (t : ℝ) {w : ℂ} (hw : ‖w-(t:ℂ)‖ ≤ r) :=
      (poly_bound (hw.trans hr'.le) k (taylor u t)).trans (polynomial_bound hy u hk he t)
    apply (combine (b := endpointError u L z) (hb 1 hz1) (hb 0 hz0) hM hp
      (by simp [endpointError])).trans
    exact le_of_eq (by unfold cost; ring)
  · have ha := shift_decay hy hr hk he hs hu (Or.inr rfl) h₂.le hz1
    have hb := shift_decay hy hr hk he hs hu (Or.inl rfl) h₁.le hz0
    apply (combine ha hb hM (div_nonneg hp (Real.exp_pos _).le) _).trans
    · exact le_of_eq (by unfold cost; ring)
    simp only [defect,endpointError,shiftError,Complex.ofReal_one,Complex.ofReal_zero]
    ring


private lemma two_rates {A a b δ : ℝ} (ha : 0 ≤ A) (h₁ : δ+δ ≤ a) (h₂ : δ+δ ≤ b)
    (hk : 2 ≤ Real.exp (k*δ)) :
    A / Real.exp (k*a) + A / Real.exp (k*b) ≤ A / Real.exp (k*δ) := by
  have aux (c : ℝ) (hc : δ+δ ≤ c) :
      A / Real.exp (k*c) ≤ A / Real.exp (k*δ) / 2 := by
    rw [div_div]
    apply div_le_div_of_nonneg_left ha (by positivity)
    apply (mul_le_mul_of_nonneg_left hk (Real.exp_pos _).le).trans
    rw [←Real.exp_add,←mul_add]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg _))
  linarith [aux a h₁,aux b h₂]

theorem seed_of_shift (hy : 0 < Y) (h0 : 0 ∈ lens Y L m) (hs : TaylorShift m) :
    0 ∈ good Y L m := by
  obtain ⟨r,hr,hr'⟩ := exists_between (max_lt (show Y/2 < Y by linarith)
    (max_lt h0.1 h0.2))
  obtain ⟨h₁,h₂⟩ := max_lt_iff.mp hr
  have hr0 : 0 < r := by linarith
  obtain ⟨R,hR,hn⟩ := near_ball hr0 (show 0 ∈ lens r L m from max_lt_iff.mp h₂)
  let δ := min (Real.log 2) (Real.log (Y/r)) / 2
  have hδ : 0 < δ := half_pos (lt_min (Real.log_pos (by norm_num))
    (Real.log_pos ((one_lt_div hr0).mpr hr')))
  have ht : Tendsto (fun k : ℕ => Real.exp (k*δ)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.atTop_mul_const hδ)
  refine ⟨R/2,half_pos hR,δ,hδ,?_⟩
  filter_upwards [eventually_ge_atTop 3,ht.eventually (eventually_ge_atTop 2)]
    with k hk he2 u hu he z hz
  have hb := fun w (hw : w ∈ closedBall (0:ℂ) R) =>
    both_bounds hy h₁.le hr' hk he hs hu.1 (hn hw)
  have ha := flat_decay (endpoint_diff u L) (fun _ hn => endpoint_flat hu hn) hR
    (fun w hw => (hb w (sphere_subset_closedBall hw)).1) hz
  have hc := (hb z (closedBall_subset_closedBall (half_le_self hR.le) hz)).2
  apply (norm_le_norm_sub_add _ (endpointError u L z)).trans
  apply (add_le_add hc ha).trans
  apply two_rates (cost_nonneg hy L m hk) _ _ he2
  · rw [show δ + δ = _ from add_halves _]
    exact min_le_right _ _
  · rw [show δ + δ = _ from add_halves _]
    exact min_le_left _ _

theorem jet_limit_of_shift {H D B : ℝ} {G : ℂ → ℂ} {N : ℕ}
    {a b : Corner Y L m} (hy : 0 < Y) (hl : 0 ≤ L)
    (hm : 0 ≤ m) (hπ : L*Y ≤ Real.pi) (h0 : 0 ∈ lens Y L m) (hh : 0 ≤ H)
    (C : Comparison Y L B G) (hs : TaylorShift m)
    (hd : Decomposition a b H D G N) :
    ∃ (r : ℕ → ℝ) (u : (k : ℕ) → Space k),
      (∀ k, 3 ≤ k → Minimizes L (r k) (u k)) ∧
      (∀ k, 3 ≤ k → ∀ (s : ℝ) (w : Space k), Minimizes L s w → r k = s ∧ u k = w) ∧
      TendstoUniformlyOn (fun k => primitive (u k)) (fun x => (G x).re) atTop (Icc 0 1) :=
  jet_limit_of_seed hy hl hm hπ h0 hh C (seed_of_shift hy h0 hs) hd

end TetrationEnergy.Jets
