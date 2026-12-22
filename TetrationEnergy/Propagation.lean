import TetrationEnergy.Annulus

/-! 접합점 한 근방에서 얻은 상계를 연결 영역의 임의의 콤팩트 집합에 전달한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set Metric Filter Topology Sector

def lens (Y L m : ℝ) : Set ℂ :=
  {z | ‖z-(m:ℂ)‖ < Y ∧ ‖expMap L z-(m:ℂ)‖ < Y}

theorem lens_open (Y L m : ℝ) : IsOpen (lens Y L m) := by
  unfold lens expMap
  exact (isOpen_lt (by fun_prop : Continuous (fun z : ℂ => ‖z-(m:ℂ)‖)) continuous_const).inter
    (isOpen_lt (by fun_prop : Continuous (fun z : ℂ => ‖Complex.exp (L*z)-(m:ℂ)‖)) continuous_const)

def Small (Y L m : ℝ) (S : Set ℂ) : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ᶠ k : ℕ in atTop, ∀ u ∈ Admissible k L,
    energy Y⁻¹ u ≤ (Real.log k)^2 → ∀ z ∈ S,
    ‖defect k (m:ℂ) (taylor u m) L z‖ ≤ cost Y L m * Real.log k / Real.exp (k*b)

variable {Y L m : ℝ} {S T : Set ℂ}

lemma Small.mono (ht : Small Y L m T) (h : S ⊆ T) : Small Y L m S := by
  obtain ⟨b,hb,hk⟩ := ht
  refine ⟨b,hb,?_⟩
  filter_upwards [hk] with k hp u hu he z hz
  exact hp u hu he z (h hz)

lemma cost_nonneg (hy : 0 < Y) (L m : ℝ) {k : ℕ} (hk : 3 ≤ k) :
    0 ≤ cost Y L m * Real.log k := by
  have h := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))
  unfold cost rawBudget
  positivity

lemma Small.union (hy : 0 < Y) (hs : Small Y L m S) (ht : Small Y L m T) :
    Small Y L m (S ∪ T) := by
  obtain ⟨b,hb,hk⟩ := hs
  obtain ⟨c,hc,hj⟩ := ht
  refine ⟨min b c,lt_min hb hc,?_⟩
  filter_upwards [hk,hj,eventually_ge_atTop 3] with k hp hq h3 u hu he z hz
  rcases hz with h | h
  · exact (hp u hu he z h).trans (div_le_div_of_nonneg_left (cost_nonneg hy L m h3)
      (Real.exp_pos _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))))
  · exact (hq u hu he z h).trans (div_le_div_of_nonneg_left (cost_nonneg hy L m h3)
      (Real.exp_pos _) (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))))

lemma Small.expand {x : ℂ} {r ρ R : ℝ} (hy : 0 < Y) (hr : 0 < r)
    (hρ : 0 < ρ) (hR : ρ < R) (h : closedBall x R ⊆ lens Y L m)
    (hs : Small Y L m (closedBall x r)) : Small Y L m (closedBall x ρ) := by
  obtain ⟨b,hb,hk⟩ := hs
  have hR0 := hρ.trans hR
  obtain ⟨n,hn⟩ := exists_nat_gt (R / r / b)
  have hn0 : (0:ℝ) < n := lt_trans (by positivity) hn
  have hi : R ≤ r * Real.exp (n*b) := by
    rw [mul_comm, ← div_le_iff₀ hr]
    linarith [(div_lt_iff₀ hb).mp hn,Real.add_one_le_exp (n*b)]
  let δ := min b (Real.log (R/ρ) / n)
  have hl := Real.log_pos ((one_lt_div hρ).mpr hR)
  have ho : ρ * Real.exp (n*δ) ≤ R := by
    rw [mul_comm, ← le_div_iff₀ hρ]
    apply (Real.exp_le_exp.mpr (show (n:ℝ)*δ ≤ Real.log (R/ρ) from ?_)).trans
    · exact (Real.exp_log (by positivity)).le
    rw [mul_comm]
    exact (le_div_iff₀ hn0).mp (min_le_right _ _)
  refine ⟨δ,lt_min hb (div_pos hl hn0),?_⟩
  filter_upwards [hk,eventually_ge_atTop 3] with k hp h3 u hu he z hz
  apply Decay.annulus (defect_diff _ _ _ _) (cost_nonneg hy L m h3) hr hR0
    (show n ≠ 0 by exact_mod_cast hn0.ne') (min_le_left _ _) hi ho (hp u hu he) _ hz hR.le
  intro w hw
  obtain ⟨ha,hb'⟩ := h hw
  exact (defect_bound ha.le hb'.le (polynomial_bound hy u h3 he m)).trans
    (le_of_eq (by unfold cost; ring))

def good (Y L m : ℝ) : Set ℂ := {x | ∃ r > 0, Small Y L m (closedBall x r)}

private lemma spread {x y : ℂ} {r : ℝ} (h : Small Y L m (closedBall x r))
    (hy : dist y x < r) : y ∈ good Y L m := by
  refine ⟨r-dist y x,sub_pos.mpr hy,h.mono ?_⟩
  intro w hw
  exact mem_closedBall.mpr ((dist_triangle w y x).trans
    (by linarith [mem_closedBall.mp hw]))

theorem propagate {U K : Set ℂ} (hy : 0 < Y) (hc : IsPreconnected U)
    (hu : U ⊆ lens Y L m) (h0 : (U ∩ good Y L m).Nonempty)
    (hk : IsCompact K) (hs : K ⊆ U) : Small Y L m K := by
  have hop : IsOpen (good Y L m) := by
    apply isOpen_iff.mpr
    rintro x ⟨r,hr,h⟩
    exact ⟨r,hr, fun y hy' => spread h hy'⟩
  have hcl : closure (good Y L m) ∩ U ⊆ good Y L m := by
    rintro y ⟨h₁,h₂⟩
    obtain ⟨R,hR,hr⟩ := isOpen_iff.mp (lens_open Y L m) y (hu h₂)
    obtain ⟨x,⟨r,hpos,hx⟩,hd⟩ := mem_closure_iff.mp h₁ (R/4) (by positivity)
    apply spread (r := R/3) (x := x) _ (by linarith)
    apply hx.expand hy hpos (by positivity) (show R/3 < R/2 by linarith)
    intro w hw
    apply hr
    rw [dist_comm] at hd
    exact mem_ball.mpr ((dist_triangle w x y).trans_lt (by linarith [mem_closedBall.mp hw]))
  have sub := hc.subset_of_closure_inter_subset hop h0 hcl
  apply hk.induction_on (p := Small Y L m)
  · refine ⟨1,one_pos,Eventually.of_forall ?_⟩
    intro k u _ _ z hz
    exact hz.elim
  · exact fun _ _ h ht => ht.mono h
  · exact fun _ _ h h' => h.union hy h'
  · intro x hx
    obtain ⟨r,hr,h⟩ := sub (hs hx)
    exact ⟨closedBall x r,mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds _ hr),h⟩

end TetrationEnergy.Jets
