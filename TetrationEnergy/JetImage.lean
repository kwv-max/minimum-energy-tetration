import TetrationEnergy.SobolevJets
import TetrationEnergy.UniformLimit

/-! 가중 도함수와 모형을 연결한다. 닫힘, 볼록성, 점 추정은 입력으로 받지 않는다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set RealScale
variable {k : ℕ}

def diag (a : Fin k → ℝ) : Space k →L[ℝ] Space k where
  toFun u := WithLp.toLp 2 (fun i => a i • u i)
  map_add' := by
    intro x y
    ext i : 1
    exact smul_add (a i) (x i) (y i)
  map_smul' := by
    intro r x
    ext i : 1
    exact smul_comm (a i) r (x i)
  cont := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin k => H)).comp
    exact continuous_pi fun i => (continuous_const (y := a i)).smul (PiLp.continuous_apply 2 (fun _ : Fin k => H) i)

theorem undo (a : Fin k → ℝ) (ha : ∀ i, a i ≠ 0) (u : Space k) :
    diag (fun i => (a i)⁻¹) (diag a u) = u := by
  ext i : 1
  exact inv_smul_smul₀ (ha i) (u i)

theorem diag_image (a : Fin k → ℝ) (ha : ∀ i, a i ≠ 0) (L : ℝ) :
    diag a '' Admissible k L = (diag (fun i => (a i)⁻¹)) ⁻¹' Admissible k L := by
  ext v
  constructor
  · rintro ⟨u,hu,rfl⟩
    simpa only [mem_preimage, undo a ha] using (show u ∈ Admissible k L from hu)
  · intro h
    refine ⟨_, h, ?_⟩
    ext i : 1
    exact smul_inv_smul₀ (ha i) (v i)

def weights (k : ℕ) (r : ℝ) (i : Fin k) :=
  ((↑(i.val+1) : ℝ)^2 / ((i.val+1).factorial : ℝ)) * (r⁻¹)^(i.val+1)

theorem weights_pos {r : ℝ} (hr : 0 < r) (i : Fin k) : 0 < weights k r i := by
  unfold weights
  positivity

theorem weighted_closed (L : ℝ) {r : ℝ} (hr : 0 < r) :
    IsClosed (diag (weights k r) '' Admissible k L) := by
  rw [diag_image _ (fun i => (weights_pos hr i).ne')]
  exact (closed_admissible _ _).preimage (ContinuousLinearMap.continuous _)

theorem weighted_convex (L r : ℝ) :
    Convex ℝ (diag (weights k r) '' Admissible k L) :=
  (convex_admissible k L).linear_image (diag (weights k r)).toLinearMap

variable (M : RealMultiOrderModel ℝ)

/-- 원래 함수와 미분 튜플 사이의 동일시. 허용집합의 양방향 대응은 별도 검증 대상이다. -/
structure Realization (k : ℕ) (L m : ℝ) where
  jets : M.Fn → Space k
  range_eq : jets '' {g | M.admissible k g} = Admissible k L
  norm_eq : ∀ g, M.admissible k g → ∀ i : ℕ, i < k →
    M.derivNorm g (i+1) = ‖entry k i (jets g)‖ / ((i+1).factorial : ℝ)
  point_eq : ∀ g, M.admissible k g → ∀ i : ℕ, i+1 < k →
    M.taylorCoeff g (i+1) = |traceAt k i m (jets g)| / ((i+1).factorial : ℝ) * M.Y^(i+1)

variable {L m : ℝ}

theorem weighted_energy (R : Realization M k L m) (r : ℝ) (hr : 0 < r) (g : M.Fn)
    (hg : M.admissible k g) :
    M.quadEnergy k r g = ‖diag (weights k r) (R.jets g)‖^2 := by
  rw [quadEnergy_eq, PiLp.norm_sq_eq_of_L2, Finset.sum_range]
  apply Finset.sum_congr rfl
  intro i _
  rw [R.norm_eq g hg i.val i.isLt]
  have he : entry k i.val (R.jets g) = (R.jets g) i := by
    rw [entry, dif_pos i.isLt]
    rfl
  rw [he]
  change _ = ‖weights k r i • (R.jets g) i‖ ^ 2
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (weights_pos hr i)]
  unfold weights
  ring

def hilbert (R : Realization M k L m) : HilbertImage M k (Space k) where
  J r g := diag (weights k r) (R.jets g)
  energy := weighted_energy M R
  closed r hr := by
    rw [show (fun g => diag (weights k r) (R.jets g)) = diag (weights k r) ∘ R.jets from rfl,
      Set.image_comp, R.range_eq]
    exact weighted_closed L hr
  convex r _ := by
    rw [show (fun g => diag (weights k r) (R.jets g)) = diag (weights k r) ∘ R.jets from rfl,
      Set.image_comp, R.range_eq]
    exact weighted_convex L r
  nonzero g hg := by
    intro h
    have h₁ : R.jets g ∈ Admissible k L := R.range_eq ▸ ⟨g, hg, rfl⟩
    have he := undo (weights k 1) (fun i => (weights_pos zero_lt_one i).ne') (R.jets g)
    rw [h, map_zero] at he
    exact excludes_zero k L (he.symm ▸ h₁)

theorem point (R : Realization M k L m) {g : M.Fn} (hg : M.admissible k g) :
    M.PointBound k g := by
  intro j hj hjk
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [← RealMultiOrderModel.pow_eq_rec M.Y (i+1+1), ← RealMultiOrderModel.pow_eq_rec M.Y (i+1),
    power_eq, power_eq, RealScale.cast_eq, R.point_eq g hg i hjk, R.norm_eq g hg i (by omega),
    R.norm_eq g hg (i+1) hjk]
  have hy : 0 < M.Y := M.Y_pos
  have ht := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (trace_bound (R.jets g) i m)
      (by positivity : (0:ℝ) ≤ ((i+1).factorial:ℝ))) (pow_pos hy (i+1)).le
  apply ht.trans
  change _ ≤ _ * M.Y ^ (i+1) + M.invY * ((↑(i+1+1) : ℝ) *
    (‖entry k (i+1) (R.jets g)‖ / ((i+1+1).factorial : ℝ) * M.Y ^ (i+1+1)))
  have hi : M.invY = M.Y⁻¹ := by
    rw [← show M.invY⁻¹ = M.Y from M.inv_Y_eq, inv_inv]
  rw [hi, Nat.factorial_succ (i+1), Nat.cast_mul, pow_succ M.Y (i+1)]
  apply le_of_eq
  have h : (↑(i+1+1) : ℝ) ≠ 0 := by positivity
  field_simp

theorem exists_unique (R : Realization M k L m) (hk : 3 ≤ k)
    (hlog : M.logScale k = Real.log k) :
    ∃ r g, IsLeastScale M k r g ∧ ∀ s h, IsLeastScale M k s h → r = s ∧ g = h := by
  obtain ⟨r,g,hg⟩ := exists_leastScale M (hilbert M R) hk
  exact ⟨r,g,hg,fun _ _ hh => unique_pair M hk hlog hg hh⟩

end TetrationEnergy.Jets
