import TetrationEnergy.Recenter

/-! 움직이는 전개 중심에 부분적분을 적용하면 마지막 적분만 남는다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set MeasureTheory Sector Filter Topology
open scoped RealInnerProductSpace

variable {k : ℕ} {u : Space k} {m t : ℝ}

def moment (u : Space k) (i : ℕ) (p : ℝ → ℂ) (t m : ℝ) :=
  ∫ x in t..m, p x * ↑(entry k i u x)

def factor (z : ℂ) (i : ℕ) (x : ℝ) := (z-x)^i / (i.factorial:ℂ)

def jetValue (u : Space k) (x : ℝ) : ℕ → ℝ
  | 0 => primitive u x
  | i+1 => traceAt k i x u

/-- 단위구간의 부분적분 공식. i=0일 때에는 상수 시험함수만 사용한다. -/
def PartsOnUnit : Prop :=
  ∀ (k : ℕ) (u : Space k), Weak u → ∀ i < k, ∀ (p q : ℝ → ℂ),
    (∀ x, HasDerivAt p (q x) x) → Continuous q → (i = 0 → q = 0) →
    ∀ t ∈ Icc (0:ℝ) 1, ∀ m ∈ Icc (0:ℝ) 1,
      p m * ↑(jetValue u m i) - p t * ↑(jetValue u t i) =
        moment u i p t m + if i = 0 then 0 else moment u (i-1) q t m

private lemma factor_deriv (z : ℂ) (i : ℕ) (x : ℝ) :
    HasDerivAt (factor z (i+1)) (-factor z i x) x := by
  have h := (((hasDerivAt_id' x).ofReal_comp.const_sub z).pow (i+1)).div_const
    ((i+1).factorial:ℂ)
  unfold factor
  convert h using 1 <;> try rfl
  simp only [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Nat.add_sub_cancel,
    Complex.ofReal_one]
  have hn : (i:ℂ)+1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero i)
  field_simp

private lemma term_eq (u : Space k) (z : ℂ) (i : ℕ) (x : ℝ) :
    taylor u x i * (z-x)^i = factor z i x * ↑(jetValue u x i) := by
  cases i with
  | zero => simp [taylor,factor,jetValue]
  | succ i => simp only [taylor,jetValue,factor,Complex.ofReal_div,Complex.ofReal_natCast]; ring

theorem transport (hp : PartsOnUnit) (hu : Weak u)
    (ht : t ∈ Icc (0:ℝ) 1) (hm : m ∈ Icc (0:ℝ) 1) (z : ℂ) (hk : 0 < k) :
    shiftError u m t z = moment u (k-1) (factor z (k-1)) t m := by
  let J : ℕ → ℂ := fun n => if n = 0 then 0 else moment u (n-1) (factor z (n-1)) t m
  unfold shiftError poly
  rw [← Finset.sum_sub_distrib]
  have hj : moment u (k-1) (factor z (k-1)) t m = J k - J 0 := by simp [J,hk.ne']
  rw [hj, ← Finset.sum_range_sub J]
  apply Finset.sum_congr rfl
  intro i hi
  rw [term_eq,term_eq]
  have h := hp k u hu i (Finset.mem_range.mp hi)
  cases i with
  | zero =>
    have he := h (factor z 0) 0 (fun x => by unfold factor; simpa using
      (hasDerivAt_const x (1:ℂ))) continuous_const (fun _ => rfl) t ht m hm
    simpa [J] using he
  | succ i =>
    have he := h (factor z (i+1)) (fun x => -factor z i x) (factor_deriv z i)
      (by unfold factor; fun_prop) (by simp) t ht m hm
    simpa [J,moment, neg_mul,intervalIntegral.integral_neg,sub_eq_add_neg] using he

private lemma l1_le (v : H) : (∫ x, ‖v x‖ ∂μ) ≤ ‖v‖ := by
  let w : H := (Lp.memLp v).norm.toLp _
  have hw : ‖w‖ ≤ ‖v‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [(Lp.memLp v).norm.coeFn_toLp] with x hx
    change ‖(Lp.memLp v).norm.toLp _ x‖ ≤ _
    rw [hx,norm_norm]
  have e : (∫ x, ‖v x‖ ∂μ) = ⟪oneH,w⟫ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [(Lp.memLp v).norm.coeFn_toLp,
      (memLp_const (μ := μ) (p := 2) (1:ℝ)).coeFn_toLp] with x hx hy
    unfold w oneH
    rw [Real.inner_apply,hx,hy,one_mul]
  rw [e]
  exact (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) norm_oneH).trans hw))


private lemma in_radius {z : ℂ} {r x : ℝ} (hm : ‖z-(m:ℂ)‖ ≤ r)
    (ht : ‖z-(t:ℂ)‖ ≤ r) (hx : x ∈ uIoc t m) : ‖z-(x:ℂ)‖ ≤ r := by
  have hr := (norm_nonneg _).trans hm
  apply le_of_sq_le_sq _ hr
  have ha := pow_le_pow_left₀ (norm_nonneg _) hm 2
  have hb := pow_le_pow_left₀ (norm_nonneg _) ht 2
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.ofReal_re,
    Complex.sub_im,Complex.ofReal_im] at ha hb ⊢
  rcases mem_uIcc.mp (uIoc_subset_uIcc hx) with h | h
  · by_cases hy : z.re ≤ x
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hy)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr (not_le.mp hy).le)]
  · by_cases hy : z.re ≤ x
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.2) (sub_nonneg.mpr hy)]
    · nlinarith [mul_nonneg (sub_nonneg.mpr h.1) (sub_nonneg.mpr (not_le.mp hy).le)]

theorem shift_bound (hp : PartsOnUnit) (hm : m ∈ Icc (0:ℝ) 1) (hk : 3 ≤ k)
    (hu : Weak u) (ht : t ∈ Icc (0:ℝ) 1) {z : ℂ} {r : ℝ}
    (hzm : ‖z-(m:ℂ)‖ ≤ r) (hzt : ‖z-(t:ℂ)‖ ≤ r) :
    ‖shiftError u m t z‖ ≤ ‖entry k (k-1) u‖ / ((k-1).factorial : ℝ) * r^(k-1) := by
  rw [transport hp hu ht hm z (by omega),moment,
    intervalIntegral.norm_integral_eq_norm_integral_uIoc]
  let v := entry k (k-1) u
  let C := r^(k-1) / ((k-1).factorial:ℝ)
  have hr := (norm_nonneg _).trans hzm
  have hc : 0 ≤ C := by unfold C; positivity
  have sub : uIoc t m ⊆ Icc (0:ℝ) 1 := by
    intro x hx
    rcases mem_uIcc.mp (uIoc_subset_uIcc hx) with h | h
    · exact ⟨ht.1.trans h.1,h.2.trans hm.2⟩
    · exact ⟨hm.1.trans h.1,h.2.trans ht.2⟩
  have hi : IntegrableOn (fun x => C * ‖v x‖) (Icc (0:ℝ) 1) :=
    ((Lp.memLp v).integrable (by norm_num)).norm.const_mul C
  apply (norm_integral_le_of_norm_le (hi.mono_set sub) _).trans
  · apply (setIntegral_mono_set hi (ae_of_all _ (fun x => mul_nonneg hc (norm_nonneg _)))
      (Filter.Eventually.of_forall (fun _ h => sub h))).trans
    rw [integral_const_mul]
    apply (mul_le_mul_of_nonneg_left (l1_le v) hc).trans
    exact le_of_eq (by unfold C v; ring)
  filter_upwards [ae_restrict_mem measurableSet_uIoc] with x hx
  rw [norm_mul,Complex.norm_real]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  rw [factor,norm_div,norm_pow,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (in_radius hzm hzt hx) _)
    (Nat.cast_nonneg _)


theorem shift_of_parts (hp : PartsOnUnit) (hm : m ∈ Icc (0:ℝ) 1) : TaylorShift m := by
  intro k hk u hu t ht z r hzm hzt
  exact shift_bound hp hm hk hu (by rcases ht with rfl | rfl <;> simp) hzm hzt

variable {Y L B D H₀ : ℝ} {G : ℂ → ℂ} {N : ℕ}

theorem outer_of_parts (a b : Corner Y L m) (hy : 0 < Y) (hl : 0 ≤ L)
    (hm : m ∈ Icc (0:ℝ) 1) (hπ : L*Y ≤ Real.pi)
    (h0 : 0 ∈ lens Y L m) (hp : PartsOnUnit) :
    Small Y L m (rim a.P L a.s ∪ rim b.P L b.s) :=
  outer_decay a b hy hl hm.1 hπ h0 (seed_of_shift hy h0 (shift_of_parts hp hm))

theorem error_of_parts {a b : Corner Y L m} (hy : 0 < Y) (hl : 0 ≤ L)
    (hm : m ∈ Icc (0:ℝ) 1) (hπ : L*Y ≤ Real.pi)
    (h0 : 0 ∈ lens Y L m) (hp : PartsOnUnit) (hh : 0 ≤ H₀)
    (hd : Decomposition a b H₀ D G N) :
    ∃ C : ℝ, ∀ᶠ k : ℕ in atTop, ∀ u ∈ Admissible k L, energy Y⁻¹ u ≤ (Real.log k)^2 →
      ∀ x ∈ Icc (0:ℝ) 1, dist (G x).re (primitive u x) ≤ C * (Real.log k / k) := by
  obtain ⟨H',hh',n,hr⟩ := representation_of_seed hy hl hm.1 hπ h0 hh
    (seed_of_shift hy h0 (shift_of_parts hp hm)) hd
  refine ⟨2*H'*cost Y L m + D,?_⟩
  filter_upwards [eventually_ge_atTop 3,eventually_ge_atTop n] with k hk hn u hu he x hx
  exact uniform_error hy hr hh' hk hn hu he hx

theorem jet_limit_of_parts {a b : Corner Y L m} (hy : 0 < Y) (hl : 0 ≤ L)
    (hm : m ∈ Icc (0:ℝ) 1) (hπ : L*Y ≤ Real.pi)
    (h0 : 0 ∈ lens Y L m) (hp : PartsOnUnit) (hh : 0 ≤ H₀)
    (C : Comparison Y L B G) (hd : Decomposition a b H₀ D G N) :
    ∃ (r : ℕ → ℝ) (u : (k : ℕ) → Space k),
      (∀ k, 3 ≤ k → Minimizes L (r k) (u k)) ∧
      (∀ k, 3 ≤ k → ∀ (s : ℝ) (w : Space k), Minimizes L s w → r k = s ∧ u k = w) ∧
      TendstoUniformlyOn (fun k => primitive (u k)) (fun x => (G x).re) atTop (Icc 0 1) :=
  jet_limit_of_shift hy hl hm.1 hπ h0 hh C (shift_of_parts hp hm) hd

end TetrationEnergy.Jets
