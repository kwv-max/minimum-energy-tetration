import TetrationEnergy.SeamBounds

/-! 실제 원시함수의 오차를 두 끝 적분과 네 개의 작은 항으로 분리한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Seam
open Set Sector MeasureTheory Jets Filter Topology

variable {k : ℕ} {Y L m C H β x : ℝ} {T : Set ℂ} {u : Space k}
  {A : Abel} {a b : Corner Y L m} {G : ℂ → ℂ}

def Cut.move (q : Cut A a b T C H x) (u : Space k) :=
  ((A.D x)⁻¹ * A.D q.y) * Pk u m q.y - Pk u m x

theorem Cut.move_bound (q : Cut A a b T C H x)
    {M : ℝ} (h : ∀ z ∈ T, ‖Jk u L m z‖ ≤ M) (hC : 0 ≤ C) (hM : 0 ≤ M) :
    ‖q.move u‖ ≤ C * M := by
  unfold move
  rcases q.select with hxy | ⟨hxy,hx,hg⟩
  · rw [hxy, inv_mul_cancel₀ q.base, one_mul,sub_self,norm_zero]
    exact mul_nonneg hC hM
  have h₀ : (A.D x)⁻¹ * A.D q.y * df L x = 1 := by
    rw [hxy,mul_assoc,hg.2,inv_mul_cancel₀ q.base]
  have e : (A.D x)⁻¹ * A.D q.y * Pk u m q.y - Pk u m x =
      ((A.D x)⁻¹ * A.D q.y) * Jk u L m x := by
    change _ = _ * (Pk u m (expMap L x) - df L x * Pk u m x)
    rw [mul_sub,← mul_assoc _ (df L x),h₀,one_mul,hxy]
  rw [e,norm_mul]
  exact (mul_le_mul_of_nonneg_right q.lift (norm_nonneg _)).trans
    (mul_le_mul_of_nonneg_left (h x hx) hC)

def Cut.error (q : Cut A a b T C H x) (u : Space k) :=
  q.bulk u - q.move u +
    (↑(primitive u x) - Pk u m x) +
    ((A.D x)⁻¹ * A.D 1) * (Pk u m 1 - (L:ℂ))

theorem Cut.exact (q : Cut A a b T C H x) (u : Space k)
    (hG : G x = (A.D x)⁻¹ * A.D 0) (h₀ : A.D 1 * (L:ℂ) = A.D 0) :
    ↑(primitive u x) - G x = a.integral q.c u + b.integral q.d u + q.error u := by
  unfold error move Pk
  rw [hG,← h₀]
  linear_combination q.identity u

theorem Cut.error_bound (q : Cut A a b T C H x)
    (hx : x ∈ unitI) (hu : u ∈ Admissible k L)
    (h : Estimates Y L m β T u) (hC : 0 ≤ C) :
    ‖q.error u‖ ≤ (1 + 3*C) * Size Y L m β k := by
  have hx' := h.1 x hx
  have h₀ := (norm_nonneg _).trans hx'
  have h₁ := h.1 1 (by simp [unitI])
  rw [primitive_one hu,Complex.ofReal_one] at h₁
  have hr := q.bulk_bound h.2 hC
  have hl := q.move_bound h.2 hC h₀
  rw [norm_sub_rev] at hx'
  unfold error
  apply (norm_add_le _ _).trans
  rw [norm_mul]
  apply (add_le_add ((norm_add_le _ _).trans
    (add_le_add ((norm_sub_le _ _).trans (add_le_add hr hl)) hx'))
    ((mul_le_mul_of_nonneg_right q.anchor (norm_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h₁ hC))).trans
  exact le_of_eq (by ring)

structure Charts (A : Abel) (a b : Corner Y L m) (G : ℂ → ℂ)
    (T : Set ℂ) (C H : ℝ) : Prop where
  upper : 0 < a.P.im
  lower : b.P.im < 0
  compact : IsCompact T
  inside : T ⊆ lens Y L m
  nonneg : 0 ≤ C
  positive : 0 ≤ H
  anchor : A.D 1 * (L:ℂ) = A.D 0
  normalized : ∀ x ∈ unitI, G x = (A.D x)⁻¹ * A.D 0
  cuts : ∀ x ∈ unitI, Nonempty (Cut A a b T C H x)

theorem Charts.exp_error (h : Charts A a b G T C H)
    (hy : 0 < Y) (hl : 0 ≤ L) (hm : m ∈ unitI) (hπ : L*Y ≤ Real.pi)
    (h0 : 0 ∈ lens Y L m) :
    ∃ β : ℝ, 0 < β ∧ ∀ᶠ k : ℕ in atTop, ∀ u ∈ Admissible k L,
      energy Y⁻¹ u ≤ (Real.log k)^2 → ∀ x ∈ unitI, ∀ q : Cut A a b T C H x,
      ↑(primitive u x) - G x = a.integral q.c u + b.integral q.d u + q.error u ∧
      ‖q.error u‖ ≤ (1 + 3*C) * Size Y L m β k := by
  obtain ⟨β,hβ,he⟩ := estimates hy hl hm hπ h0 h.compact h.inside
  refine ⟨β,hβ,?_⟩
  filter_upwards [he] with k hk u hu he x hx q
  exact ⟨q.exact u (h.normalized x hx) h.anchor,q.error_bound hx hu (hk u hu he) h.nonneg⟩


theorem Charts.decompose (h : Charts A a b G T C H)
    (hy : 0 < Y) (hl : 0 ≤ L) (hm : m ∈ unitI) (hπ : L*Y ≤ Real.pi)
    (h0 : 0 ∈ lens Y L m) :
    ∃ D N, Decomposition a b H D G N := by
  obtain ⟨β,hβ,he⟩ := h.exp_error hy hl hm hπ h0
  obtain ⟨n,hn⟩ := eventually_atTop.mp he
  refine ⟨(1+3*C)*(rawBudget Y + cost Y L m)/β,max n 3,h.upper,h.lower,?_⟩
  intro k hk u hu hE x hx
  obtain ⟨q⟩ := h.cuts x hx
  obtain ⟨hn',h3⟩ := max_le_iff.mp hk
  obtain ⟨hrep,herr⟩ := hn k hn' u hu hE x hx q
  refine ⟨q.c,q.d,q.error u,q.kernel_cont q.upper q.geom.edges.1 (Or.inl rfl),
    q.kernel_cont q.lower q.geom.edges.2.1 (Or.inr (Or.inl rfl)),q.up,q.down,hrep,herr.trans ?_⟩
  have hk0 : (0:ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hk1 := Real.log_nonneg (show (1:ℝ) ≤ k by exact_mod_cast (show 1 ≤ k by omega))
  have hC := h.nonneg
  have ha : 0 ≤ (rawBudget Y + cost Y L m)*Real.log k := by
    unfold cost rawBudget
    positivity
  unfold Size
  apply (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left ha (mul_pos hk0 hβ)
    (show k*β ≤ Real.exp (k*β) by linarith [Real.add_one_le_exp (k*β)]))
    (show 0 ≤ 1+3*C by positivity)).trans
  exact le_of_eq (by field_simp)

theorem Charts.jet_limit (h : Charts A a b G T C H)
    (hy : 0 < Y) (hl : 0 ≤ L) (hm : m ∈ unitI) (hπ : L*Y ≤ Real.pi)
    (h0 : 0 ∈ lens Y L m) {B : ℝ} (hc : Comparison Y L B G) :
    ∃ (r : ℕ → ℝ) (u : (k : ℕ) → Space k),
      (∀ k, 3 ≤ k → Minimizes L (r k) (u k)) ∧
      (∀ k, 3 ≤ k → ∀ (s : ℝ) (w : Space k), Minimizes L s w → r k = s ∧ u k = w) ∧
      TendstoUniformlyOn (fun k => primitive (u k)) (fun x => (G x).re) atTop (Icc 0 1) := by
  obtain ⟨D,N,hd⟩ := h.decompose hy hl hm hπ h0
  exact jet_limit_of_parts hy hl hm hπ h0 partsOnUnit h.positive hc hd

end TetrationEnergy.Seam
