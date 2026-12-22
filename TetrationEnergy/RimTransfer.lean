import TetrationEnergy.Lens

/-! 고정된 두 경로와 원통 상한으로부터 장벽 상수와 감쇠율을 나중에 선택한다. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Jets
open Set Metric Sector Filter Topology MeasureTheory

structure Corner (Y L m : ℝ) where
  P : ℂ
  center : P.re = m
  height : |P.im| = Y
  s : ℝ
  spare : Radius L P (2*s)

variable {Y L m H D B : ℝ} {k N : ℕ} {G : ℂ → ℂ}

theorem Corner.radius (a : Corner Y L m) : Radius L a.P a.s := by
  have h := a.spare
  have hs : |a.s| ≤ |2*a.s| := by
    rw [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
    linarith [abs_nonneg a.s]
  exact ⟨h.fixed,h.positive,by linarith [h.inward],
    (mul_le_mul_of_nonneg_left hs (abs_nonneg _)).trans h.small,
    (mul_le_mul_of_nonneg_left hs (norm_nonneg _)).trans h.first,
    (mul_le_mul_of_nonneg_left hs (by positivity)).trans h.second⟩

def Corner.weight (a : Corner Y L m) := ‖(L:ℂ)*a.P‖ * a.s^2

def Corner.integral (a : Corner Y L m) (c : Cylinder) (u : Space k) : ℂ :=
  ∫ t in Icc (0:ℝ) 1, c.kernel t *
    defect k (m:ℂ) (taylor u m) L (line a.P a.s t)

/-- 원통과 나머지에 대한 분해식. 경로는 고정하고 원통 자료는 x,k,u에 따라 바뀌어도 된다. -/
def Decomposition (a b : Corner Y L m) (H D : ℝ) (G : ℂ → ℂ) (N : ℕ) : Prop :=
  0 < a.P.im ∧ b.P.im < 0 ∧
  ∀ k, N ≤ k → ∀ u ∈ Admissible k L, energy Y⁻¹ u ≤ (Real.log k)^2 →
    ∀ x ∈ Icc (0:ℝ) 1, ∃ (c d : Cylinder) (e : ℂ),
      ContinuousOn c.kernel (Icc 0 1) ∧ ContinuousOn d.kernel (Icc 0 1) ∧
      2*c.C^5 ≤ H*((L:ℂ)*a.P).re*a.s^2 ∧ 2*d.C^5 ≤ H*((L:ℂ)*b.P).re*b.s^2 ∧
      (↑(primitive u x) - G x = a.integral c u + b.integral d u + e) ∧
      ‖e‖ ≤ D * (Real.log k / k)

private def Corner.endInfo (a : Corner Y L m) (c : Cylinder)
    (hc : ContinuousOn c.kernel (Icc 0 1)) (h : 2*c.C^5 ≤ H*((L:ℂ)*a.P).re*a.s^2)
    {q β : ℝ} (hq : 0 < q) (hβ : q*a.weight ≤ β) : EndInfo Y L m (H/q) where
  P := a.P
  center := a.center
  height := a.height
  s := a.s
  radius := a.radius
  q := q
  b := β
  positive := hq
  cap := hβ
  cylinder := c
  cont := hc
  constants := by rw [div_mul_cancel₀ _ hq.ne']; exact h

theorem outer_decay (a b : Corner Y L m) (hy : 0 < Y) (hl : 0 ≤ L)
    (hm : 0 ≤ m) (hπ : L*Y ≤ Real.pi) (h0 : 0 ∈ lens Y L m)
    (seed : 0 ∈ good Y L m) :
    Small Y L m (rim a.P L a.s ∪ rim b.P L b.s) :=
  propagate hy (lens_connected hl hm hπ h0) (Subset.refl _) ⟨0,h0,seed⟩
    ((rim_compact _ _ _).union (rim_compact _ _ _))
    (union_subset (rim_inside a.spare a.center a.height) (rim_inside b.spare b.center b.height))

theorem representation_of_seed {a b : Corner Y L m} (hy : 0 < Y) (hl : 0 ≤ L)
    (hm : 0 ≤ m) (hπ : L*Y ≤ Real.pi) (h0 : 0 ∈ lens Y L m) (hh : 0 ≤ H)
    (seed : 0 ∈ good Y L m) (hd : Decomposition a b H D G N) :
    ∃ H' : ℝ, 0 ≤ H' ∧ ∃ N', Representation Y L m H' D G N' := by
  obtain ⟨β,hβ,hk⟩ := outer_decay a b hy hl hm hπ h0 seed
  obtain ⟨n,hn⟩ := eventually_atTop.1 hk
  let W := 1 + a.weight + b.weight
  have ha : 0 ≤ a.weight := by unfold Corner.weight; positivity
  have hb : 0 ≤ b.weight := by unfold Corner.weight; positivity
  have hw : 0 < W := by unfold W; positivity
  let q := β / W
  have hq := div_pos hβ hw
  have cap (w : ℝ) (hw' : w ≤ W) : q*w ≤ β :=
    (mul_le_mul_of_nonneg_left hw' hq.le).trans (div_mul_cancel₀ _ hw.ne').le
  refine ⟨H/q,div_nonneg hh hq.le,max n N,?_⟩
  intro k hk' u hu he x hx
  obtain ⟨hn',hN⟩ := max_le_iff.mp hk'
  obtain ⟨c,d,e,hc,hd',hc₁,hd₁,hrep,herr⟩ := hd.2.2 k hN u hu he x hx
  have hp := hn k hn' u hu he
  refine ⟨a.endInfo c hc hc₁ hq (cap a.weight (by unfold W; linarith)),
    b.endInfo d hd' hd₁ hq (cap b.weight (by unfold W; linarith)),
    e,hd.1,hd.2.1,?_,?_,hrep,herr⟩
  · intro z hz h
    exact hp z (Or.inl ⟨hz,mem_sphere.mpr ((dist_eq_norm _ _).trans h)⟩)
  · intro z hz h
    exact hp z (Or.inr ⟨hz,mem_sphere.mpr ((dist_eq_norm _ _).trans h)⟩)

theorem jet_limit_of_seed {a b : Corner Y L m} (hy : 0 < Y) (hl : 0 ≤ L)
    (hm : 0 ≤ m) (hπ : L*Y ≤ Real.pi) (h0 : 0 ∈ lens Y L m) (hh : 0 ≤ H)
    (C : Comparison Y L B G) (seed : 0 ∈ good Y L m)
    (hd : Decomposition a b H D G N) :
    ∃ (r : ℕ → ℝ) (u : (k : ℕ) → Space k),
      (∀ k, 3 ≤ k → Minimizes L (r k) (u k)) ∧
      (∀ k, 3 ≤ k → ∀ (s : ℝ) (w : Space k), Minimizes L s w → r k = s ∧ u k = w) ∧
      TendstoUniformlyOn (fun k => primitive (u k)) (fun x => (G x).re) atTop (Icc 0 1) := by
  obtain ⟨H',hh',N',hr⟩ := representation_of_seed hy hl hm hπ h0 hh seed hd
  exact jet_limit hy hh' C hr

end TetrationEnergy.Jets
