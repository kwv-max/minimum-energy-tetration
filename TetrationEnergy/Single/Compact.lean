import TetrationEnergy.Single.Boundary
import TetrationEnergy.VerticalLimit

/-! Compactness and identification are separate. The hypothesis below
does not fix the subsequential limit, or assume stability of the gauge. -/
noncomputable section
namespace TetrationEnergy.Single
open Set Filter Topology
variable {L κ : ℝ} {N : Gauge} {D h : ℝ → ℝ}

def Lift (D h : ℝ → ℝ) : Prop :=
  ∃ (W : ℝ → ℂ) (f : ℂ → ℂ) (C : ℂ), f 0 = 0 ∧
    DifferentiableOn ℂ f (univ \ {0}) ∧
    (∀ z : ℂ, z ≠ 0 → ‖z‖ ≤ 1 → ‖f z‖^2 * ‖z‖ ≤ 1) ∧
    (∀ z : ℂ, 1 ≤ ‖z‖ → ‖f z‖^2 ≤ ‖z‖) ∧
    (∀ x ∈ Icc (0:ℝ) 1, W x ≠ 0 ∧ ↑(D x * h x) = C * f (W x))

theorem lift_identify (hd : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0) (ha : Lift D h)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : h x = D 0 * h 0 / D x := by
  obtain ⟨W,f,C,h0,hf,lo,hi,hw⟩ := ha
  obtain ⟨hz,he⟩ := hw 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨hz',he'⟩ := hw x hx
  rw [Vertical.cylinder_const h0 hf lo hi _ _ hz' hz, ← he] at he'
  rw [eq_div_iff (hd x hx),mul_comm]
  exact Complex.ofReal_injective he'

def CompactLift (L κ : ℝ) (N : Gauge) (D : ℝ → ℝ) : Prop :=
  ∀ (φ : ℕ → ℕ), Tendsto φ atTop atTop →
  ∀ (d : ∀ i, Data (φ i)), (∀ i, (d i).Glued L) →
  ∀ (c : ℕ → ℝ), (∀ i, 0 < c i) →
  ∀ B : ℝ, (∀ᶠ i in atTop, c i * N (φ i) (d i) ≤ B ∧ c i * cost κ (d i) ≤ B) →
    ∃ (ψ : ℕ → ℕ) (h : ℝ → ℝ), Tendsto ψ atTop atTop ∧ Lift D h ∧
      TendstoUniformlyOn (fun j x => c (ψ j) * (d (ψ j)).left x) h atTop (Icc 0 1)

theorem scaled_subsequence (hd : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0)
    (hc : CompactLift L κ N D) (φ : ℕ → ℕ) (hφ : Tendsto φ atTop atTop)
    (d : ∀ i, Data (φ i)) (hg : ∀ i, (d i).Glued L)
    (c : ℕ → ℝ) (hp : ∀ i, 0 < c i) (B : ℝ)
    (hb : ∀ᶠ i in atTop, c i * N (φ i) (d i) ≤ B ∧ c i * cost κ (d i) ≤ B)
    {a : ℝ} (ha : Tendsto c atTop (𝓝 a)) :
    ∃ ψ : ℕ → ℕ, Tendsto ψ atTop atTop ∧
      TendstoUniformlyOn (fun j x => c (ψ j) * (d (ψ j)).left x)
        (fun x => D 0 * a / D x) atTop (Icc 0 1) := by
  obtain ⟨ψ,H,hψ,hH,hU⟩ := hc φ hφ d hg c hp B hb
  have h0 := hU.tendsto_at (left_mem_Icc.mpr zero_le_one)
  simp [Data.left] at h0
  have he : H 0 = a := tendsto_nhds_unique h0 (ha.comp hψ)
  refine ⟨ψ,hψ, Metric.tendstoUniformlyOn_iff.mpr ?_⟩
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp hU ε hε] with j hj
  intro x hx
  simpa only [lift_identify hd hH hx,he] using hj x hx

def Stable (L κ : ℝ) (N : Gauge) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ d : Data n, d.Glued L → N n d ≤ C * cost κ d

theorem stability (hκ : 1 < κ) (hd : ∀ x ∈ Icc (0:ℝ) 1, D x ≠ 0)
    (hc : CompactLift L κ N D) (hs : WithInterval L κ N) :
    Stable L κ N := by
  obtain ⟨K,hK,hs⟩ := hs
  by_contra hf
  simp only [Stable,eventually_atTop] at hf
  push Not at hf
  have bad (i : ℕ) : ∃ n ≥ i, ∃ d : Data n, d.Glued L ∧
      ((i:ℝ)+1)*cost κ d < N n d := hf (i+1) (by positivity) i
  choose φ hφ d hg hbad using bad
  have ht : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have pos (i : ℕ) : 0 < cost κ (d i) := zero_lt_one.trans_le (cost_ge_one hκ _)
  have hn (i : ℕ) : 0 < N (φ i) (d i) :=
    lt_trans (mul_pos (by positivity) (pos i)) (hbad i)
  let c := fun i => (N (φ i) (d i))⁻¹
  have hp (i) : 0 < c i := inv_pos.mpr (hn i)
  have hc1 (i) : c i * N (φ i) (d i) = 1 := inv_mul_cancel₀ (hn i).ne'
  have bound (i : ℕ) : c i * cost κ (d i) ≤ 1/((i:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity)]
    calc
      _ = c i * (((i:ℝ)+1)*cost κ (d i)) := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left (hbad i).le (hp i).le).trans_eq (hc1 i)
  have hz : Tendsto (fun i => c i * cost κ (d i)) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      tendsto_one_div_add_atTop_nhds_zero_nat (fun i => (mul_pos (hp i) (pos i)).le) bound
  have hz' : Tendsto c atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hz (fun i => (hp i).le)
      (fun i => le_mul_of_one_le_right (hp i).le (cost_ge_one hκ _))
  obtain ⟨ψ,hψ,hu⟩ := scaled_subsequence hd hc φ ht d hg c hp 1 (by
    filter_upwards [hz.eventually (gt_mem_nhds zero_lt_one)] with i hi
    exact ⟨(hc1 i).le, hi.le⟩) hz'
  let ε := 1 / (4*K)
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨j,hj,hj',hj''⟩ := ((Metric.tendstoUniformlyOn_iff.mp hu ε hε).and
    (((hz.comp hψ).eventually (gt_mem_nhds hε)).and ((ht.comp hψ).eventually hs))).exists
  have hb (x : ℝ) (hx : x ∈ Icc (0:ℝ) 1) : |(d (ψ j)).left x| ≤ ε / c (ψ j) := by
    rw [le_div_iff₀ (hp _),mul_comm]
    have he := hj x hx
    simpa [Real.dist_eq,abs_mul,abs_of_pos (hp (ψ j))] using he.le
  have hi := mul_le_mul_of_nonneg_left (hj'' _ (hg (ψ j)) _ hb) (hp (ψ j)).le
  dsimp only [Function.comp_apply] at hi
  rw [hc1, mul_left_comm, mul_add, mul_div_cancel₀ _ (hp _).ne'] at hi
  change c (ψ j) * cost κ (d (ψ j)) < ε at hj'
  have hhalf : K * ε = 1/4 := by unfold ε; field_simp
  nlinarith [mul_lt_mul_of_pos_left hj' hK]

end TetrationEnergy.Single
