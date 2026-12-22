import TetrationEnergy.Transport
import Mathlib.Analysis.Complex.RemovableSingularity

/-! 대응하는 두 변의 방향을 반대로 잡은 경계 적분. -/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Seam
open Set Sector MeasureTheory Filter Topology

abbrev unitI := Icc (0:ℝ) 1
def df (L : ℝ) (z : ℂ) := (L:ℂ) * expMap L z

structure Edge where
  z : ℝ → ℂ
  τ : ℝ → ℂ
  cont : ContinuousOn z unitI
  speed : ContinuousOn τ unitI

def Edge.density (p : Edge) (L : ℝ) (F : ℂ → ℂ) (t : ℝ) :=
  p.τ t * (df L (p.z t) * F (expMap L (p.z t)) - F (p.z t))

def Edge.pair (p : Edge) (L : ℝ) (F : ℂ → ℂ) :=
  ∫ t in unitI, p.density L F t

def Edge.On (p : Edge) (L : ℝ) (S : Set ℂ) :=
  ∀ t ∈ unitI, p.z t ∈ S ∧ expMap L (p.z t) ∈ S

structure Loop where
  top : Edge
  bot : Edge
  mid : Edge

def Loop.On (c : Loop) (L : ℝ) (S : Set ℂ) :=
  c.top.On L S ∧ c.bot.On L S ∧ c.mid.On L S

def Loop.integral (c : Loop) (L : ℝ) (F : ℂ → ℂ) :=
  c.top.pair L F + c.bot.pair L F + c.mid.pair L F

def normC := (2 * (Real.pi:ℂ) * Complex.I)⁻¹
def pole (y z : ℂ) := normC / (z-y)

variable {L : ℝ} {S : Set ℂ} {c : Loop} {p : Edge}
  {F K R : ℂ → ℂ} {a b y : ℂ}

lemma Edge.cont_density (hp : p.On L S) (h : ContinuousOn F S) :
    ContinuousOn (p.density L F) unitI := by
  have hf : Continuous (expMap L) := by unfold expMap; fun_prop
  have hd : Continuous (df L) := by unfold df; fun_prop
  exact p.speed.mul (((hd.comp_continuousOn p.cont).mul
    (h.comp (hf.comp_continuousOn p.cont) (fun t ht => (hp t ht).2))).sub
    (h.comp p.cont (fun t ht => (hp t ht).1)))

lemma Edge.split (hp : p.On L S) (hR : ContinuousOn R S)
    (hy : y ∉ S) (h1 : (1:ℂ) ∉ S)
    (h : ∀ z ∈ S, F z = R z + a * pole y z - b * pole 1 z) :
    p.pair L F = p.pair L R + a * p.pair L (pole y) - b * p.pair L (pole 1) := by
  have hP (v : ℂ) (hv : v ∉ S) : ContinuousOn (pole v) S :=
    continuousOn_const.div (continuousOn_id.sub continuousOn_const)
      (fun z hz => sub_ne_zero.mpr (ne_of_mem_of_not_mem hz hv))
  have hR' := (Edge.cont_density hp hR).integrableOn_Icc (μ := volume)
  have hA := ((Edge.cont_density hp (hP y hy)).integrableOn_Icc (μ := volume)).const_mul a
  have hB := ((Edge.cont_density hp (hP 1 h1)).integrableOn_Icc (μ := volume)).const_mul b
  unfold pair
  rw [← integral_const_mul,← integral_const_mul,← integral_add hR' hA,
    ← integral_sub (f := fun t => p.density L R t + a * p.density L (pole y) t)
      (hR'.add hA) hB]
  apply setIntegral_congr_fun measurableSet_Icc
  intro t ht
  simp only [density,h _ (hp t ht).1,h _ (hp t ht).2]
  ring

/-- S는 경계가 놓인 집합, U는 채운 영역. 영적분과 감김수는 경로 자체의 조건이다. -/
structure Geometry (c : Loop) (L : ℝ) (S U : Set ℂ) (y : ℂ) : Prop where
  edges : c.On L S
  sub : S ⊆ U
  away : y ∉ S
  refAway : (1:ℂ) ∉ S
  cauchy : ∀ R : ℂ → ℂ, ContinuousOn R U → DifferentiableOn ℂ R (interior U) →
    c.integral L R = 0
  index : c.integral L (pole y) = 1
  refIndex : c.integral L (pole 1) = 1

variable {U : Set ℂ}

/-- 주어진 밀도에서 두 단순극을 뺀 나머지가 경계까지 연속인 정칙함수로 연장된다. -/
def Regular (S U : Set ℂ) (K : ℂ → ℂ) (y a b : ℂ) :=
  ∃ R : ℂ → ℂ, ContinuousOn R U ∧ DifferentiableOn ℂ R (interior U) ∧
    ∀ z ∈ S, K z = R z + a * pole y z - b * pole 1 z

lemma Geometry.residues (g : Geometry c L S U y) (h : Regular S U K y a b) :
    c.integral L K = a - b := by
  obtain ⟨R,hR,hd,he⟩ := h
  have h₀ := g.cauchy R hR hd
  have h₁ := g.index
  have h₂ := g.refIndex
  unfold Loop.integral at *
  rw [Edge.split g.edges.1 (hR.mono g.sub) g.away g.refAway he,
    Edge.split g.edges.2.1 (hR.mono g.sub) g.away g.refAway he,
    Edge.split g.edges.2.2 (hR.mono g.sub) g.away g.refAway he]
  linear_combination h₀ + a*h₁ - b*h₂

private lemma entire_slope (hf : Differentiable ℂ F) (v : ℂ) :
    Differentiable ℂ (dslope F v) :=
  differentiableOn_univ.mp ((Complex.differentiableOn_dslope (univ_mem : univ ∈ 𝓝 v)).mpr
    hf.differentiableOn)

theorem Geometry.two_points (g : Geometry c L S U y) (h : Regular S U K y a b)
    (hf : Differentiable ℂ F) :
    c.integral L (fun z => K z * F z) = a * F y - b * F 1 := by
  obtain ⟨R,hR,hd,he⟩ := h
  have hq (v : ℂ) (hv : v ∉ S) (z : ℂ) (hz : z ∈ S) :
      pole v z * F z = normC * dslope F v z + F v * pole v z := by
    have hn := ne_of_mem_of_not_mem hz hv
    rw [dslope_of_ne _ hn, slope_def_field,pole]
    field_simp [sub_ne_zero.mpr hn]
    ring
  apply g.residues
  refine ⟨fun z => R z * F z + a * (normC * dslope F y z) -
    b * (normC * dslope F 1 z), ?_, ?_, ?_⟩
  · have h₁ := (entire_slope hf y).continuous
    have h₂ := (entire_slope hf 1).continuous
    have h₃ := hf.continuous
    fun_prop
  · have h₁ := entire_slope hf y
    have h₂ := entire_slope hf 1
    fun_prop
  intro z hz
  simp only [he z hz]
  linear_combination a * hq y g.away z hz - b * hq 1 g.refAway z hz


/-- 두 극의 분모를 걷어낸 함수 하나의 정칙성과 두 점값으로 충분하다. -/
def Cleared (S U : Set ℂ) (K : ℂ → ℂ) (y a b : ℂ) : Prop :=
  (y = 1 ∧ a = b ∧ ∀ z ∈ S, K z = 0) ∨
  (y ∈ interior U ∧ (1:ℂ) ∈ interior U ∧
    ∃ B : ℂ → ℂ, ContinuousOn B U ∧ DifferentiableOn ℂ B (interior U) ∧
      B y = a * normC ∧ B 1 = b * normC ∧
      ∀ z ∈ S, K z * (z-y) * (z-1) = (y-1) * B z)

theorem Geometry.regular (g : Geometry c L S U y) (h : Cleared S U K y a b) :
    Regular S U K y a b := by
  rcases h with ⟨rfl,rfl,h⟩ | ⟨hy,h1,B,hc,hd,hby,hb1,hK⟩
  · exact ⟨fun _ => 0,continuousOn_const,differentiableOn_const _,
      fun z hz => by simp [h z hz]⟩
  have hs (v : ℂ) (hv : v ∈ interior U) : ContinuousOn (dslope B v) U ∧
      DifferentiableOn ℂ (dslope B v) (interior U) := by
    have hi := isOpen_interior.mem_nhds hv
    refine ⟨?_,(Complex.differentiableOn_dslope hi).mpr hd⟩
    intro z hz
    by_cases he : z = v
    · subst z
      exact (continuousAt_dslope_same.mpr (hd.differentiableAt hi)).continuousWithinAt
    have hne := sub_ne_zero.mpr he
    apply (((hc z hz).sub (show ContinuousWithinAt (fun _ : ℂ => B v) U z from continuousWithinAt_const)).div
      (continuousWithinAt_id.sub continuousWithinAt_const) hne).congr_of_eventuallyEq
    · filter_upwards [mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds he)] with w hw
      rw [dslope_of_ne B hw, slope_def_field]; rfl
    · rw [dslope_of_ne B he,slope_def_field]; rfl
  refine ⟨fun z => dslope B y z - dslope B 1 z,(hs y hy).1.sub (hs 1 h1).1,
    (hs y hy).2.sub (hs 1 h1).2,?_⟩
  intro z hz
  have n := ne_of_mem_of_not_mem hz g.away
  have m := ne_of_mem_of_not_mem hz g.refAway
  simp only [dslope_of_ne B n,dslope_of_ne B m,slope_def_field,hby,hb1,pole]
  field_simp [sub_ne_zero.mpr n, sub_ne_zero.mpr m]
  linear_combination hK z hz

end TetrationEnergy.Seam
