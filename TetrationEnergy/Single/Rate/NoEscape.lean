import TetrationEnergy.Single.Rate.Rescale.BlowLimit
import TetrationEnergy.Single.Rate.Profile
import TetrationEnergy.Single.Rate.Rescale.EscapeLimit
import TetrationEnergy.Single.Rate.Rescale.BlowEnd
import TetrationEnergy.Single.Rate.Rescale.BlowMean
import TetrationEnergy.Single.Rate.Rescale.ZeroField

/-!
The same endpoint analysis excludes both scenarios. A sequence leaving
compact subsets contradicts the small tilted mean. A sequence with an
interior limit gives a removable periodic end and hence a zero field.
-/
set_option autoImplicit false
noncomputable section
namespace TetrationEnergy.Single.Rate
open Set Filter Topology Real
open Complex (I)
open scoped ComplexConjugate

variable {L κ T d u δ ν M : ℝ} {X U W S H F : ℂ → ℂ} {D : ℝ → ℝ}


theorem no_escape (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (q : Parameters d u δ ν) (hs : Profile L T d X H S)
    (e : Escape L κ T ν X S) : False := by
  obtain ⟨p⟩ := EndParam.construct h.inside.angle h.common
  have hw := p.blow_family e h hL hs q.mode_re q.period q.shift
  have hc := e.limit_ne_corner p h hL hs q.mode_re q.period q.shift hw
  obtain ⟨ψ,f,K,hψ,ht,hf,hf',hk,h₀,hl,hr,hn,hm⟩ := e.extract_limit h hL hs
  have hi := hm.resolve_right hc
  obtain ⟨a,b,ha,hb,hab⟩ := innerBand q.shift
  obtain ⟨R,y,hR,hB⟩ := hw a b ha hb hab
  have hh := p.series_of_blow_subseq hR ha hb q.period q.positive hB
    hψ.tendsto_atTop ht
  have he := continuation_eq h.inside hL hl hr
  have hA := continuation_analytic h hL hk hf hl hr
  have hS := continuation_symmetry he hA hf'
  have hex := (hh.congr he.symm).expansion (zero_lt_one.trans q.positive) hA
  obtain ⟨C,hC,hg⟩ := hex.growth h.inside.angle (by linarith [q.positive]) hA hS
  have hgf : DiskGrowth T C f := by
    intro w hw'
    rw [← he hw']
    exact hg _ hw'
  exact hn hi (zero_field h hL q.horizontal q.vertical hf ⟨C,hC,hgf⟩ hk h₀ hl hr _ hi)

theorem improved_bound (h : Atlas L κ T d u δ X U W D) (hL : 0 < L)
    (q : Parameters d u δ ν) (hs : Profile L T d X H S)
    (v : ∀ n, Data n) (hg : ∀ n, (v n).Glued L)
    (hb : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      gauge L T X S n (v n) ≤ C * decay ν n ∧ κ^(n+1) * ‖(v n).tail‖ ≤ C * decay ν n) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop,
      Controlled T (ν-2) (C * decay (2*(ν-1)) n) (first X S (v n)) ∧
      Controlled T (ν-2) (C * decay (2*(ν-1)) n) (second L X S (v n)) := by
  by_contra hf
  obtain ⟨e,_⟩ := escape_of_not_controlled h hL hs q.exponent v hg hb hf
  exact no_escape h hL q hs e

end TetrationEnergy.Single.Rate
