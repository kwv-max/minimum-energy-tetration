import TetrationEnergy.Single.Seam

/-! The exponential matching condition and its transport by analytic coordinates. -/
noncomputable section
namespace TetrationEnergy.Single
open Jets Filter Topology
open scoped RealInnerProductSpace ContDiff
variable {n : ℕ} {L : ℝ}

def Data.A (d : Data n) (z : ℂ) : ℂ :=
  1 + ∑ j : Fin (n+1), (d.coeff j : ℂ) * z^(j.val+1)

def Data.B (d : Data n) (z : ℂ) : ℂ :=
  d.A z + ∑ j : Fin (n+1), (moment d.tail j : ℂ) * z^j.val

def Data.defect (d : Data n) (L : ℝ) (z : ℂ) : ℂ :=
  d.B (Complex.exp (L*z)) - L * Complex.exp (L*z) * d.A z

def Data.normalized (d : Data n) (L : ℝ) (z : ℂ) : ℂ :=
  Complex.exp (-z) * d.B (Complex.exp z) - L * d.A (z/L)

theorem real_A (d : Data n) (x : ℝ) : d.A x = d.left x := by
  simp [Data.A,Data.left]

theorem real_B (d : Data n) (x : ℝ) : d.B x = d.right x := by
  simp [Data.B,Data.right,moment_sum,real_A]

theorem jet_complex (d : Data n) (L : ℝ) (i : ℕ) :
    iteratedDeriv i (d.normalized L) 0 = ↑(iteratedDeriv i (d.seam L) 0) := by
  have he (x : ℝ) : d.normalized L x = ↑(d.seam L x) := by
    rw [Data.normalized, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
      ← Complex.ofReal_exp, ← Complex.ofReal_div,real_B,real_A]
    simp [Data.seam]
  have hr : ContDiff ℝ ∞ (d.seam L) := by
    unfold Data.seam Data.right
    simp_rw [moment_sum]
    unfold Data.left
    fun_prop
  have hc : ContDiff ℂ ∞ (d.normalized L) := by
    unfold Data.normalized Data.B Data.A
    fun_prop
  simpa only [Complex.ofReal_zero] using restrict_jet hr hc he i 0

theorem order_change {f g a : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (hg0 : g 0 = 0) (hg' : deriv g 0 ≠ 0)
    (ha : AnalyticAt ℂ a 0) (ha0 : a 0 ≠ 0) :
    analyticOrderAt (a * (f ∘ g)) 0 = analyticOrderAt f 0 := by
  have hc : AnalyticAt ℂ (f ∘ g) 0 := (show AnalyticAt ℂ f (g 0) by rwa [hg0]).comp hg
  rw [analyticOrderAt_mul ha hc, ha.analyticOrderAt_eq_zero.mpr ha0, zero_add,
    analyticOrderAt_comp_of_deriv_ne_zero hg hg',hg0]

theorem defect_order (d : Data n) (hL : 0 < L) :
    analyticOrderAt (d.defect L) 0 = analyticOrderAt (d.normalized L) 0 := by
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  have he : d.defect L = (fun z : ℂ => Complex.exp (L*z)) *
      (d.normalized L ∘ (fun z => (L:ℂ)*z)) := by
    funext z
    rw [Pi.mul_apply,Function.comp_apply,Data.defect,Data.normalized,
      mul_div_cancel_left₀ _ hl,Complex.exp_neg]
    field_simp
  rw [he]
  apply order_change
  · unfold Data.normalized Data.B Data.A
    fun_prop
  · fun_prop
  · simp
  · simpa using hl
  · fun_prop
  · exact Complex.exp_ne_zero _

theorem glued_complex_iff (d : Data n) (hL : 0 < L) :
    d.Glued L ↔ ⟪mon 0,d.tail⟫ = 0 ∧ ↑(n+1 : ℕ) ≤ analyticOrderAt (d.defect L) 0 := by
  have ha : AnalyticAt ℂ (d.normalized L) 0 := by
    unfold Data.normalized Data.B Data.A
    fun_prop
  rw [Data.Glued,defect_order d hL,natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero ha]
  simp only [jet_complex, Complex.ofReal_eq_zero, Nat.lt_succ_iff]


def image (L : ℝ) (X : ℂ → ℂ) (w : ℂ) := Complex.exp (L*X w)
def pull (P X : ℂ → ℂ) (w : ℂ) := P (X w) / deriv X w

theorem transported_order (d : Data n) (hL : 0 < L) {X : ℂ → ℂ}
    (hX : AnalyticAt ℂ X 0) (hx : X 0 = 0) (hd : deriv X 0 ≠ 0) :
    analyticOrderAt (pull d.B (image L X) - pull d.A X) 0 =
    analyticOrderAt (d.defect L) 0 := by
  have hl : (L:ℂ) ≠ 0 := by exact_mod_cast hL.ne'
  let b := fun w => (L:ℂ) * image L X w * deriv X w
  have hb : AnalyticAt ℂ b 0 := (analyticAt_const.mul
    (show AnalyticAt ℂ (image L X) 0 from (analyticAt_const.mul hX).cexp)).mul hX.deriv
  have hb0 : b 0 ≠ 0 := mul_ne_zero (mul_ne_zero hl (Complex.exp_ne_zero _)) hd
  have hf : AnalyticAt ℂ (d.defect L) 0 := by unfold Data.defect Data.B Data.A; fun_prop
  have he : pull d.B (image L X) - pull d.A X =ᶠ[𝓝 0]
      (fun w => (b w)⁻¹) * (d.defect L ∘ X) := by
    filter_upwards [hX.eventually_analyticAt, hX.deriv.continuousAt.eventually_ne hd] with w hw hn
    have hy : deriv (image L X) w = b w := by
      have hh := ((hw.differentiableAt.hasDerivAt.const_mul (L:ℂ)).cexp).deriv
      unfold b image
      rw [hh]
      ring
    simp only [Pi.sub_apply,pull,hy,Pi.mul_apply,Function.comp_apply,Data.defect,b,image]
    field_simp
  rw [analyticOrderAt_congr he]
  exact order_change hf hX hx hd (hb.inv hb0) (inv_ne_zero hb0)

theorem transported_flat (d : Data n) (hL : 0 < L) (h : d.Glued L) {X : ℂ → ℂ}
    (hX : AnalyticAt ℂ X 0) (hx : X 0 = 0) (hd : deriv X 0 ≠ 0) :
    ↑(n+1 : ℕ) ≤ analyticOrderAt (pull d.B (image L X) - pull d.A X) 0 := by
  rw [transported_order d hL hX hx hd]
  exact ((glued_complex_iff d hL).mp h).2

end TetrationEnergy.Single
