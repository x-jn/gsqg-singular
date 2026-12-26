/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedHighMoments

@[expose] public section

/-!
# Explicit lower distribution scales for signed rotation

The heights of two consecutive observations differ substantially.
The coefficient for the estimate along a subsequence is smaller
than the one obtained at every large level. Both bounds follow
from the same signed square averages.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology Real
namespace GsqgSingular.Causal.Observed.EndMap

open Scales Terminal

variable {b P l κ : ℝ} {v : Velocity} {i : ℕ}

def offset (b κ : ℝ) := √(b^2 + |Real.log κ|)

theorem log_scale_bound (hκ : 0 < κ) (hl : 1 ≤ l) (h : κ * H b i ≤ l) :
    Real.log (L b i) ≤ offset b κ + 3/5 * √(Real.log l) := by
  have he := Real.log_le_log (mul_pos hκ (H_pos _ _)) h
  rw [Real.log_mul hκ.ne' (H_pos _ _).ne',log_H] at he
  have hx : offset b κ ^ 2 = b^2 + |Real.log κ| := Real.sq_sqrt (by positivity)
  have hx' : 0 ≤ offset b κ := Real.sqrt_nonneg _
  apply le_of_sq_le_sq _ (by positivity)
  rw [add_sq,hx,mul_pow,Real.sq_sqrt (Real.log_nonneg hl)]
  linarith only [he,neg_le_abs (Real.log κ),abs_nonneg (Real.log κ),
    mul_nonneg hx' (Real.sqrt_nonneg (Real.log l))]

def tailProfileCost (b κ : ℝ) := (3/2:ℝ) * Real.exp (9/8 * offset b κ)

def tailLevel (C D l : ℝ) := Real.exp (-C * Real.exp (D * √(Real.log l)))

theorem tail_costs (hκ : 0 < κ) (hl : 1 ≤ l) (h : κ * H b i ≤ l) :
    tailLevel (tailProfileCost b κ) (27/50) l ≤ Real.exp (-(3/2:ℝ)*indexPower b i) ∧
    tailLevel (tailProfileCost b κ) (27/40) l ≤ Real.exp (-(3/2:ℝ)*indexPower b (i+1)) := by
  have he := log_scale_bound hκ hl h
  have hx : 0 ≤ offset b κ := Real.sqrt_nonneg _
  have hc (D : ℝ) (n : ℕ)
      (hn : Real.log (indexPower b n) ≤ 9/8 * offset b κ + D * √(Real.log l)) :
      tailLevel (tailProfileCost b κ) D l ≤ Real.exp (-(3/2:ℝ)*indexPower b n) := by
    have hj := (Real.log_le_iff_le_exp (indexPower_positive b n)).mp hn
    rw [Real.exp_add] at hj
    rw [tailLevel,tailProfileCost,Real.exp_le_exp]
    linarith only [hj]
  constructor
  · apply hc
    rw [indexPower_log]
    linarith only [he,hx]
  apply hc
  rw [indexPower_log,log_L_succ]
  linarith only [he]

theorem tail_bounds (hb : 0 < b) (h : Envelope b P v)
    (hP : 0 < P) (hv : TendstoUniformly v (v P) (𝓝[<] P)) (hz : Lower b P v) :
    ∃ C > 0, (∀ᶠ l : ℝ in atTop, tailLevel C (27/40) l ≤
      volume.real {x ∈ cell | 2*l < rotation (v P) x}) ∧
      ∃ᶠ l : ℝ in atTop, tailLevel C (27/50) l ≤ volume.real {x ∈ cell | 2*l < rotation (v P) x} := by
  obtain ⟨κ,hκ,hm⟩ := levels_at_scales hb h hP hv hz
  obtain ⟨k,hk⟩ := eventually_atTop.mp hm
  have ht := (tendsto_H hb).const_mul_atTop hκ
  refine ⟨tailProfileCost b κ,by unfold tailProfileCost; positivity,?_,?_⟩
  · filter_upwards [eventually_ge_atTop (κ * H b k),eventually_ge_atTop 1] with l hl hl'
    have h₀ := (le_div_iff₀' hκ).mpr hl
    obtain ⟨i,hi,hi'⟩ := Turn.height_crossing hb ((one_le_H b k).trans h₀)
    have hki : k ≤ i := by
      by_contra! hlt
      exact hi'.not_ge (((H_strictMono hb).monotone hlt).trans h₀)
    exact (tail_costs hκ hl' ((le_div_iff₀' hκ).mp hi)).2.trans
      (hk _ (by omega) _ hl' ((div_lt_iff₀' hκ).mp hi').le)
  rw [Filter.Frequently]
  intro he
  obtain ⟨i,hi,hlo,hu⟩ := ((eventually_ge_atTop k).and
    ((ht.eventually_ge_atTop 1).and (ht.eventually he))).exists
  exact hu ((tail_costs hκ hlo (le_refl (κ * H b i))).1.trans (hk i hi _ hlo le_rfl))

end GsqgSingular.Causal.Observed.EndMap

namespace GsqgSingular.Causal.Observed.Diagonal

open Terminal EndMap

variable {α b P M : ℝ} {A B : ℝ → ℝ} {f z : Field} {χ : Path} {v : Velocity}

theorem History.tail_bounds (h : History α b P f χ v z M A B) (hb : 0 < b) :
    ∃ C > 0, (∀ᶠ l : ℝ in atTop, tailLevel C (27/40) l ≤
      volume.real {x ∈ cell | 2*l < rotation (v P) x}) ∧
      ∃ᶠ l : ℝ in atTop, tailLevel C (27/50) l ≤ volume.real {x ∈ cell | 2*l < rotation (v P) x} :=
  EndMap.tail_bounds hb h.2.2.2.2.2.2.1 h.1.blowup.2.1
    h.1.velocity.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2.2.1

end GsqgSingular.Causal.Observed.Diagonal
