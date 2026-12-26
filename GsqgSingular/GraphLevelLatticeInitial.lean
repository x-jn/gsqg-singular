/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeClock
public import GsqgSingular.GraphLevelResponseInitial

@[expose] public section

/-!
# Higher-order initial traces on the moving lattice

The higher spatial jets are required only at the initial time. The
finite frequency support enters through a polynomial in its radius.
-/

noncomputable section
open Set
open scoped ENNReal ContDiff
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet ErrorMode

variable {a ε B R : ℝ} {m n : ℕ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {u : Space G K W (domain ε) m} {g : ℤ → Jet (domain ε) n}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 550000

def Initial (ha : a ≤ 0) (u : Space G K W (domain ε) m)
    (g : ℤ → Jet (domain ε) n) : Prop :=
  ∀ i (y : domain ε), value 0 (coeff u i ⟨a,left_mem_Icc.mpr ha⟩) y = value 0 (g i) y

theorem Initial.rebased {ha : a ≤ 0} (hg : Initial ha u g) :
    Time.InitialJet (neg_nonneg.mpr ha) (rebase G K W (domain ε) m u) n g := by
  let t : Time.J (-a) := ⟨0,left_mem_Icc.mpr (neg_nonneg.mpr ha)⟩
  have ht : back a t = ⟨a,left_mem_Icc.mpr ha⟩ := Subtype.ext (zero_add a)
  intro i y
  change value 0 (Weights.coeff (rebase G K W (domain ε) m u) (G.freq i) t) y = _
  rw [rebase_coeff,ContinuousMap.comp_apply,ht]
  exact hg i y

theorem Initial.bound {ha : a ≤ 0} (hg : Initial ha u g) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hs : Summable (Time.startWeight G.N n g))
    (hb : ∑' i, Time.startWeight G.N n g i ≤ B) :
    Estimates.Bounded (Estimates.domain ε) n (4^n * B)
      (Estimates.rescale (graph ha u) a 1) := by
  have h := hg.rebased.bound he he' zero_lt_one hs hb
  rw [neg_neg,show 2*(1+(1:ℝ)) = 4 by norm_num] at h
  exact h

theorem Initial.bounded_support {ha : a ≤ 0} (hg : Initial ha u g)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hr : 0 ≤ R)
    (hf : ∀ i, R < |G.freq i| → g i = 0)
    (hs : Summable fun i => ‖g i‖) (hb : ∑' i, ‖g i‖ ≤ B) :
    Estimates.Bounded (Estimates.domain ε) n ((4*(1+R))^n * B)
      (Estimates.rescale (graph ha u) a 1) := by
  have hn (i) : 0 ≤ Time.startWeight G.N n g i := by unfold Time.startWeight; positivity
  have hi (i) : Time.startWeight G.N n g i ≤ (1+R)^n * ‖g i‖ := by
    change (1 + |G.freq i|)^n * ‖g i‖ ≤ _
    rcases le_or_gt |G.freq i| R with h|h
    · exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl h) _) (norm_nonneg _)
    · rw [hf i h,norm_zero,mul_zero,mul_zero]
  have hc := hs.mul_left ((1+R)^n)
  have ht := Summable.of_nonneg_of_le hn hi hc
  have hl := ht.tsum_le_tsum hi hc
  rw [tsum_mul_left] at hl
  rw [mul_pow,mul_assoc]
  exact hg.bound he he' ht (hl.trans (mul_le_mul_of_nonneg_left hb (by positivity)))

theorem initial_smooth (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hg : ∀ n, ∃ g : ℤ → Jet (domain ε) n, Initial ha u g ∧
      Summable (Time.startWeight G.N n g)) :
    ContDiffOn ℝ ∞ (Estimates.rescale (graph ha u) a 1) (Estimates.domain ε) := by
  apply contDiffOn_infty.mpr
  intro n
  obtain ⟨g,hg,hs⟩ := hg n
  exact (hg.bound he he' hs le_rfl).reg

end GsqgSingular.GraphLevel.Lattice
