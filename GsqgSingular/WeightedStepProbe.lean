/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepClock
public import GsqgSingular.WeightedStepFirst
public import GsqgSingular.WeightedStepMoving
public import GsqgSingular.Horizontal.GraphContinuous

@[expose] public section

/-!
# A nonzero even forcing for the strip resolvers

The solution of the actual first-order equation must be nonzero when
the terminal source and the terminal horizontal frequency are nonzero.
This applies to all choices of the terminal hyperplane.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal (value value_smul)
open Propagator.StripProfile (jetForcing)
open Band (density Scales)
open FirstScale (growth duration)

variable {α ε R s δ k : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    {w : StripProfile α ε φ} {S : Schedule s 0 δ} {N X : Course ε M s}

theorem IsResponse.nonzero (h : IsResponse w S k N X) (hs : s < 0) (hk : k ≠ 0)
    (hf : 0 < S.lam 0) (hN : extend N 0 ≠ 0) : X ≠ 0 := by
  intro hX
  have ht := right_mem_Icc.mpr hs.le
  have hd := h 0 ht
  rw [hX,extend_zero,Pi.zero_apply,map_zero,zero_add] at hd
  have hd₀ := hasDerivWithinAt_const (0:ℝ) (Icc s 0) (0 : Jet (domain ε) M)
  have hu := uniqueDiffOn_Icc hs _ ht
  have hzero : jetForcing S k (extend N) 0 = 0 :=
    (hd.derivWithin hu).symm.trans (hd₀.derivWithin hu)
  exact smul_ne_zero (mul_ne_zero Complex.I_ne_zero
    (Complex.ofReal_ne_zero.mpr (mul_ne_zero hf.ne' hk))) hN hzero

variable (w)

def probe (M : ℕ) (s : ℝ) : Course ε M s :=
  ContinuousMap.const _ ((-Complex.I) • w.meanJet M)

theorem probe_value (M : ℕ) (t : Icc s 0) {y : ℝ} (hy : y ∈ domain ε) :
    value 0 (probe w M s t) y = 1 := by
  change value 0 ((-Complex.I) • w.meanJet M) y = 1
  rw [value_smul,Pi.smul_apply,smul_eq_mul,w.meanJet_value M hy,neg_mul,Complex.I_mul_I,neg_neg]

theorem probe_even (M : ℕ) (s : ℝ) : EvenPotential (probe w M s) := by
  intro t y hy
  have hy' : -y ∈ domain ε := by
    rcases hy with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact Or.inr ⟨by linarith,by linarith⟩
    · exact Or.inl ⟨by linarith,by linarith⟩
  rw [probe_value w M t hy',probe_value w M t hy,map_one]

theorem probe_nonzero (M : ℕ) (hs : s ≤ 0) : extend (probe w M s) 0 ≠ 0 := by
  intro h
  have ht := right_mem_Icc.mpr hs
  rw [extend_on _ ht] at h
  obtain ⟨y⟩ := w.nonempty_domain
  have he := probe_value w M ⟨0,ht⟩ y.property
  rw [h] at he
  simp [value] at he

theorem active_probe (hs : s < 0) (hk : k ≠ 0) (hf : 0 < S.lam 0)
    (h : IsResponse w S k (probe w M s) X) : X ≠ 0 :=
  h.nonzero hs hk hf (probe_nonzero w M hs.le)

end GsqgSingular.WeightedStep

