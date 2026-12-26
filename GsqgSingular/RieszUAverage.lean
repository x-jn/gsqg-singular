/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszUJet

@[expose] public section

/-!
# Dilation and averaging of the zero-mode correction

The estimates are uniform over the thin positive strip, hence also
over the choice of probability density supported there.
-/

noncomputable section
open Set MeasureTheory Filter Real
open scoped Topology
namespace GsqgSingular.Riesz

variable {α δ y z ε : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

theorem pair_window (he : ε ≤ 1/4) (hy : |y| < 7/2) (hz : z ∈ Band.I ε) :
    |y-z| ≤ 5 ∧ |y+z| ≤ 5 := by
  have h := abs_lt.mp hy
  change 1-ε ≤ z ∧ z ≤ 1+ε at hz
  constructor <;> rw [abs_le] <;> constructor <;> linarith

def pairK (α : ℝ) (b : Bool) (δ : ℝ) (j : ℕ) (y z : ℝ) :=
  zeroKernel α b δ j (y-z) - zeroKernel α b δ j (y+z)

def averaged (ν : Measure ℝ) (α : ℝ) (b : Bool) (δ : ℝ) (j : ℕ) (y : ℝ) :=
  ∫ z, pairK α b δ j y z ∂ν

theorem pairK_bound (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/5) (b : Bool) (j : ℕ)
    (hy : |y| < 7/2) (hz : z ∈ Band.I ε) :
    ‖pairK α b δ j y z‖ ≤ 10*Cboth α (j+1)*δ^(α+1) :=
  zeroKernel_diff ha hb hδ hδ' b j (pair_window he hy hz).1 (pair_window he hy hz).2

theorem pairK_integrable (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hδ : 0 < δ) (hδ' : δ ≤ 1/5) (b : Bool) (j : ℕ)
    (hy : |y| < 7/2) : Integrable (pairK α b δ j y) ν := by
  have hc : ContinuousOn (pairK α b δ j y) (Band.I ε) := by
    intro z hz
    obtain ⟨hs,ht⟩ := pair_window he hy hz
    have hu := (zeroKernel_deriv ha hb hδ hδ' b j hs).comp z ((hasDerivAt_id' z).const_sub y)
    have hv := (zeroKernel_deriv ha hb hδ hδ' b j ht).comp z ((hasDerivAt_id' z).const_add y)
    exact (hu.sub hv).continuousAt.continuousWithinAt
  rw [← Measure.restrict_eq_self_of_ae_mem p.strip]
  exact hc.integrableOn_compact isCompact_Icc

theorem averaged_bound (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hδ : 0 < δ) (hδ' : δ ≤ 1/5) (b : Bool) (j : ℕ)
    (hy : |y| < 7/2) : ‖averaged ν α b δ j y‖ ≤ 10*Cboth α (j+1)*δ^(α+1) := by
  have h : ∀ᵐ z ∂ν, ‖pairK α b δ j y z‖ ≤ 10*Cboth α (j+1)*δ^(α+1) :=
    p.strip.mono fun _ hz => pairK_bound ha hb he hδ hδ' b j hy hz
  simpa [averaged] using norm_integral_le_of_norm_le_const h

private theorem pairK_deriv (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/5) (b : Bool) (j : ℕ)
    (hy : |y| < 7/2) (hz : z ∈ Band.I ε) :
    HasDerivAt (fun t => pairK α b δ j t z) (pairK α b δ (j+1) y z) y := by
  obtain ⟨hs,ht⟩ := pair_window he hy hz
  have hu := (zeroKernel_deriv ha hb hδ hδ' b j hs).comp y ((hasDerivAt_id' y).sub_const z)
  have hv := (zeroKernel_deriv ha hb hδ hδ' b j ht).comp y ((hasDerivAt_id' y).add_const z)
  rw [mul_one] at hu hv
  exact hu.sub hv

theorem averaged_deriv (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hδ : 0 < δ) (hδ' : δ ≤ 1/5) (b : Bool) (j : ℕ)
    (hy : |y| < 7/2) :
    HasDerivAt (averaged ν α b δ j) (averaged ν α b δ (j+1) y) y := by
  have hs : {t : ℝ | |t| < 7/2} ∈ 𝓝 y :=
    continuous_abs.continuousAt.preimage_mem_nhds (gt_mem_nhds hy)
  have hi (i : ℕ) {t : ℝ} (ht : |t| < 7/2) := pairK_integrable ha hb he p hδ hδ' b i ht
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=pairK α b δ j) (F':=pairK α b δ (j+1)) hs
    (Eventually.mono hs fun _ ht => (hi j ht).aestronglyMeasurable)
    (hi j hy) (hi (j+1) hy).aestronglyMeasurable
    (p.strip.mono fun _ hz _ ht => pairK_bound ha hb he hδ hδ' b (j+1) ht hz)
    (integrable_const _) (p.strip.mono fun _ hz _ ht => pairK_deriv ha hb he hδ hδ' b j ht hz)).2

private theorem pairK_parameter (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/5) (j : ℕ)
    (hy : |y| < 7/2) (hz : z ∈ Band.I ε) :
    HasDerivAt (fun d => pairK α false d j y z) (pairK α true δ j y z / δ) δ := by
  obtain ⟨hs,ht⟩ := pair_window he hy hz
  have hd := (zeroKernel_parameter ha hb hδ hδ' j hs).sub
    (zeroKernel_parameter ha hb hδ hδ' j ht)
  rw [← sub_div] at hd
  exact hd

private theorem pairK_div_bound (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (hδ : 0 < δ) (hδ' : δ ≤ 1/5) (j : ℕ)
    (hy : |y| < 7/2) (hz : z ∈ Band.I ε) :
    ‖pairK α true δ j y z / δ‖ ≤ 10*Cboth α (j+1) := by
  rw [norm_div,Real.norm_of_nonneg hδ.le,div_le_iff₀ hδ]
  apply (pairK_bound ha hb he hδ hδ' true j hy hz).trans
  have hp := Cboth_pos ha hb (j+1)
  rw [rpow_add_one hδ.ne']
  exact mul_le_mul_of_nonneg_left
    (mul_le_of_le_one_left hδ.le (rpow_le_one hδ.le (by linarith) (by linarith))) (by positivity)

theorem averaged_parameter (ha : 1 < α) (hb : α < 2) (he : ε ≤ 1/4)
    (p : Band.Profile ε ν) (hδ : 0 < δ) (hδ' : δ < 1/5) (j : ℕ)
    (hy : |y| < 7/2) :
    HasDerivAt (fun d => averaged ν α false d j y) (averaged ν α true δ j y / δ) δ := by
  have hs := Ioo_mem_nhds hδ hδ'
  have hi {d : ℝ} (b : Bool) (hd : d ∈ Ioo (0:ℝ) (1/5)) :=
    pairK_integrable ha hb he p hd.1 hd.2.le b j hy
  have H := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F:=fun d z => pairK α false d j y z) (F':=fun d z => pairK α true d j y z / d) hs
    (Eventually.mono hs fun _ ht => (hi false ht).aestronglyMeasurable)
    (hi false ⟨hδ,hδ'⟩) ((hi true ⟨hδ,hδ'⟩).div_const δ).aestronglyMeasurable
    (p.strip.mono fun _ hz _ ht => pairK_div_bound ha hb he ht.1 ht.2.le j hy hz)
    (integrable_const _) (p.strip.mono fun _ hz _ ht => pairK_parameter ha hb he ht.1 ht.2.le j hy hz)).2
  rw [integral_div] at H
  exact H

end GsqgSingular.Riesz
