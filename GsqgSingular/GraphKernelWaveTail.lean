/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphKernelTail
public import GsqgSingular.GraphKernelUniform

@[expose] public section

/-!
# A common geometric ratio on the growing family

The growth frequency may approach the edge and the number of retained
terms may be arbitrarily large. The admissible amplitude is chosen
using just the first derivative bound on the family.
-/

noncomputable section
open Set
namespace GsqgSingular.GraphKernel
open Horizontal Horizontal.VerticalJet
open GraphLevel (signedDensity)

variable {α ε σ a S r : ℝ} {φ : ℝ → ℝ} {g : ℝ → ℂ} {m h : ℕ}
  {v w : Jet (domain ε) m}

theorem HarmonicPair.first (hp : HarmonicPair α ε φ σ a g v w) (hm : 0 < m) :
    HarmonicPair α ε φ σ a g (firstJet hm v) (firstJet hm w) := by
  simpa only [HarmonicPair,firstJet_value] using hp

theorem pairData_first (v w : Jet (domain ε) m) (hm : 0 < m) (r : ℝ) :
    (fun k => firstJet hm (pairData v w r k)) = pairData (firstJet hm v) (firstJet hm w) r := by
  funext k
  unfold pairData firstJet
  split_ifs <;> simp only [map_smul,map_zero]

def waveCost (S : ℝ) (D : ℕ → ℝ) (m : ℕ) := 1 + 2 * ((1+S)^m * |D m|)

theorem waveCost_ge_one (hS : 0 ≤ S) (D : ℕ → ℝ) (m : ℕ) : 1 ≤ waveCost S D m := by
  rw [waveCost]
  exact le_add_of_nonneg_right (by positivity)

theorem HarmonicPair.mass_bound (hp : HarmonicPair α ε φ σ a g v w)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hσ : 0 ≤ σ) (hS : σ ≤ S)
    {D : ℕ → ℝ} (hg : Band.JetBound ε g m (D m)) (r : ℝ) :
    mass harmonics σ (pairData v w r) ≤ |r| * (waveCost S D m - 1) := by
  rw [(pairData_spec v w σ r).2,waveCost,add_sub_cancel_left]
  exact mul_le_mul_of_nonneg_left (hp.bound h₀ hε hσ hS hg) (abs_nonneg r)

theorem HarmonicPair.ratio (hp : HarmonicPair α ε φ σ a g v w)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hσ : 0 ≤ σ) (hS : σ ≤ S)
    {D : ℕ → ℝ} (hg : ∀ j, Band.JetBound ε g j (D j)) (hm : 0 < m) (r : ℝ) :
    tailRatio hm harmonics (waveCost S D m) σ (pairData v w r) ≤
      16 * (|r| * waveCost S D 1) := by
  have ht := zero_lt_one.trans_le (waveCost_ge_one (hσ.trans hS) D m)
  have hh : mass harmonics σ (pairData v w r) / waveCost S D m ≤ |r| := by
    refine (div_le_iff₀ ht).mpr ((hp.mass_bound (D := D) h₀ hε hσ hS (hg m) r).trans ?_)
    exact mul_le_mul_of_nonneg_left (sub_le_self _ zero_le_one) (abs_nonneg r)
  rw [tailRatio,pairData_first]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  refine (add_le_add ((hp.first hm).mass_bound (D := D) h₀ hε hσ hS (hg 1) r) hh).trans_eq ?_
  ring

/-- The total-order expansion for the full graph and every admissible
finite cutoff. The first omitted degree is d+1, with the same ratio at
each vertical endpoint and all prescribed finite derivative orders. -/
theorem HarmonicPair.mixed_tail (hp : HarmonicPair α ε φ σ a g v w)
    (U : KernelData ε m) {K : ℝ → ℝ → ℝ}
    (hq : U.q = fun t => (signedDensity φ t:ℂ)) (hK : Agrees K U.α U.c U.χ)
    (hσ : 0 ≤ σ) (hS : σ ≤ S) {D : ℕ → ℝ}
    (hg : ∀ j, Band.JetBound ε g j (D j)) (hf : Measurable g)
    (hr : |r| * waveCost S D 1 ≤ 1/32) (d : ℕ) (i : Fin (m+1)) (hi : h ≤ m-i.val)
    (X : ℝ) (y : domain ε) :
    ‖mixedDerivative ε σ K (signedDensity φ) (r • firstWave g) i.val h X y -
       ∑ n ∈ Finset.range d, mixedTerm harmonics U hσ (pairData v w r) i h n X y‖ ≤
      (16 * (|r| * waveCost S D 1))^(d+1) * tailConstant U (waveCost S D m) := by
  have ht := waveCost_ge_one (hσ.trans hS) D m
  have hs : mass harmonics σ (fun k => firstJet U.order (pairData v w r k)) ≤ 1/32 := by
    rw [pairData_first]
    have hs' := (hp.first U.order).mass_bound (D := D) U.small U.upper hσ hS (hg 1) r
    exact hs'.trans ((mul_le_mul_of_nonneg_left
      (sub_le_self _ zero_le_one) (abs_nonneg r)).trans hr)
  have hh := hp.ratio U.small U.upper hσ hS hg U.order r
  have hq' : tailRatio U.order harmonics (waveCost S D m) σ (pairData v w r) ≤ 1 :=
    hh.trans (by linarith)
  have he := mixedDerivative_tail U hq hK (pairData_spec v w σ r).1 hσ hs
    (measurable_const.smul (firstWave_measurable hf)) (hp.represents r) ht hq' d hi X y
  exact he.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (tailRatio_nonneg U.order harmonics ht hσ _) hh (d+1)) (tailConstant_nonneg U ht))

/-- Apply the bound directly to a normalized growing mode. The pair
realizing all terms is chosen before the amplitude, Taylor degree,
horizontal position and derivative indices. -/
theorem smoothWave_mixed_tail (U : KernelData ε m)
    (hφ : Band.Bump ε φ) (hq : U.q = fun t => (signedDensity φ t:ℂ))
    (hσ : 0 ≤ σ) (hS : σ ≤ S) {D : ℕ → ℝ}
    (hg : Band.SmoothWave ε φ (U.α-1) σ a g) (hj : ∀ j, Band.JetBound ε g j (D j)) :
    ∃ v w : Jet (domain ε) m, HarmonicPair U.α ε φ σ a g v w ∧
      ∀ K, Agrees K U.α U.c U.χ → ∀ r : ℝ, |r| * waveCost S D 1 ≤ 1/32 →
      ∀ d : ℕ, ∀ i : Fin (m+1), ∀ h ≤ m-i.val, ∀ X : ℝ, ∀ y : domain ε,
        ‖mixedDerivative ε σ K (signedDensity φ) (r • firstWave g) i.val h X y -
           ∑ n ∈ Finset.range d, mixedTerm harmonics U hσ (pairData v w r) i h n X y‖ ≤
          (16 * (|r| * waveCost S D 1))^(d+1) * tailConstant U (waveCost S D m) := by
  obtain ⟨v,w,_,hp⟩ := harmonic_pair U.ha U.hb hφ U.small U.upper hσ U.order hg.mode
    (hg.smooth.of_le (by simp)).contDiffOn
  exact ⟨v,w,hp,fun _ hK _ hr d i _ hi X y =>
    hp.mixed_tail U hq hK hσ hS hj hg.smooth.continuous.measurable hr d i hi X y⟩

end GsqgSingular.GraphKernel
