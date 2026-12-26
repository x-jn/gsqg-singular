/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.LateIterationWindow
public import GsqgSingular.Horizontal.GraphContinuous

@[expose] public section

/-!
# Symmetry of the actual cutoff convolutions

Reality pairs opposite frequencies. Simultaneous reflection also
changes the vertical argument. The derivative cutoff has odd parity.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set Filter
open scoped Real ENNReal Topology
namespace GsqgSingular.LateIteration
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph

open PacketBudget
open scoped ComplexConjugate

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {W : Weights T}
  {G : Grid} {P : Moving} {J : ℝ≥0∞} {m i : ℕ} {K Δ B c ε : ℝ} {σ δ : ℂ}
  {u v : Space G J W (domain ε) m}

theorem Parity.add (h : Parity σ u) (h' : Parity σ v) : Parity σ (u+v) := by
  constructor
  · intro j t y
    simp only [coeff_add,add_apply,value_add,Pi.add_apply,h.1,h'.1,map_add]
  · intro j t y
    simp only [coeff_add,add_apply,value_add,Pi.add_apply,h.2,h'.2,mul_add]

theorem Parity.sub (h : Parity σ u) (h' : Parity σ v) : Parity σ (u-v) := by
  constructor
  · intro j t y
    simp only [coeff_sub,sub_apply,value_sub,Pi.sub_apply,h.1,h'.1,map_sub]
  · intro j t y
    simp only [coeff_sub,sub_apply,value_sub,Pi.sub_apply,h.2,h'.2,mul_sub]

theorem band_neg {y : ℝ} (hy : y ∈ domain ε) : -y ∈ domain ε := by
  rcases hy with h|h
  · exact Or.inr ⟨by linarith only [h.2],by linarith only [h.1]⟩
  · exact Or.inl ⟨by linarith only [h.2],by linarith only [h.1]⟩

omit [CompactSpace T] in
theorem value_hasSum {ι : Type*} {f : ι → C(T,Jet (domain ε) m)}
    {r : C(T,Jet (domain ε) m)} (h : HasSum f r) (t : T)
    {y : ℝ} (hy : y ∈ domain ε) :
    HasSum (fun i => value 0 (f i t) y) (value 0 (r t) y) := by
  simp only [value,Compactness.rep_of_mem _ hy]
  let L := (ContinuousMap.evalCLM ℂ (⟨y,hy⟩ : domain ε)).comp
    ((component (domain ε) m 0).comp (ContinuousMap.evalCLM ℂ t))
  exact L.hasSum h

variable {f : P.Paths G K (domain ε) m}

theorem Parity.mask {C : ℤ → ℂ} (h : Parity σ f) (hK : 0 ≤ K)
    (hc : Summable (windowCost G m K P.base C))
    (hconj : ∀ j, C (-j) = conj (C j)) (href : ∀ j, C (-j) = δ * C j) :
    Parity (δ*σ) ((P.admissible hK).mask G (domain ε) m C f) := by
  have h₀ := (P.admissible hK).mask_coeff hc f
  constructor
  · intro j t y
    have h₁ := value_hasSum ((Equiv.neg ℤ).hasSum_iff.mpr (h₀ (-j))) t y.property
    have h₂ := Complex.conjCLE.toContinuousLinearMap.hasSum (value_hasSum (h₀ j) t y.property)
    refine h₁.tsum_eq.symm.trans (Eq.trans (tsum_congr fun n => ?_) h₂.tsum_eq)
    simp only [Function.comp_apply,Equiv.neg_apply,show -j - -n = -(j-n) by abel,
      smul_apply,value_smul,Pi.smul_apply,smul_eq_mul]

    change C (-n) * value 0 (coeff f (-(j-n)) t) y =
      conj (C n * value 0 (coeff f (j-n) t) y)
    rw [hconj,h.1,map_mul]
  · intro j t y
    have h₁ := value_hasSum ((Equiv.neg ℤ).hasSum_iff.mpr (h₀ (-j))) t (band_neg y.property)
    have h₂ := (value_hasSum (h₀ j) t y.property).mul_left (δ*σ)
    refine h₁.tsum_eq.symm.trans (Eq.trans (tsum_congr fun n => ?_) h₂.tsum_eq)
    simp only [Function.comp_apply,Equiv.neg_apply,show -j - -n = -(j-n) by abel,
      smul_apply,value_smul,Pi.smul_apply,smul_eq_mul]
    rw [href,h.2]
    ring

theorem Parity.window (h : Parity σ f) (hK : 0 ≤ K) (hb : CutBound G Δ i m K P.base B c) :
    Parity σ (LateIteration.window hK Δ i f) := by
  simpa only [one_mul,LateIteration.window] using h.mask (δ := 1) hK hb.summable
    (fun j => (etaCoeff_conj G Δ i j).symm) (fun j => (etaCoeff_even G Δ i j).trans (one_mul _).symm)

theorem Parity.window_dx (h : Parity σ f) (hK : 0 ≤ K)
    (hb : CutBound G Δ i m K P.base B c) :
    Parity (-σ) ((P.admissible hK).mask G (domain ε) m (dxCoeff G (etaCoeff G Δ i)) f) := by
  rw [← neg_one_mul σ]
  refine h.mask hK hb.dx.1 ?_ ?_
  · intro j
    rw [dxCoeff,dxCoeff,G.freq_neg,Complex.ofReal_neg,map_mul,map_mul,
      Complex.conj_ofReal,Complex.conj_I,etaCoeff_conj]
    ring
  · intro j
    rw [dxCoeff,dxCoeff,G.freq_neg,Complex.ofReal_neg,etaCoeff_even]
    ring

end GsqgSingular.LateIteration
