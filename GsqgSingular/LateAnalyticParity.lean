/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateAnalyticDefs
public import GsqgSingular.LateIterationParity
public import GsqgSingular.GraphKernelSymmetry

@[expose] public section

/-!
# Conjugation and simultaneous reflection of the nonlinear lattice potential
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal

open scoped ComplexConjugate
namespace GsqgSingular.LateGraph.Moving.Stretch
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateIteration GraphKernel

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {ε : ℝ} {m : ℕ} {W : Weights T} {G : Grid} {J : ℝ≥0∞}
    {D : KernelData ε m} {ι : Type*}

/-- The sign is imposed on the genuine profile in the kernel. -/
structure Symmetric (D : KernelData ε m) : Prop where
  profile : ∃ p : ℝ → ℝ, Function.Odd p ∧ D.q = fun y => (p y : ℂ)
  window : Function.Even D.χ

theorem conjugate_input {u : Space G J W (domain ε) m}
    (hu : Parity (-1) u) (j : ℤ) (t : T) :
    value 0 (coeff u (-j) t) = fun y => conj (value 0 (coeff u j t) y) := by
  funext y
  by_cases hy : y ∈ domain ε
  · exact hu.1 j t ⟨y,hy⟩
  · simp [value, Compactness.rep,hy]

theorem reflect_input {u : Space G J W (domain ε) m}
    (hu : Parity (-1) u) (j : ℤ) (t : T) :
    value 0 (coeff u (-j) t) = oddInput (value 0 (coeff u j t)) := by
  funext y
  by_cases hy : y ∈ domain ε
  · simpa only [oddInput,neg_neg,neg_one_mul] using hu.2 j t ⟨-y,band_neg hy⟩
  · have hn : -y ∉ domain ε := fun hn => hy (by simpa using band_neg hn)
    simp [value, Compactness.rep,hy,hn,oddInput]

section Result
variable [Fintype ι] [Nonempty ι] [DecidableEq ι] {ω : ℝ}

theorem value_result (D : KernelData ε m) (hω : 0 ≤ ω) (k : ι → ℝ)
    (u : ι → Jet (domain ε) m) (y : domain ε) :
    value 0 (D.result hω k u) y =
      mode D.α D.c D.χ D.q ω k (fun i => value 0 (u i)) y := by
  rw [value, Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)]
  exact D.output_apply hω k u y

theorem Symmetric.result (hD : Symmetric D) (hω : 0 ≤ ω) (k : ι → ℝ)
    (u v : ι → Jet (domain ε) m)
    (hc : ∀ i, value 0 (v i) = fun y => conj (value 0 (u i) y))
    (hr : ∀ i, value 0 (v i) = oddInput (value 0 (u i))) (y : domain ε) :
    value 0 (D.result hω (-k) v) y = conj (value 0 (D.result hω k u) y) ∧
    value 0 (D.result hω (-k) v) (-y.val) = value 0 (D.result hω k u) y := by
  obtain ⟨p,hp,hq⟩ := hD.profile
  have hi := D.integrand_integrable hω k u y
  unfold KernelData.integrand at hi
  rw [hq] at hi
  rw [value_result, value_result,
    show value 0 (D.result hω (-k) v) (-y.val) = _ from
      value_result D hω (-k) v ⟨-y.val,band_neg y.property⟩, hq]
  constructor
  · simp only [hc]
    exact (mode_conj hi).2
  · simp only [hr]
    exact (mode_reflect hD.window hp hi).2

variable [FirstCountableTopology T]

theorem Symmetric.tuple (hD : Symmetric D)
    {u : ι → Space G J W (domain ε) m} (hu : ∀ i, Parity (-1) (u i))
    (k : ι → ℤ) (t : T) (y : domain ε) :
    let L := fun a => D.kernel W (fun i => G.freq (a i)) (paths u a) t
    value 0 (L (-k)) y = conj (value 0 (L k) y) ∧
      value 0 (L (-k)) (-y.val) = value 0 (L k) y := by
  dsimp only
  simp only [Pi.neg_apply, Grid.freq_neg]
  exact hD.result (W.ω_pos t).le (fun i => G.freq (k i))
    (fun i => coeff (u i) (k i) t) (fun i => coeff (u i) (-(k i)) t)
    (fun i => conjugate_input (hu i) (k i) t) (fun i => reflect_input (hu i) (k i) t) y

end Result

theorem parity_sum {f : ι → Space G J W (domain ε) m}
    {r : Space G J W (domain ε) m} {σ : ℂ} (h : HasSum f r)
    (hf : ∀ i, Parity σ (f i)) : Parity σ r := by
  have he (j : ℤ) : HasSum (fun i => coeff (f i) j) (coeff r j) :=
    (atIndex G J W (domain ε) m j).hasSum h
  constructor
  · intro j t y
    have h₁ := value_hasSum (he (-j)) t y.property
    have h₂ := Complex.conjCLE.toContinuousLinearMap.hasSum (value_hasSum (he j) t y.property)
    exact h₁.tsum_eq.symm.trans (Eq.trans (tsum_congr fun i => (hf i).1 j t y) h₂.tsum_eq)
  · intro j t y
    have h₁ := value_hasSum (he (-j)) t (band_neg y.property)
    have h₂ := (value_hasSum (he j) t y.property).mul_left σ
    exact h₁.tsum_eq.symm.trans (Eq.trans (tsum_congr fun i => (hf i).2 j t y) h₂.tsum_eq)

theorem parity_family [Fintype ι] {U : ι → Weights T}
    (F : Family G U W (domain ε) m) (u : ∀ i, Space G J (U i) (domain ε) m)
    (h : ∀ (k : ι → ℤ) (t : T) (y : domain ε),
      let L := fun a => F.symbol a (paths u a) t
      value 0 (L (-k)) y = conj (value 0 (L k) y) ∧
        value 0 (L (-k)) (-y.val) = value 0 (L k) y) :
    Parity 1 (F.operator J u) := by
  constructor
  · intro j t y
    have h₁ := value_hasSum ((Equiv.neg (ι → ℤ)).hasSum_iff.mpr (F.coefficient u (-j)))
      t y.property
    have h₂ := Complex.conjCLE.toContinuousLinearMap.hasSum
      (value_hasSum (F.coefficient u j) t y.property)
    refine h₁.tsum_eq.symm.trans (Eq.trans (tsum_congr fun k => ?_) h₂.tsum_eq)
    simp only [Function.comp_apply,Equiv.neg_apply,Pi.neg_apply,Finset.sum_neg_distrib,
      neg_inj]
    split
    · exact (h k t y).1
    · simp [value]
  · intro j t y
    rw [one_mul]
    have h₁ := value_hasSum ((Equiv.neg (ι → ℤ)).hasSum_iff.mpr (F.coefficient u (-j)))
      t (band_neg y.property)
    have h₂ := value_hasSum (F.coefficient u j) t y.property
    refine h₁.tsum_eq.symm.trans (Eq.trans (tsum_congr fun k => ?_) h₂.tsum_eq)
    simp only [Function.comp_apply,Equiv.neg_apply,Pi.neg_apply,Finset.sum_neg_distrib,
      neg_inj]
    split
    · exact (h k t y).2
    · simp [value,Compactness.rep_of_mem _ (band_neg y.property)]

theorem Symmetric.family [FirstCountableTopology T] (hD : Symmetric D)
    (hw : ∀ t, W.w t ≤ 1) (n : ℕ)
    {u : Fin (n+1) → Space G J W (domain ε) m} (hu : ∀ i, Parity (-1) (u i)) :
    Parity 1 (((graph G W D hw).family n).operator J u) :=
  parity_family _ _ (hD.tuple hu)


variable {P : Moving} {K : ℝ} (S : Stretch P) {σ : ℂ}

theorem parity_toPlain {u : P.Paths G K (domain ε) m}
    (hu : Parity σ u) : Parity σ (S.toPlain u) := by
  simpa only [Parity, coeff_toPlain] using hu

theorem parity_ofPlain {u : S.Plain G K (domain ε) m}
    (hu : Parity σ u) : Parity σ (S.ofPlain u) := by
  simpa only [Parity, coeff_ofPlain] using hu

theorem Qterm_parity (hD : Symmetric D) (n : ℕ)
    {u : Fin (n+2) → P.Paths G K (domain ε) m} (hu : ∀ i, Parity (-1) (u i)) :
    Parity 1 (S.Qterm D n u) :=
  S.parity_ofPlain (hD.family S.plain_le (n+1) (fun i => S.parity_toPlain (hu i)))

theorem Q_parity (hD : Symmetric D) {u : P.Paths G K (domain ε) m}
    (hs : 8 * ‖S.toPlain u‖ < 1) (hu : Parity (-1) u) : Parity 1 (S.Q D u) :=
  parity_sum (S.Q_hasSum D hs) (fun n => S.Qterm_parity hD n (fun _ => hu))

end GsqgSingular.LateGraph.Moving.Stretch
