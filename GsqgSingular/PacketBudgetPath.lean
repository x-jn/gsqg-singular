/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetAllOrders
public import GsqgSingular.Horizontal.GraphContinuous
public import Mathlib.Analysis.Normed.Group.FunctionSeries

@[expose] public section

/-!
# Continuity of shifted word sums

The normalized commutator series has a summable majorant independent
of time. The input frequencies are fixed. The amplitude and the scale
inside the kernel may vary independently along the path.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphKernel (Tuple)

variable {I S : Type*} {m a : ℕ} {ε K ρ B d Δ Ω R W : ℝ}
    {G : Grid} {C : ℤ → ℂ} {u σ : S → ℝ} {Y : I → ℝ}

theorem uniform_charge [Nonempty S] (T : S → Tuple I m)
    (hΩ : 1 ≤ Ω) (h : ∀ t, (T t).ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 0 < Δ) (hd : 1 ≤ d)
    (hχ : ∀ t r, (T t).χ r ≠ 0 → |r| ≤ d)
    (hc : Summable (windowCost G (a+m+1) K ρ C))
    (hb : ∑' k, windowCost G (a+m+1) K ρ C k ≤ B)
    (hc' : Summable (windowCost G (a+m+1) K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G (a+m+1) K ρ (freqWindow G C) k ≤ B/Δ)
    (hR : ∀ t, mainFactor (T t) Ω ≤ R)
    (k : I → ℤ) (hk : ∀ t i, (T t).k i = G.freq (k i))
    (hu : ∀ t, 0 < u t) (hu₀ : ∀ t, u t ≤ W)
    (hY : ∀ i, 0 ≤ Y i) (ht : ∀ t i, chargedInput (T t) a K ρ Ω i ≤ u t * Y i)
    (j : I → ℕ) (hs : Summable (commMass B j Y))
    (hr : W * ∑' i, commMass B j Y i ≤ 1/2) :
    ∃ M : ShiftWord I → ℝ, Summable M ∧
      ∀ t z, ‖commTerm (T t) G C j (u t) z‖ ≤ M z := by
  obtain ⟨t₀⟩ := ‹Nonempty S›
  have hW := (hu t₀).le.trans (hu₀ t₀)
  have h₀ := (mainFactor_nonneg (T t₀) hΩ).trans (hR t₀)
  have h₁ := mul_nonneg (zero_le_one.trans hd) h₀
  obtain ⟨hM,_⟩ := comm_charge m hW h₁ hY hK hρ hΔ hc hb hc' hb' j hs hr
  refine ⟨_,hM,fun t z => ?_⟩
  have hh := commTerm_bound (T t) hΩ (h t) hK hρ hd (hχ t) (hR t)
    (hu t) (hu₀ t) hY (ht t) k (hk t) j C z
  exact (norm_le_A (T t).scale _ _).trans ((le_mul_of_one_le_left
    (A_nonneg (T t).scale _ _) (gridWeight_one G a hK hρ _)).trans hh)

variable [TopologicalSpace S]

theorem push_continuous {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {X : S → I → E} {M : I → ℝ} (pitch : I → ℤ) (hM : Summable M)
    (h : ∀ t i, ‖X t i‖ ≤ M i) (hc : ∀ i, Continuous fun t => X t i) (n : ℤ) :
    Continuous (fun t => pushValue pitch (X t) n) :=
  continuous_tsum (f := fun i : pitch ⁻¹' ({n} : Set ℤ) => fun t => X t i)
    (fun i => hc i) (hM.subtype _) (fun i t => h t i)

theorem comm_continuous [FirstCountableTopology S] (D : KernelData ε m) (hσ : ∀ t, 0 ≤ σ t)
    (k : I → ℝ) (U : S → I → Jet (domain ε) m)
    (hsc : Continuous σ) (hU : ∀ i, Continuous fun t => U t i)
    (hu : ∀ t, 0 < u t) (huc : Continuous u)
    (G : Grid) (C : ℤ → ℂ) (j : I → ℕ) (z : ShiftWord I) :
    Continuous (X := S) (Y := Jet (domain ε) m) (fun t => commTerm (D.tuple (hσ t) k (U t)) G C j (u t) z) := by
  let V := fun t i => U t (z.1.2 i)
  have hV : Continuous V := continuous_pi fun i => hU _
  have hX (q : Fin (z.1.1+1) → ℝ) :=
    D.output_continuous (k := fun _ => q) hsc hσ continuous_const hV
  have h₀ : Continuous (fun t => ((u t)⁻¹ : ℝ)) := huc.inv₀ fun t => (hu t).ne'
  exact (Complex.continuous_ofReal.comp h₀).smul ((continuous_const (y :=
    jointCoefficient C (j ∘ z.1.2) z.2)).smul
    ((hX ((k ∘ z.1.2) + jointShift G z.2)).sub (hX (k ∘ z.1.2))))

end GsqgSingular.PacketBudget
