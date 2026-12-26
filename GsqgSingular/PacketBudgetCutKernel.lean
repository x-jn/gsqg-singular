/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetGraphKernel
public import GsqgSingular.PacketBudgetCommScale

@[expose] public section

/-!
# Extraction with the finite-range Green kernel

The profile cutoff is equal to one on the central half interval and
vanishes outside the unit interval. The only comparison with the
primitive takes place in the range of the actual displacement.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphKernel (Tuple Agrees)

variable {I S : Type*} [Fintype I] [Nonempty S] {m a : ℕ}
    {K ρ B d Δ Ω R W : ℝ} {G : Grid} {C : ℤ → ℂ}
    {u : S → ℝ} {Y : I → ℝ}

theorem cutoff_commutator (T : S → Tuple I m)
    (hΩ : 1 ≤ Ω) (h : ∀ t, (T t).ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 1 ≤ Δ) (hd : 8 ≤ d)
    (χ : ℝ → ℝ) (hχ₀ : ∀ r, |r| ≤ 1/2 → χ r = 1)
    (hχ₁ : ∀ r, χ r ≠ 0 → |r| ≤ 1) (hχ : ∀ t r, (T t).χ r = χ (r/d))
    (hc : Summable (windowCost G (a+m+1) K ρ C))
    (hb : ∑' k, windowCost G (a+m+1) K ρ C k ≤ B)
    (hc' : Summable (windowCost G (a+m+1) K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G (a+m+1) K ρ (freqWindow G C) k ≤ B/Δ)
    (hR : ∀ t, mainFactor (T t) Ω ≤ R)
    (k : I → ℤ) (hk : ∀ t i, (T t).k i = G.freq (k i))
    (hu : ∀ t, 0 < u t) (hu₀ : ∀ t, u t ≤ W)
    (hY : ∀ i, 0 ≤ Y i) (ht : ∀ t i, chargedInput (T t) a K ρ Ω i ≤ u t * Y i)
    (j : I → ℕ) (hr : W * ∑ i, commMass B j Y i ≤ 1/8)
    (hrl : ∀ t, realTable (T t) j) (hη : ∀ x, (expansion G C x).im = 0)
    (hq : ∀ t z, ((T t).q z).im = 0) :
    let H := fun t => GraphKernel.cutoff χ d (T t).α (T t).c
    let X := fun t => commTerm (T t) G C j (u t)
    let F := jetPeak G a K ρ (fun t => (T t).ω) (commPitch k) X
    let η := expansion G C
    (∀ t, Summable fun v => ‖X t v‖) ∧
    (∀ n, BddAbove (Set.range fun t =>
      A (T t).ω (G.freq n) (pushValue (commPitch k) (X t) n))) ∧
    Summable F ∧
    ∑' n, F n ≤ d / Δ * (R * 2^m * (∑ i, commMass B j Y i) * markedMoment m) ∧
    ∀ t x (y : domain (T t).ε),
      let L := coordCLM (domain (T t).ε) m 0 y
      let U := commWave (T t) G C k j (u t) x
      Summable U ∧
      L (∑' n, U n) = (((u t)⁻¹:ℝ):ℂ) *
        ((actualPotential (T t) (H t) η j (x,y) -
          actualPotential (T t) (H t) (fun _ => η x) j (x,y) : ℝ) : ℂ) := by
  intro H
  have hd₁ : 1 ≤ d := by linarith
  have hd₀ := zero_lt_one.trans_le hd₁
  have h₁ (t r) (hn : (T t).χ r ≠ 0) : |r| ≤ d := by
    rw [hχ] at hn
    have he := hχ₁ _ hn
    rwa [abs_div,abs_of_pos hd₀,div_le_iff₀ hd₀,one_mul] at he
  have h₂ (t) : Agrees (H t) (T t).α (T t).c (T t).χ := by
    rw [show (T t).χ = fun r => χ (r/d) from funext (hχ t)]
    exact GraphKernel.agrees_cutoff (T t).α (T t).c hχ₀ hd
  exact graph_commutator T hΩ h hK hρ hΔ hd₁ h₁ hc hb hc' hb' hR k hk hu hu₀
    hY ht j hr hrl hη H h₂ hq

end GsqgSingular.PacketBudget
