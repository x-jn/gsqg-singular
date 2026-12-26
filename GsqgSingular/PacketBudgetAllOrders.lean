/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetExtraction

@[expose] public section

/-!
# The normalized multilinear cutoff estimate at all orders

The parameter u(t) is the amplitude used to normalize the error.
The estimate takes the time supremum before summing over frequencies.
It charges the window at horizontal order a + m + 1, with one
additional frequency moment, and uses no vertical input above m.
The geometric smallness depends on the unshifted weighted graph size,
not on the degree of the word being summed.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory
open GraphKernel (Tuple strip)

variable {I S : Type*} [Nonempty S] {m a : ℕ}
    {K ρ B d Δ Ω R W : ℝ} {G : Grid} {C : ℤ → ℂ}
    {u : S → ℝ} {Y : I → ℝ}

theorem all_order_commutator (T : S → Tuple I m)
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
    let X := fun t => commTerm (T t) G C j (u t)
    let F := jetPeak G a K ρ (fun t => (T t).ω) (commPitch k) X
    (∀ t, Summable fun v => ‖X t v‖) ∧
    (∀ n, BddAbove (Set.range fun t =>
      A (T t).ω (G.freq n) (pushValue (commPitch k) (X t) n))) ∧
    Summable F ∧
    ∑' n, F n ≤ d / Δ * (R * 2^m * (∑' i, commMass B j Y i) * markedMoment m) ∧
    ∀ t x (y : domain (T t).ε),
      let L := coordCLM (domain (T t).ε) m 0 y
      let U := commWave (T t) G C k j (u t) x
      (∀ w : ModeWord I, Integrable
        (maskedDensity (restrictModes (T t) w.2) (expansion G C) (j ∘ w.2) x y) strip) ∧
      Summable U ∧ HasSum (wordError (T t) G C k j (u t) x y) (L (∑' n, U n)) := by
  intro X F
  obtain ⟨t₀⟩ := ‹Nonempty S›
  have hW := (hu t₀).le.trans (hu₀ t₀)
  have h₀ := (mainFactor_nonneg (T t₀) hΩ).trans (hR t₀)
  have h₁ := mul_nonneg (zero_le_one.trans hd) h₀
  obtain ⟨ha,hb₀⟩ := comm_charge m hW h₁ hY hK hρ hΔ hc hb hc' hb' j hs hr
  have hh (t) := commTerm_bound (T t) hΩ (h t) hK hρ hd (hχ t) (hR t)
    (hu t) (hu₀ t) hY (ht t) k (hk t) j C
  obtain ⟨ha₁,ha₂,ha₃,ha₄⟩ := push_peak (D := fun t => domain (T t).ε) (X := X)
    hK hρ (fun t => (T t).scale) (commPitch k) ha hh
  exact ⟨ha₁,ha₂,ha₃,(ha₄.trans hb₀).trans_eq (by ring),
    fun t x y => extracted_all (T t) k (hk t) j (hu t) (by omega)
      hK hρ hc (ha₁ t) x y⟩

end GsqgSingular.PacketBudget
