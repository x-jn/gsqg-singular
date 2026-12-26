/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetSmall

@[expose] public section

/-!
# The finite-carrier cutoff commutator for the actual primitive

The conclusion compares two increments of the graph potential without
postulating convergence of either Taylor series. One common smallness
bound suffices for their identification and for the estimate of the
sum of the normalized frequency suprema. The mean is retained.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory
open GraphKernel (Tuple strip)

variable {I S : Type*} [Fintype I] [Nonempty S] {m a : ℕ}
    {K ρ B d Δ Ω R W : ℝ} {G : Grid} {C : ℤ → ℂ}
    {u : S → ℝ} {Y : I → ℝ}

theorem physical_commutator (T : S → Tuple I m)
    (hΩ : 1 ≤ Ω) (h : ∀ t, (T t).ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 1 ≤ Δ) (hd : 1 ≤ d)
    (hχ : ∀ t r, (T t).χ r ≠ 0 → |r| ≤ d)
    (hc : Summable (windowCost G (a+m+1) K ρ C))
    (hb : ∑' k, windowCost G (a+m+1) K ρ C k ≤ B)
    (hc' : Summable (windowCost G (a+m+1) K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G (a+m+1) K ρ (freqWindow G C) k ≤ B/Δ)
    (hR : ∀ t, mainFactor (T t) Ω ≤ R)
    (k : I → ℤ) (hk : ∀ t i, (T t).k i = G.freq (k i))
    (hu : ∀ t, 0 < u t) (hu₀ : ∀ t, u t ≤ W)
    (hY : ∀ i, 0 ≤ Y i) (ht : ∀ t i, chargedInput (T t) a K ρ Ω i ≤ u t * Y i)
    (j : I → ℕ) (hr : W * ∑ i, commMass B j Y i ≤ 1/8)
    (hrl : ∀ t, realTable (T t) j) (hη : ∀ x, (expansion G C x).im = 0) :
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
      let live := jumpPotential (T t) η j x y
      let frozen := jumpPotential (T t) (fun _ => η x) j x y
      Integrable live strip ∧ Integrable frozen strip ∧ Summable U ∧
      L (∑' n, U n) = (((u t)⁻¹:ℝ):ℂ) *
        ((∫ z, live z ∂strip) - ∫ z, frozen z ∂strip) := by
  intro X F η
  have hB : 0 ≤ B := (tsum_nonneg (windowCost_nonneg _ _ _ _ _)).trans hb
  have hn : 0 ≤ ∑ i, commMass B j Y i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hY i)
  have hs : W * ∑' i, commMass B j Y i ≤ 1/2 := by
    rw [tsum_fintype]
    linarith only [hr]
  obtain ⟨ha₁,ha₂,ha₃,ha₄,hp⟩ := all_order_commutator T hΩ h hK hρ
    (zero_lt_one.trans_le hΔ) hd hχ hc hb hc' hb' hR k hk hu hu₀ hY ht j
    (hasSum_fintype _).summable hs
  rw [tsum_fintype (commMass B j Y)] at ha₄
  refine ⟨ha₁,ha₂,ha₃,ha₄,?_⟩
  intro t x y L U live frozen
  obtain ⟨hi,hs₁,hz⟩ := hp t x y
  have hr₀ := (mul_le_mul_of_nonneg_right (hu₀ t) hn).trans hr
  have h₁ := regular_expansion hK hρ hΔ hc hb hc' hb'
  have h₂ := regular_frozen hB h₁ x
  have h₃ := jump_small (T t) j hB hK hρ hΩ (h t) h₁ (ht t) hr₀ x y
  have h₄ := jump_small (T t) j hB hK hρ hΩ (h t) h₂ (ht t) hr₀ x y
  obtain ⟨hv,hf,he⟩ := extraction_increment (T t) k (hk t) j (hrl t) hη x y hi hz
    (jump_measurable (T t) j h₁.1 _ _) h₃ (jump_measurable (T t) j h₂.1 _ _) h₄
  exact ⟨hv,hf,hs₁,he⟩

end GsqgSingular.PacketBudget
