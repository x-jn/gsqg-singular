/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetOriginal

@[expose] public section

/-!
# Full finite-carrier estimate for the unexpanded graph kernel

This result retains the exact kernel, the window and the signed grid
in its conclusion. It applies to a time-dependent family of carriers
with varying vertical domains. No condition on their zero modes is
needed, and the graph inputs need only have vertical order m.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open GraphKernel (Tuple Agrees)
open scoped ComplexConjugate

theorem symmetric_table {I : Type*} [Fintype I] {m : ℕ}
    (T : Tuple I m) (j : I → ℕ) (e : Equiv.Perm I)
    (hj : ∀ i, j (e i) = j i) (hk : ∀ i, T.k (e i) = -T.k i)
    (hv : ∀ i y, value 0 (T.u (e i)) y = conj (value 0 (T.u i) y)) :
    realTable T j := by
  intro b x y
  let f := fun i => slot (fun _ => (b:ℂ)) (j i) (T.k i) (T.u i) x y
  have hf (i) : conj (f i) = f (e i) := by
    simp only [f,slot,hj,hk,hv,GraphKernel.phase,← Complex.exp_conj,map_mul,map_pow,
      Complex.conj_I,Complex.conj_ofReal,Complex.ofReal_neg,neg_mul,mul_neg]
  have he : conj (∑ i, f i) = ∑ i, f i := by
    simp only [map_sum,hf]
    exact Equiv.sum_comp e f
  have hi := congrArg Complex.im he
  rw [Complex.conj_im] at hi
  change (∑ i, f i).im = 0
  linarith only [hi]

variable {I S : Type*} [Fintype I] [Nonempty S] {m a : ℕ}
    {K ρ B d Δ Ω R W : ℝ} {G : Grid} {C : ℤ → ℂ}
    {u : S → ℝ} {Y : I → ℝ}

theorem graph_commutator (T : S → Tuple I m)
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
    (hrl : ∀ t, realTable (T t) j) (hη : ∀ x, (expansion G C x).im = 0)
    (H : S → ℝ → ℝ → ℝ) (hH : ∀ t, Agrees (H t) (T t).α (T t).c (T t).χ)
    (hq : ∀ t z, ((T t).q z).im = 0) :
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
  intro X F η
  obtain ⟨ha₁,ha₂,ha₃,ha₄,hp⟩ := physical_commutator T hΩ h hK hρ hΔ hd hχ
    hc hb hc' hb' hR k hk hu hu₀ hY ht j hr hrl hη
  refine ⟨ha₁,ha₂,ha₃,ha₄,?_⟩
  intro t x y L U
  have hB : 0 ≤ B := (tsum_nonneg (windowCost_nonneg _ _ _ _ _)).trans hb
  have hn : 0 ≤ ∑ i, commMass B j Y i :=
    Finset.sum_nonneg fun i _ => mul_nonneg (by positivity) (hY i)
  have hr₀ := (mul_le_mul_of_nonneg_right (hu₀ t) hn).trans hr
  obtain ⟨_,_,hs,he⟩ := hp t x y
  exact ⟨hs,original_extract (T t) j (hH t) (hq t) hB hK hρ hΩ (h t)
    (regular_expansion hK hρ hΔ hc hb hc' hb') (ht t) hr₀ x y he⟩

end GsqgSingular.PacketBudget
