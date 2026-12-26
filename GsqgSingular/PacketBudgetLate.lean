/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCutKernel
public import GsqgSingular.LateGraphSynthesis

@[expose] public section

/-!
# Extraction for the actual late window

This specializes the Green-kernel commutator to the Gevrey window η₀.
Its Fourier coefficients, moment and pointwise reconstruction are
obtained from the signed-lattice estimates on the same scaled period.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet Filter StripTimes
open GraphKernel (Tuple)
open LateGraph (CutBound eta etaCoeff)

variable {I S : Type*} [Fintype I] [Nonempty S] {m a : ℕ}
    {K ρ B c d Δ Ω R W : ℝ} {G : Grid}
    {u : S → ℝ} {Y : I → ℝ}

theorem cut_zero (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hB : 0 ≤ B)
    (hw : CutBound G Δ 0 a K ρ B c) :
    let C := etaCoeff G Δ 0
    Summable (windowCost G a K ρ C) ∧ (∑' k, windowCost G a K ρ C k) ≤ B ∧
    Summable (windowCost G a K ρ (freqWindow G C)) ∧
    (∑' k, windowCost G a K ρ (freqWindow G C) k) ≤ B/Δ ∧
    expansion G C = fun x => (eta G Δ 0 x:ℂ) := by
  intro C
  have hm : windowCost G a K ρ (freqWindow G C) =
      LateGraph.derivativeCost G a K ρ C :=
    funext fun n => freqWindow_cost _ _ _ _ _ _
  have hl : Real.log ((0:ℕ)+2:ℝ) ≤ 1 := by
    simpa only [Nat.cast_zero,zero_add,show (2:ℝ)-1 = 1 by norm_num] using
      Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)
  have hb := hw.total.trans (mul_le_of_le_one_right hB hl)
  have hη : expansion G C = fun x => (eta G Δ 0 x:ℂ) :=
    funext fun x => (hw.synthesis hK hρ x).tsum_eq
  have hc' : Summable (windowCost G a K ρ (freqWindow G C)) := by
    rw [hm]
    exact hw.derivative
  have hb' : ∑' k, windowCost G a K ρ (freqWindow G C) k ≤ B/Δ := by
    rw [hm]
    exact hw.first
  exact ⟨hw.summable,hb,hc',hb',hη⟩

theorem late_commutator (T : S → Tuple I m)
    (hΩ : 1 ≤ Ω) (h : ∀ t, (T t).ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 1 ≤ Δ) (hd : 8 ≤ d)
    (χ : ℝ → ℝ) (hχ₀ : ∀ r, |r| ≤ 1/2 → χ r = 1)
    (hχ₁ : ∀ r, χ r ≠ 0 → |r| ≤ 1) (hχ : ∀ t r, (T t).χ r = χ (r/d))
    (hB : 0 ≤ B) (hw : CutBound G Δ 0 (a+m+1) K ρ B c)
    (hR : ∀ t, mainFactor (T t) Ω ≤ R)
    (k : I → ℤ) (hk : ∀ t i, (T t).k i = G.freq (k i))
    (hu : ∀ t, 0 < u t) (hu₀ : ∀ t, u t ≤ W)
    (hY : ∀ i, 0 ≤ Y i) (ht : ∀ t i, chargedInput (T t) a K ρ Ω i ≤ u t * Y i)
    (j : I → ℕ) (hr : W * ∑ i, commMass B j Y i ≤ 1/8)
    (hrl : ∀ t, realTable (T t) j)
    (hq : ∀ t z, ((T t).q z).im = 0) :
    let C := etaCoeff G Δ 0
    let H := fun t => GraphKernel.cutoff χ d (T t).α (T t).c
    let X := fun t => commTerm (T t) G C j (u t)
    let F := jetPeak G a K ρ (fun t => (T t).ω) (commPitch k) X
    let η := fun x => (eta G Δ 0 x:ℂ)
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
  intro C
  obtain ⟨hs,hb,hc',hb',hη⟩ := cut_zero hK hρ hB hw
  have he (x) : (expansion G C x).im = 0 := by rw [hη]; rfl
  have hh := cutoff_commutator (C := C) T hΩ h hK hρ hΔ hd χ hχ₀ hχ₁ hχ
    hs hb hc' hb' hR k hk hu hu₀ hY ht j hr hrl he hq
  rw [hη] at hh
  exact hh

theorem late_parameters {α H C ρ c P : ℝ}
    (ha : 1 < α) (hu : α < 2) (hH : 0 ≤ H) (hC : 0 ≤ C) (hρ : 0 < ρ)
    (hc : 0 < c) (hP : 0 < P) (m : ℕ) (A M₀ : ℝ) :
    ∃ (B : ℕ → ℝ) (c₀ : ℝ), (∀ a, 0 < B a) ∧ 0 < c₀ ∧
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let l := Scales.L b i
      8 ≤ radius α 20 l ∧ 1 ≤ radius α 30 l ∧ 0 ≤ cap C l ∧
      (∀ a, CutBound (LateGraph.grid H l) (radius α 30 l) 0 a (cap C l) ρ (B a) c₀) ∧
      ∀ W M R : ℝ, 0 ≤ W → 0 ≤ M →
      ((W ≤ edge c l ∧ M ≤ q l ^ P) ∨ (W ≤ start l ∧ M ≤ M₀)) →
      R ≤ q l ^ A →
      W * M ≤ 1/8 ∧
      radius α 20 l / radius α 30 l * (R * 2^m * M * markedMoment m) ≤ epsilon l^3 := by
  obtain ⟨B,c₀,hB,hc₀,ht⟩ := LateGraph.pk_cut ha hu hH hC hρ
  have hd := radius_large (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 20)
    (by norm_num : (0:ℝ) < 1/8) 0
  refine ⟨B,c₀,hB,hc₀,?_⟩
  filter_upwards [Scales.eventually_all_L ht,Scales.eventually_all_L hd,
    commutator_scales ha hu hc hP m A M₀] with b hb hd₀ hs i
  have hi := hd₀ i
  rw [Real.rpow_zero] at hi
  exact ⟨by linarith only [hi],(hs i).2.1,sq_nonneg _,
    fun a => hb i a 0 (Nat.zero_le _),(hs i).2.2⟩

end GsqgSingular.PacketBudget
