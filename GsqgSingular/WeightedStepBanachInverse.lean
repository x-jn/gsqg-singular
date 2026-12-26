/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepBanach
public import GsqgSingular.WeightedStepTraceRank

@[expose] public section

/-!
# A single family of inverses for the moving clocks

The endpoint data precede all clocks. Each clock then determines a
unique family of complex linear operators. The exact estimates, the
tail, and compactness of every initial trace hold simultaneously for
all finite caps and every radius divisor in the stated range.
-/

noncomputable section

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1800000

namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open Horizontal.Capped (Grid Space coeff finite_coeff)
open LateGraph (observation)
open FirstScale (growth duration)
open scoped ENNReal LateGraph.Moving

variable {α ε R : ℝ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem moving_banach (M : ℕ) (E : ℝ) (b : ℕ) (hb : 30*⌈E⌉₊+200 ≤ b) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f →
      ∃ (U : ℝ → Graph (density φ) →L[ℝ] Graph (density φ)) (Y : ℝ → Graph (density φ)),
      ∀ {s c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ hT : TimeChange.Evolution s (scaleQ L) (duration c₀ f L) f E lam B,

      let Q := scaleQ L
      let S := duration c₀ f L
      let H := growth f L
      let D := Q^(earlyExp E b)
      let T := clockSchedule hT (scaleQ_pos L)
      ∃ (F : Family ε M s) (h : SelectedAt w σ T U Y L f S F),
      ∀ P ∈ Icc (1:ℝ) (L^20), ∃ hd : DiscardScale L P f Q S H s D,
      ∀ c ≥ movingFloor α E M b, ∀ G : Grid, ∀ K : ℝ, 0 ≤ K →
        let J := ENNReal.ofReal K
        let O := GraphExtension.full (hd.output α b c)
        let Z := graphSeminorm (O.Z (observation w σ M)) G J
        let Inv := h.cappedCLM hd G K b c
        let hs := hd.start.2.trans (neg_nonpos.mpr hd.duration.le)
        (∀ F', SelectedAt w σ T U Y L f S F' → F' = F) ∧
        ‖Inv‖ ≤ O.jetCost M * (C * sourceCost M L P S H D) ∧
        (∀ m : ℕ, IsCompactOperator (h.startCLM hs m G K J J hd.weights hd.weights)) ∧
        ∀ N : Space G J hd.weights (domain ε) M,
        let YN := sourceNorm w K L P f Q S H D b c G (coeff N)
        (sourcePrices w K L P f Q S H D b c G (coeff N)).Nonempty ∧
        (∀ j, coeff (Inv N) j = common (-(Q^2)) (projected G K F (coeff N) j)) ∧
        (∀ j, IsResponse w T (G.freq j) ((labels G K).indicator (coeff N) j)
          (projected G K F (coeff N) j)) ∧
        Z (Inv N) ≤ C * YN ∧

        Summable (tailMass G K (coeff N)) ∧
        (∑' j, tailMass G K (coeff N) j) ≤
          Q^(discardPower α M b c) * Real.exp (-(baseRadius f P / 2 * K)) * YN := by
  obtain ⟨C,hC,hu⟩ := moving_inverse w σ M E b hb
  refine ⟨C,hC,?_⟩
  filter_upwards [hu,discard_clock (w := w) σ E] with L hL hscale
  intro f hf
  obtain ⟨U,Y,hf'⟩ := hL hf
  refine ⟨U,Y,?_⟩
  intro s c₀ lam B hc₀ hT Q S H D T
  obtain ⟨F,h,_,_,_,hN⟩ := hf' hc₀ hT
  refine ⟨F,h,?_⟩
  intro P hP
  have hd : DiscardScale L P f Q S H s D := by
    simpa only [Q,S,H,D,Hyperplane.growth_eq] using hscale hf hc₀ hP.1 hT (earlyExp E b)
  refine ⟨hd,?_⟩
  intro c hc G K hK J O Z Inv hs
  have hn (N : Space G J hd.weights (domain ε) M) :=
    (finite_source w hd hK b c (finite_coeff N)).1
  have ht (N : Space G J hd.weights (domain ε) M) :=
    (hN G K (coeff N)).2.2 hc hP hK (hn N)
  refine ⟨fun _ h' => h'.unique h hs,
    h.capped_operator_norm hd G K b c hK hC.le (fun N => (ht N).1),
    fun m => h.compact_start hs m G K J J hd.weights hd.weights,?_⟩

  intro N YN
  exact ⟨hn N,h.capped_coeff hd G K b c N,(hN G K (coeff N)).1,
    h.capped_bound hd G K b c hK N (ht N).1,(ht N).2⟩

end GsqgSingular.WeightedStep

