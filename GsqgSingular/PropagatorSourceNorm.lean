module

public import GsqgSingular.PropagatorLeast
public import GsqgSingular.PropagatorClock

@[expose] public section

/-! # The source norm and its physical tail bound

The nonemptiness condition says that the source admits summable
controls at the fixed scales. The infimum is attained simultaneously
at the least nonnegative control of every kind and every frequency.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Horizontal.VerticalJet
open WeightedStep (price)
open Horizontal.Capped (Grid)
open Band (Scales density)
open Hyperplane (scaleQ scaleMu scaleQ_tendsto Tuned)
open FirstScale (duration)

variable {ε α L K P Q S f h s D R : ℝ} {φ : ℝ → ℝ}
    {b c M : ℕ} {w : StripProfile α ε φ}
    {G : Grid} {F : ℤ → C(Icc s 0,Jet (domain ε) M)}

def sourcePrices (w : StripProfile α ε φ) (K L P f Q S h D : ℝ)
    (b c : ℕ) (G : Grid) (F : ℤ → C(Icc s 0,Jet (domain ε) M)) : Set ℝ :=
  {z | ∃ (a u : ℤ → ℝ) (J : ℤ → ℕ → ℝ),
    (∀ j, CappedSource w K L P f Q S h b c (G.freq j) (a j) (u j) (J j) (F j)) ∧
    Summable (fun j => price M L P D (G.freq j) (a j) (u j) (J j)) ∧
    z = ∑' j, price M L P D (G.freq j) (a j) (u j) (J j)}

def sourceNorm (w : StripProfile α ε φ) (K L P f Q S h D : ℝ)
    (b c : ℕ) (G : Grid) (F : ℤ → C(Icc s 0,Jet (domain ε) M)) : ℝ :=
  sInf (sourcePrices w K L P f Q S h D b c G F)

theorem sourceNorm_least (H : DiscardScale L P f Q S h s D)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) :
    ∃ (a u : ℤ → ℝ) (J : ℤ → ℕ → ℝ),
      (∀ j, CappedSource w K L P f Q S h b c (G.freq j) (a j) (u j) (J j) (F j)) ∧
      (∀ j g i A, CappedSource w K L P f Q S h b c (G.freq j) g i A (F j) →
        a j ≤ g ∧ u j ≤ i ∧ ∀ n ≤ M, J j n ≤ A n) ∧
      Summable (fun j => price M L P D (G.freq j) (a j) (u j) (J j)) ∧
      sourceNorm w K L P f Q S h D b c G F =
        ∑' j, price M L P D (G.freq j) (a j) (u j) (J j) := by
  obtain ⟨_,a₀,u₀,J₀,h₀,hp₀,_⟩ := hF
  choose a u J h hle using fun j => (h₀ j).least
  have hL := zero_lt_one.trans_le H.large
  have hP := zero_le_one.trans H.divisor
  have hD := zero_le_one.trans H.early
  have hs := Summable.of_nonneg_of_le (fun j => (h j).price_nonneg hL hP hD)
    (fun j => price_mono hL hP hD (hle j _ _ _ (h₀ j)) (G.freq j)) hp₀
  refine ⟨a,u,J,h,hle,hs,?_⟩
  unfold sourceNorm
  apply IsLeast.csInf_eq
  refine ⟨⟨a,u,J,h,hs,rfl⟩,?_⟩
  rintro _ ⟨a',u',J',h',hs',rfl⟩
  exact hs.tsum_le_tsum (fun j => price_mono hL hP hD (hle j _ _ _ (h' j)) (G.freq j)) hs'

theorem ev_discard (H : DiscardScale L P f Q S h s D) (hK : 0 ≤ K)
    (hF : (sourcePrices w K L P f Q S h D b c G F).Nonempty) :
    Summable (tailMass G K F) ∧
      (∑' j, tailMass G K F j) ≤
        Q^(discardPower α M b c) * Real.exp (-(baseRadius f P / 2 * K)) *
          sourceNorm w K L P f Q S h D b c G F := by
  obtain ⟨a,u,J,h,_,hs,he⟩ := sourceNorm_least H hF
  rw [he]
  exact ev_discard_controls H hK h hs

variable [IsProbabilityMeasure (density φ)]

include w in
theorem discard_clock (σ : Scales (α-1) R ε) (E : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ {s f c₀ P : ℝ} {lam B : ℝ → ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f → c₀ ∈ Ioc (0:ℝ) 1 → 1 ≤ P →
      TimeChange.Evolution s (scaleQ L) (duration c₀ f L) f E lam B →
      ∀ d : ℕ, DiscardScale L P f (scaleQ L) (duration c₀ f L) (f*scaleMu L) s (scaleQ L ^ d) := by
  filter_upwards [motion_windows σ w.bump.profile E,eventually_ge_atTop (1:ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop 1,scaleQ_tendsto.eventually_ge_atTop 2]
    with L hm hL hl hq
  intro s f c₀ P lam B hf hc hp h d
  obtain ⟨he,hs,hS,_⟩ := hm hf hc h
  have hf' := hf.pos σ w.bump.profile
  have hLQ := scale_dominates_power hL (m := 1) (by simpa using hl)
  rw [pow_one] at hLQ
  exact ⟨hL,hq,hLQ,hp,one_le_pow₀ (one_le_two.trans hq),hf',hS,
    mul_nonneg hf'.le hf.small.1.le,hs,he.1⟩

end GsqgSingular.Propagator
