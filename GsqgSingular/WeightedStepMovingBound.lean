/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepMovingSeed

@[expose] public section

/-!
# Energy of the selected moving response expressed in actual jet paths

The result applies to every response satisfying the endpoint condition.
The bound therefore applies to a difference without changing the
choice of terminal constraint or either frequency threshold.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Filter Propagator Hyperplane Horizontal.VerticalJet
open Propagator.StripProfile (traceDegree)
open Band (Scales density)
open FirstScale (growth duration)

variable {α ε R s δ k e L μ f η r₀ Q P S H : ℝ} {φ : ℝ → ℝ} {M b : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem motionEnergy_eq {X X' : ℝ → FullGraph (density φ)}
    (hs : s ≤ 0) (he : EqOn X X' (Icc s 0)) (L P f Q S H : ℝ) (b M : ℕ) (k : ℝ) :
    motionEnergy w σ L P f Q S H b M s k X =
      motionEnergy w σ L P f Q S H b M s k X' := by
  apply vSup_eq_on
  intro r hr
  rw [extendLeft,extendLeft,pairPath,pairPath,
    he (show max s r ∈ Icc s 0 from ⟨le_max_left _ _,max_le hs hr.2⟩)]

abbrev EnergyEstimate (L P f Q S H : ℝ) (b : ℕ) (C D k a i : ℝ)
    (X : Course ε M s) : Prop :=
  let V := motionEnergy w σ L P f Q S H b M s k (fun r => w.embed M (extend X r))
  0 ≤ V ∧ V ≤ C * linearCost L P k * (1/L^78) * a + D * i

theorem energy_enlarge {C C' D a i : ℝ} {X : Course ε M s} (hL : 1 ≤ L) (hp : 1 ≤ P)
    (ha : 0 ≤ a) (hc : C ≤ C') (h : EnergyEstimate w σ L P f Q S H b C D k a i X) :
    EnergyEstimate w σ L P f Q S H b C' D k a i X := by
  have h₀ := zero_lt_one.trans_le hL
  refine ⟨h.1,h.2.trans (add_le_add ?_ le_rfl)⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (zero_le_one.trans (linearCost_one hL hp k))) (by positivity)) ha

variable [IsProbabilityMeasure (density φ)]

theorem selected_low_energy (M : ℕ) (E : ℝ) (b : ℕ) (hb : 30*⌈E⌉₊+200 ≤ b) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f k : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f → k ∈ Ioc (0:ℝ) (7/2) →
      ∃ U Y, Choice (density φ) (α-1) (f*k) (f * scaleMu L) U Y ∧
      ∀ {s c₀ : ℝ} {lam B : ℝ → ℝ}, c₀ ∈ Ioc (0:ℝ) 1 →
      ∀ hT : TimeChange.Evolution s (scaleQ L) (duration c₀ f L) f E lam B,
      ∃ v : Window (density φ) (α-1) R L (scaleMu L) f k (Real.sqrt (scaleQ L))⁻¹
        ((L^78)⁻¹) (-duration c₀ f L) (clockSchedule hT (scaleQ_pos L)) U Y,
      ∀ {N X : Course ε M s},
        IsResponse w (clockSchedule hT (scaleQ_pos L)) k N X → LowInitial w σ v N X →
        ∀ {P a i : ℝ} {c : ℕ} {A : ℕ → ℝ}, 1 ≤ P →
          MovingSource w L P f (scaleQ L) (duration c₀ f L) (growth f L) b c k a i A N →
          EnergyEstimate w σ L P f (scaleQ L) (duration c₀ f L) (growth f L)
            b C (scaleQ L^(earlyExp E b)) k a i X := by
  obtain ⟨C,hC,hlow⟩ := moving_low_full σ w.bump.profile M E
  refine ⟨C,hC,?_⟩
  filter_upwards [hlow] with L hl
  intro f k hf hk
  obtain ⟨U,Y,hU,hu⟩ := hl hf hk
  refine ⟨U,Y,hU,?_⟩
  intro s c₀ lam B hc hT
  obtain ⟨v,hv⟩ := hu hc hT
  refine ⟨v,?_⟩
  intro N X hX hi P a i c A hp hN
  have hs := v.join.1.trans v.join.2
  have he := low_solution_eq w σ v hi hX
  have hmass := hv hp hN.1.1 hN.1.2.1 hb (embed_integrable w hs N)
    (MovingSource.early σ hN hk.1.le) (hN.late hk.1.le)
  unfold EnergyEstimate
  dsimp only
  rw [motionEnergy_eq w σ hs he]
  exact hmass

theorem selected_high_energy (M : ℕ) (E : ℝ) (b : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      ∀ {s c₀ f : ℝ} {lam B : ℝ → ℝ},
        Tuned (density φ) (α-1) R (scaleMu L) f → c₀ ∈ Ioc (0:ℝ) 1 →
        ∀ hT : TimeChange.Evolution s (scaleQ L) (duration c₀ f L) f E lam B,
        ∀ {k : ℝ} {N X : Course ε M s}, 7/2 < k →
          IsResponse w (clockSchedule hT (scaleQ_pos L)) k N X → extend X s = 0 →
          ∀ {P a i : ℝ} {c : ℕ} {A : ℕ → ℝ}, P ∈ Icc 1 (L^20) →
            MovingSource w L P f (scaleQ L) (duration c₀ f L) (growth f L) b c k a i A N →
            EnergyEstimate w σ L P f (scaleQ L) (duration c₀ f L) (growth f L)
              b C (scaleQ L^(earlyExp E b)) k a i X := by
  obtain ⟨C,hC,hhigh⟩ := moving_high_full σ w.bump.profile M E
  refine ⟨C,hC,?_⟩
  filter_upwards [hhigh,eventually_ge_atTop 1] with L hh hL
  intro s c₀ f lam B hf hc hT k N X hk hX hx P a i c A hp hN
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hL₀ := zero_lt_one.trans_le hL
  have hS := (scale_duration (hf.pos σ w.bump.profile) hL hc).1
  have hs : s ≤ 0 := by linarith only [hT.start,hS]
  have hg := w.jet_solution σ _ (response_solves_for w hs hX (G := extend N) (fun _ _ => rfl))
  rw [hx,map_zero] at hg
  have hQ := scaleQ_pos L
  have hω : 0 < earlyWeight L (scaleQ L) (growth f L) (duration c₀ f L) b := by
    unfold earlyWeight amplitude; positivity
  exact hh hf hc hT (b := b) hp hN.1.1 hN.1.2.1 hω hk
    (embed_integrable w hs N) hg (MovingSource.early σ hN hk₀) (hN.late hk₀)

end GsqgSingular.WeightedStep
