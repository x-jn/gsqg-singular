/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepProbe

@[expose] public section

/-!
# Simultaneous first and moving steps at a genuine unstable frequency

This is a nonemptiness test of the linear problem. In particular the
profile, the selected mode, the graph operators and the decreasing
shear are all supplied by the theorem. No assertion of realization of
this affine shear by the exterior dynamics is needed.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (density Scales)
open FirstScale (growth duration)

variable {α ε R L P f C E c₀ : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

def FirstTest (M : ℕ) (L P f C : ℝ) : Prop :=
  ∃ hf : 0 < f, ∃ F : ℝ → Course ε M (-(L^40)) → Course ε M (-(L^40)),
    (∀ k N, IsResponse w (Schedule.frozen (-(L^40)) 0 f 0 hf.le le_rfl) k N (F k N)) ∧
    (∀ k N, FirstEstimates w σ L P f C k N (F k N)) ∧
    (∀ k, k ≠ 0 → F k (probe w M (-(L^40))) ≠ 0 ∧
      OddCoefficient (F k (probe w M (-(L^40))))) ∧
    (∀ N, F 0 N = 0)

def MovingTest (M : ℕ) (E L f c₀ C : ℝ) : Prop :=
  let Q := scaleQ L
  let S := duration c₀ f L
  let s := -3*S
  let b := 30*⌈E⌉₊ + 200
  let c := movingFloor α E M b
  ∃ T : TimeChange.Evolution s Q S f E (fun _ => f) (affineShear Q),
  ∃ F : ℝ → Course ε M s → Course ε M s,
    (∀ k N, IsResponse w (clockSchedule T (scaleQ_pos L)) k N (F k N)) ∧
    (∀ k N, ∀ {P a i : ℝ} {A : ℕ → ℝ}, P ∈ Icc 1 (L^20) →
      MovingSource w L P f Q S (growth f L) b c k a i A N →
      MovingEstimates w σ L P f Q S (growth f L) b c C
        (Q^(earlyExp E b)) k a i A (F k N)) ∧
    (∀ k, k ≠ 0 → F k (probe w M s) ≠ 0 ∧ OddCoefficient (F k (probe w M s))) ∧
    (∀ N, F 0 N = 0)

section

variable [IsProbabilityMeasure (density φ)]

theorem test_first (M : ℕ) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f →
      ∀ P ∈ Icc (1:ℝ) (L^20), FirstTest w σ M L P f C := by
  obtain ⟨C,hC,h⟩ := first_jet w σ M
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_gt_atTop (0:ℝ)] with L he hL
  intro f hf P hp
  have ht : Tuned (density φ) (α-1) R (1/L^40) f := by
    simpa only [one_div,scaleMu] using hf
  obtain ⟨F,hl,hX,_,_,ho,h₀,_⟩ := he hp ht
  have hs : -(L^40) < 0 := neg_lt_zero.mpr (pow_pos hL _)
  refine ⟨ht.pos σ w.bump.profile,F,hX,hl,fun k hk => ?_,h₀⟩
  exact ⟨(hX k _).nonzero hs hk (ht.pos σ w.bump.profile) (probe_nonzero w M hs.le),
    ho _ _ (probe_even w M _)⟩

theorem test_moving (M : ℕ) (hE : 3 ≤ E) :
    ∃ C > 0, ∀ᶠ L : ℝ in atTop, ∀ {f : ℝ},
      Tuned (density φ) (α-1) R (scaleMu L) f →
      ∀ c₀ ∈ Ioc (0:ℝ) 1, MovingTest w σ M E L f c₀ C := by
  obtain ⟨C,hC,h⟩ := moving_jet w σ M E (30*⌈E⌉₊+200) le_rfl
  refine ⟨C,hC,?_⟩
  filter_upwards [h,affine_large σ w.bump.profile hE,eventually_ge_atTop 1] with L he ha hL
  intro f hf c₀ hc
  obtain ⟨U,Y,hf'⟩ := he hf
  have hT := ha hf hc
  obtain ⟨F,hX,_,_,_,ho,h₀,_,hb⟩ := hf' hc hT
  have hs : -3*duration c₀ f L < 0 := by
    linarith only [(scale_duration (hf.pos σ w.bump.profile) hL hc).1]
  refine ⟨hT,F,hX,?_,fun k hk => ?_,h₀⟩
  · intro k N P a i A hp hN
    exact hb k N hp le_rfl hN
  exact ⟨(hX k _).nonzero hs hk (hf.pos σ w.bump.profile) (probe_nonzero w M hs.le),
    ho _ _ (probe_even w M _)⟩

end

set_option maxHeartbeats 700000 in
theorem simultaneous_steps (ha : 1 < α) (ha' : α < 2) (M : ℕ) (hE : 3 ≤ E) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (σ : Scales (α-1) R ε),
    have _hprob := w.bump.probability
    ∃ C₁ > 0, ∃ C₂ > 0, ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧
      ∃ (f : ℝ) (x y : Band.Space (density φ)),
      Tuned (density φ) (α-1) R (scaleMu L) f ∧
      inner ℝ (Band.e (density φ)) x = 1 ∧
      Band.Mode (density φ) (α-1) f 0 (scaleMu L) x y ∧
      Band.sigma (density φ) (α-1) f 0 = f * scaleMu L ∧
      (∀ P ∈ Icc (1:ℝ) (L^20), FirstTest w σ M L P f C₁) ∧
      (∀ c₀ ∈ Ioc (0:ℝ) 1, MovingTest w σ M E L f c₀ C₂) := by
  obtain ⟨R,ε,hε,hs⟩ := Band.scales_exist
    (show α-1 ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ha,by linarith⟩)
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  have σ := hs ε hε le_rfl
  have w : StripProfile α ε φ := ⟨ha,ha',hφ,σ.pos,σ.thin⟩
  have hprob := w.bump.probability
  obtain ⟨C₁,hC₁,h₁⟩ := test_first w σ M
  obtain ⟨C₂,hC₂,h₂⟩ := test_moving w σ M hE
  refine ⟨R,ε,φ,w,σ,C₁,hC₁,C₂,hC₂,?_⟩
  filter_upwards [h₁,h₂,wave_large σ w.bump.profile,eventually_ge_atTop 2] with L hu hv hw hL
  obtain ⟨f,hf,_,hs,x,y,hx,hm⟩ := hw
  exact ⟨hL,f,x,y,hf,hx,hm,hs,hu hf,hv hf⟩

end GsqgSingular.WeightedStep

