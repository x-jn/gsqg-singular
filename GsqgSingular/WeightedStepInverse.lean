/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepLattice

@[expose] public section

/-!
# Weighted inverse theorem for the projected lattice

For arbitrary admissible clocks the response operator solves the
projected equation, respects real and odd data, and obeys the summed
norm bound. The horizontal lattice, cap and radius divisor may all be
chosen after the operator. The proof uses the actual evolution and
makes no uniform-in-mesh assumption on a nonlinear source.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Horizontal.Capped (Grid)
open Band (Scales density)
open FirstScale (growth duration)

variable {α ε R : ℝ} {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
    (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

set_option maxHeartbeats 1200000 in
theorem moving_lattice (M : ℕ) (E : ℝ) (b : ℕ) (hb : 30*⌈E⌉₊+200 ≤ b) :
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
      ∃ F : Family ε M s,
        (∀ k N, IsResponse w T k N (F k N)) ∧
        (∀ k, 0 < k → ∀ N, MovingInitial w σ T (U k) (Y k) L f S k N (F k N)) ∧
        (∀ k X Y, F k (X-Y) = F k X - F k Y) ∧
        (∀ k N, F (-k) (barPath N) = barPath (F k N)) ∧
        (∀ k N, EvenPotential N → OddCoefficient (F k N)) ∧
        (∀ N, F 0 N = 0) ∧
        (∀ k N, 7/2 < |k| → extend (F k N) s = 0) ∧
        (∀ (G : Grid) (K : ℝ) (N : ℤ → Course ε M s),
          (∀ j, IsResponse w T (G.freq j) ((labels G K).indicator N j) (projected G K F N j)) ∧
          (∀ j, 7/2 < |G.freq j| → extend (projected G K F N j) s = 0) ∧
          ∀ {c : ℕ} {P : ℝ} {a i : ℤ → ℝ} {A : ℤ → ℕ → ℝ},
            movingFloor α E M b ≤ c → P ∈ Icc 1 (L^20) →
            (∀ j, 0 ≤ a j ∧ 0 ≤ i j ∧ ∀ r ≤ M, 0 ≤ A j r) →
            Summable (fun j => price M L P D (G.freq j) (a j) (i j) (A j)) →
            (∀ j ∈ labels G K, MovingSource w L P f Q S H b c
              (G.freq j) (a j) (i j) (A j) (N j)) →
            let Z := latticePath G K F N (-(Q^2))
            Summable (fun j => movingMass w σ L P f Q S H b c (G.freq j) (Z j)) ∧
              (∑' j, movingMass w σ L P f Q S H b c (G.freq j) (Z j)) ≤
                C * ∑' j, price M L P D (G.freq j) (a j) (i j) (A j)) := by
  obtain ⟨C,hC,hjet⟩ := moving_jet w σ M E b hb
  let V := (3/4 * Band.kc (density φ) (α-1) 0)⁻¹
  have hc : 0 < cost M C V :=
    lt_of_lt_of_le (by positivity : 0 < 3*C) (le_max_left _ _)
  refine ⟨cost M C V,hc,?_⟩
  filter_upwards [hjet,motion_windows σ w.bump.profile E,
    eventually_ge_atTop ((M:ℝ)+1),eventually_ge_atTop 2] with L h hwin hM hL
  intro f hf
  obtain ⟨U,Y,hs⟩ := h hf
  refine ⟨U,Y,?_⟩
  intro s c₀ lam B hc₀ hT Q S H D T
  obtain ⟨F,he,hi,hsub,hb',ho,h₀,hz,hest⟩ := hs hc₀ hT
  refine ⟨F,he,hi,hsub,hb',ho,h₀,hz,?_⟩
  intro G K N
  refine ⟨lattice_response G K F N hsub he,lattice_high G K F N hz,?_⟩
  intro c P a i A hfloor hp hn hin hN
  have hS : S ≤ V * L^41 :=
    (hwin hf hc₀ hT).2.2.2.1.trans_eq (div_eq_inv_mul _ _)
  have hD := pow_nonneg (scaleQ_pos L).le (earlyExp E b)
  exact moving_sum G K F N w σ hL hM hp hS hC.le hD hn hin
    (fun j hj => hest (G.freq j) (N j) hp hfloor (hN _ hj))

end GsqgSingular.WeightedStep
