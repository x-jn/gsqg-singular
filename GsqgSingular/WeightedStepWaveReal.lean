/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepWaveSharp
public import GsqgSingular.WeightedStepExamples

@[expose] public section

/-!
# Joint realization of the normalized orbit and both inhomogeneous steps

For every exponent the profile, the frequency and the frozen graph are
chosen before the schedule. An admissible affine schedule is provided
by the moving-step test. No assertion is made here about producing
that schedule by a solution of the exterior scalar problem.
-/

noncomputable section

set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000

namespace GsqgSingular.WeightedStep

open Set Filter MeasureTheory Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales density)
open FirstScale (duration)
open scoped RealInnerProductSpace ComplexConjugate

variable {α E c₀ : ℝ}

/-- For each fixed order the new estimate saves an arbitrary number of
powers of Q relative to the amplitude at the single window. -/
theorem double_gain (hc : 0 < c₀) (d j : ℕ) :
    ∀ᶠ L : ℝ in atTop, scaleQ L^d * ((L^78)⁻¹ * Real.exp (-2*c₀*L)) ≤
      ((L^78)⁻¹ * Real.exp (-c₀*L)) / scaleQ L^j := by
  filter_upwards [scale_vs_exp ((d+j:ℕ):ℝ) hc,eventually_gt_atTop (0:ℝ)] with L h hL
  rw [Real.rpow_natCast] at h
  rw [le_div_iff₀ (pow_pos (scaleQ_pos L) j)]
  calc
    _ = (scaleQ L^(d+j))*((L^78)⁻¹*Real.exp (-2*c₀*L)) := by rw [pow_add]; ring
    _ ≤ Real.exp (c₀*L)*((L^78)⁻¹*Real.exp (-2*c₀*L)) :=
      mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by
      rw [mul_left_comm,← Real.exp_add,show c₀*L + -2*c₀*L = -c₀*L by ring]

theorem realized_steps (ha : 1 < α) (ha' : α < 2) (M : ℕ) (hE : 3 ≤ E)
    (hc : c₀ ∈ Ioc (0:ℝ) 1) :
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (σ : Scales (α-1) R ε),
    have _hprob := w.bump.probability
    ∃ C₁ > 0, ∃ C₂ > 0, ∃ γ > 0, ∃ d : ℕ → ℕ, ∀ᶠ L : ℝ in atTop, 2 ≤ L ∧
      ∃ (f : ℝ) (x y : Band.Space (density φ)) (z : ℝ) (e : ℝ → ℂ),
      let g := graphMap σ w.bump.profile (z • growing x y)
      Tuned (density φ) (α-1) R (scaleMu L) f ∧
      ⟪Band.e (density φ),x⟫ = 1 ∧
      Band.Mode (density φ) (α-1) f 0 (scaleMu L) x y ∧
      Band.sigma (density φ) (α-1) f 0 = f * scaleMu L ∧ z < 0 ∧
      Band.SmoothWave ε φ (α-1) f (scaleMu L) e ∧
      (∀ t ∈ Band.I ε, γ ≤ (e t).re) ∧
      ((g : ℝ → ℂ) =ᵐ[Band.both (density φ)] -e) ∧
      (∀ P ∈ Icc (1:ℝ) (L^20), FirstTest w σ M L P f C₁) ∧
      (∀ c ∈ Ioc (0:ℝ) 1, MovingTest w σ M E L f c C₂) ∧
      ∀ {a : ℝ} {lam B : ℝ → ℝ}
        (v : TimeChange.Evolution a (scaleQ L) (duration c₀ f L) f E lam B),
        let S := clockSchedule v (scaleQ_pos L)
        let T := duration c₀ f L
        let Q := scaleQ L
        let ρ := radius (f*scaleMu L) ((L^78)⁻¹)
        let P := principalProjection x y
        let Y := modeTerminal x y
        ∃ (X : ℝ → FullGraph (density φ)) (F : ℝ → ℝ → ℂ),
          S.GraphPrincipal σ w.bump.profile zero_le_one P Y g ((L^78)⁻¹) X ∧
          (∀ U, S.GraphPrincipal σ w.bump.profile zero_le_one P Y g ((L^78)⁻¹) U →
            EqOn U X (Icc a 0)) ∧
          w.ClassicalGraph S 1 X F ∧
          (∀ t ∈ Icc a 0, ∀ y ∈ domain ε, F t (-y) = -conj (F t y)) ∧
          WaveBounds a (-2*T) (-T) Q (Q^(30*⌈E⌉₊+200)) ρ g X ∧
          (∀ r ∈ Icc a 0, X r ≠ 0) ∧
          ∀ m, Band.JetBound ε (F a) m (Q^(d m) * ((L^78)⁻¹ * Real.exp (-2*c₀*L))) := by
  obtain ⟨R,ε,hε,hs⟩ := Band.scales_exist
    (show α-1 ∈ Ioo (0:ℝ) 1 from ⟨sub_pos.mpr ha,by linarith⟩)
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  have σ := hs ε hε le_rfl
  have w : StripProfile α ε φ := ⟨ha,ha',hφ,σ.pos,σ.thin⟩
  have hprob := w.bump.probability
  obtain ⟨C₁,hC₁,h₁⟩ := test_first w σ M
  obtain ⟨C₂,hC₂,h₂⟩ := test_moving w σ M hE
  obtain ⟨γ,hγ,_,h₃⟩ := w.wave_classical σ E hc
  obtain ⟨d,h₄⟩ := principal_sharp w σ E
  refine ⟨R,ε,φ,w,σ,C₁,hC₁,C₂,hC₂,γ,hγ,d,?_⟩
  filter_upwards [h₁,h₂,h₃,h₄,eventually_ge_atTop 2] with L hi hj hk hm hL
  obtain ⟨f,x,y,z,e,hf,hx,hmode,hσ,hz,hw,hp,_,hge,hg,hg',hsol⟩ := hk
  refine ⟨hL,f,x,y,z,e,?_⟩
  intro g
  refine ⟨hf,hx,hmode,hσ,hz,hw,hp,hge,hi hf,hj hf,?_⟩
  intro a lam B v S T Q ρ P Y
  obtain ⟨X,F,hX,huniq,hF,href,hB⟩ := hsol v
  have hne : 0 < ‖g‖ := lt_of_lt_of_le (by positivity) hg
  exact ⟨X,F,hX,huniq,hF,href,hB,hm hf hx hmode hc v hne hg' hX hF hB⟩

end GsqgSingular.WeightedStep
