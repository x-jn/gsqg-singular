/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStrip
public import GsqgSingular.GraphLevelResponseMean

@[expose] public section

/-!
# Exterior forcing for every finite TrialUpdate assignment

This instantiates the unprojected analytic trace on the actual rounded
grid and then removes the zero mode. The exponential budget is uniform
in the truncation and the parameter.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped Filter
open Horizontal.KernelData (Strip)
open GraphLevel.ErrorMode (project)
open GraphLevel.ErrorMode.Time (J column OddAt Trace)
open PeriodicYoung (Controlled modes Small)
open TrialUpdate (Trials packetRate packetRate_bounds)
open scoped Topology

variable {X : Type*} [TopologicalSpace X]
    {S R l b α δ ε B c : ℝ} {m : ℕ} {G : Grid}
    {W : Weights (J S)} {f : X → Path}

namespace Plan

variable (P : Plan α δ ε l b G W) (H : Controlled α δ S l R m G.N f)
    {u v : Strip W G.measure ε m}

theorem projected_trace (z : X) (hu : ‖u‖ ≤ 1/32) (hr : KernelData.Hermitian u) :
    Trace P.time u (project (P.apply H z u)) (fun t => PeriodicYoung.potential α δ (f z t)) :=
  (GraphLevel.ErrorMode.Time.trace_project_iff (Mixed.first_zero G.N G.positive)).mpr
    (P.apply_trace H z hu hr)

end Plan

theorem absorption (ha : 1 < α) (hc : 0 < c) (l : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop,
      constant l m * Real.exp (-(16 * packetRate α c * Scales.L b 0)/2) ≤
        Real.exp (-(7 * packetRate α c * Scales.L b 0)) := by
  have hr := (packetRate_bounds (zero_lt_one.trans ha) hc).1
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by simpa using Real.tendsto_exp_atTop
  filter_upwards [hL.eventually (eventually_ge_atTop (constant l m / packetRate α c))] with b hb
  have h₁ : constant l m ≤ packetRate α c * Scales.L b 0 := (div_le_iff₀' hr).mp hb
  have h₂ : constant l m ≤ Real.exp (packetRate α c * Scales.L b 0) :=
    h₁.trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
  refine (mul_le_mul_of_nonneg_right h₂ (Real.exp_pos _).le).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

/-- The radius can be any admissible first radius (including the
nonconstant one used by the linear selection). The final gate tests
the very same potential as the physical profile on the complete graph. -/
theorem scaled (ha : 1 < α) (hu : α < 2) (hc : 0 < c) {l₀ : ℝ} (hl : 0 < l₀)
    (he : 0 < ε) (he' : ε ≤ 1/10) (l₁ C : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∀ l ∈ Icc l₀ l₁,
      let N := FirstScale.waveCount α (Scales.L b 0)
      let δ := l/N
      ∃ hn : 0 < N, 0 < δ ∧ δ ≤ 1 ∧ δ * N = l ∧
      ∀ (V : Weights (J (Scales.T b))), (∀ t, V.w t = 1) → (∀ t, V.ω t = l) →
        (∀ t, V.ρ t ≤ l/16) → ∀ (Ω : ℕ → Schauder.Window) (B : ℝ) (n : ℕ),
      let X := Trials Ω α b δ c C
      let G : Grid := ⟨N,hn⟩
      let U := Strip V G.measure ε m
      let f : X → Path := TrialYoung.initialData ha hu.le B n (1/16)
      let a := Real.exp (-(7 * packetRate α c * Scales.L b 0))
      ∃ g : X → U → U,
        (∀ z u, ‖u‖ ≤ 1/32 → AnalyticAt ℂ (g z) u ∧ ‖g z u‖ ≤ a) ∧
        (∀ z u v, ‖u‖ ≤ 1/32 → ‖v‖ ≤ 1/32 → ‖g z u - g z v‖ ≤ a * ‖u-v‖) ∧
        (∀ z, ∀ d > 0, ∀ᶠ z' in 𝓝 z, ∀ u, ‖u‖ ≤ 1/32 → ‖g z' u - g z u‖ < d) ∧
        (∀ z u, ‖u‖ ≤ 1/32 → ∀ t, OddAt u t → EvenAt (G := G) (g z u) t) ∧
        (∀ z u, ‖u‖ ≤ 1/32 → KernelData.Hermitian u →
          KernelData.Hermitian (g z u) ∧
          Trace (Scales.T_pos b).le u (g z u)
            (fun t => PeriodicYoung.potential α δ (f z t)) ∧
          Trace (Scales.T_pos b).le u (project (g z u))
            (fun t => PeriodicYoung.potential α δ (f z t))) := by
  filter_upwards [PeriodicYoung.first_scaled ha hu hc hl l₁ C m, absorption ha hc l₁ m]
    with b hr hab
  intro l hl' N δ
  obtain ⟨hn,hδ,hd,hs,h⟩ := hr l hl'
  refine ⟨hn,hδ,hd,hs,?_⟩
  intro V hv hω hρ Ω B n X G U f a
  have P : Plan α δ ε l l₁ G V :=
    ⟨ha,hu,hδ,hd,hs,hl'.2,(Scales.T_pos b).le,he,he',hv,hω,hρ⟩
  have H : Controlled α δ (Scales.T b) l (16*packetRate α c*Scales.L b 0) m G.N f := h Ω B n
  refine ⟨P.apply H,fun z u h₁ => ⟨P.apply_analytic H z h₁,(P.apply_bound H z h₁).trans hab⟩,
    fun z u v h₁ h₂ => (P.apply_lipschitz H z h₁ h₂).trans
      (mul_le_mul_of_nonneg_right hab (norm_nonneg _)),fun z _ h₁ => P.apply_param_uniform H z h₁,
    fun z u h₁ t h₂ => P.apply_even H z h₁ h₂,fun z u h₁ h₂ => ?_⟩
  exact ⟨P.apply_hermitian H z h₁ h₂,P.apply_trace H z h₁ h₂,P.projected_trace H z h₁ h₂⟩

end GsqgSingular.YoungStrip
