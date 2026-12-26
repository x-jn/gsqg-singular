/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileAssignment

@[expose] public section

/-!
# A first-strip assignment uniform in the trial space

The output jet sequence is chosen before the parameter space and
the maps of physical sources and graphs. This order lets the same
constants enter a Schauder window before any trial is evaluated.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel FirstScale FrameChain
open scoped Real Topology

variable {α e lo hi κ D E γ R : ℝ} {φ : ℝ → ℝ}

set_option maxHeartbeats 900000 in
theorem first_family (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
    (hl : 0 < lo) (hh : lo ≤ hi) (hk : 0 < κ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hγ : 0 < γ) :
    ∃ c C M : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ M ∧
    ∀ d : WaveBounds, d.good → d.lo = lo → d.hi = hi → d.lower ≤ c → C ≤ d.upper →
    ∀ᶠ b : ℝ in atTop, ∀ H : ℕ → ℝ, (∀ i, 0 ≤ H i) →
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∀ {X : Type*} [TopologicalSpace X]
      {P f μ δ : ℝ} {N : ℕ} {u : ℝ → ℂ} {Z : X → Event → ℝ} {a : X → Path} (hP : 0 < P),
      N = waveCount α (Scales.L b 0) → δ = f/(N:ℝ) → f*P = 2*π*N → f ∈ Icc lo hi →
      Band.SmoothWave e φ (α-1) f μ u → (∀ y ∈ Band.I e, κ ≤ (u y).re) →
      (∀ i, OnCell (Scales.T b) δ (a i)) →
      (∀ i, GraphData α (Scales.L b 0) P δ f e D E N H φ u (a i) (Z i)) →
      UniformGraph e (Scales.T b) Z →
      Assignment α b δ f γ M d K a
        (fun i => scalar hP (Scales.T b) f δ (signedDensity φ) (Z i)) := by
  obtain ⟨c,C,M,hc,hC,hM,hmain⟩ := first_strip ha hu s h hl hh hk hD hE hγ
  refine ⟨c,C,M,hc,hC,hM,?_⟩
  intro d hd hlo hhi hl' hu'
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by
    simpa only [Scales.L_zero] using Real.tendsto_exp_atTop
  filter_upwards [hmain d hd hlo hhi hl' hu',hL.eventually (graph_small D),
    scale_limit (p := fun _ => True) ha hu hi (Eventually.of_forall (fun _ => trivial))]
      with b h₀ h₁ h₂
  intro H hH
  obtain ⟨K,hK,hstate⟩ := h₀ H hH
  refine ⟨K,hK,?_⟩
  intro X _ P f μ δ N u Z a hP hN hd₀ hs hf hmode hr hcell G hc
  have hN₀ : 0 < N := hN.symm ▸ (h₂ f (hl.trans_le hf.1) hf.2).1
  have hδ : 0 < δ := by
    rw [hd₀,hN]
    exact (h₂ f (hl.trans_le hf.1) hf.2).2.1
  have hδ' : δ ≤ 1 := by
    rw [hd₀,hN]
    exact (h₂ f (hl.trans_le hf.1) hf.2).2.2.1
  exact assignment ha hu h s.thin hP hδ hδ' (period_eq hN₀ hs hd₀) hK h₁ G hc
    (fun i => hstate hP hN hd₀ hs hf hmode hr (hcell i) (G i))

end GsqgSingular.FirstProfile
