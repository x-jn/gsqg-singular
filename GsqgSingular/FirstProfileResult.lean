/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileState

@[expose] public section

/-!
# First strip after the nonlinear graph choice

The constants controlling the wave are independent of the initial
jet bounds. The latter are fixed after the scale, before varying the
source. The proof uses the true rounded number of periods.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set Filter GraphLevel FirstScale FirstStretch FrameChain
open GraphKernel (firstWave)
open scoped Real ContDiff Topology

variable {α e lo hi κ D E γ R : ℝ} {φ : ℝ → ℝ}

set_option maxHeartbeats 900000 in
theorem first_strip (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
    (hl : 0 < lo) (hh : lo ≤ hi) (hk : 0 < κ)
    (hD : 0 ≤ D) (hE : 0 ≤ E) (hγ : 0 < γ) :
    ∃ c C M : ℝ, 0 < c ∧ 0 < C ∧ 0 ≤ M ∧
    ∀ d : WaveBounds, d.good → d.lo = lo → d.hi = hi → d.lower ≤ c → C ≤ d.upper →
    ∀ᶠ b : ℝ in atTop, ∀ H : ℕ → ℝ, (∀ i, 0 ≤ H i) →
    ∃ K : ℕ → ℝ, (∀ i, 0 ≤ K i) ∧
    ∀ {P f μ δ : ℝ} {N : ℕ} {u : ℝ → ℂ} {Z : Event → ℝ} {a : Path} (hP : 0 < P),
      N = waveCount α (Scales.L b 0) → δ = f/(N:ℝ) → f*P = 2*π*N → f ∈ Icc lo hi →
      Band.SmoothWave e φ (α-1) f μ u → (∀ y ∈ Band.I e, κ ≤ (u y).re) →
      OnCell (Scales.T b) δ a → GraphData α (Scales.L b 0) P δ f e D E N H φ u a Z →
      State α b δ f γ M d K a (scalar hP (Scales.T b) f δ (signedDensity φ) Z) := by
  obtain ⟨B,hB,hb,hb'⟩ := density_bounds h
  obtain ⟨c,C,hc,hC,hstat⟩ := static_scales ha hu s h hl hh hk
  obtain ⟨A,hA,hfirst⟩ := first ha hu
  obtain ⟨M,hM,hfive⟩ := uniform_fifth s.pos s.thin h hE
  have hp := price_nn hB.le hD
  refine ⟨c,max C (A * price B D * Real.exp hi),M,hc,
    hC.trans_le (le_max_left _ _),hM,?_⟩
  intro d hd hlo hhi hl' hu'
  have hd' : A * price B D * Real.exp d.hi ≤ d.upper := by
    rw [hhi]
    exact (le_max_right _ _).trans hu'
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by
    simpa only [Scales.L_zero] using Real.tendsto_exp_atTop
  filter_upwards [hstat,hfirst hd hp hd',hL.eventually (graph_small D),
    hL.eventually (budget ha hu hp hγ)] with b h₀ h₁ h₂ h₃
  intro H hH
  obtain ⟨K,hK,hstart⟩ := uniform_start s.pos s.thin h hH
  refine ⟨K,hK,?_⟩
  intro P f μ δ N u Z a hP hN hd₀ hs hf hmode hr hcell G
  have hl₀ := Scales.L_pos b 0
  have hT : 0 < Scales.T b := pow_pos hl₀ _
  have hf₀ := hl.trans_le hf.1
  have hn := normalized h s.thin
  obtain ⟨_,hδ,hdδ,hper,hw,h₄⟩ := h₀ (μ := μ) (u := u) (Z := Z)
    (I := Icc (-(Scales.T b)) 0) hP hN hd₀ hs hf
  have hphys := physical ha hu hP hw hδ hdδ hper hT hf₀ h G.admissible hs G.period
    hE G.fifth hH G.start hcell G.equation
  have hz (t) (ht : t ∈ Icc 0 (Scales.T b)) (x) (y) (hy : y ∈ bands e) :=
    G.size (t-Scales.T b) (first_mem ht) x y hy
  have hh₀ (t) (ht : t ∈ Icc 0 (Scales.T b)) := scalar_shape hP hw hδ hper hT
    G.admissible hn ht (fun x y hy => (hz t ht x y hy).trans h₂) f
  have hleading := leading_regular hP hw hδ hper G.admissible (signedDensity_smooth h)
    hmode.smooth hs
  have hprof := graph (M := firstWave u) (f := f) hP hw hδ hper hl₀ hD hB.le h₂
    G.admissible hn (signedDensity_smooth h) hb hb' (fun t ht => (hphys.2 t ht).1)
    hleading hz (fun _ ht => G.vertical _ (first_mem ht)) G.temporal G.approximation
  obtain ⟨hbase,hwave⟩ := h₄ G.admissible hprof.flat_reg hmode hr
  have hsub : Icc (2*c) (C-c) ⊆ Icc (2*d.lower) (d.upper-d.lower) :=
    Icc_subset_Icc (by linarith) (sub_le_sub ((le_max_left _ _).trans hu') hl')
  have hf' : f ∈ Icc d.lo d.hi := by rwa [hlo,hhi]
  refine ⟨hphys.1,fun t ht => (hphys.2 t ht).1,?_,?_,?_,?_,
    fun t ht => (hphys.2 t ht).2.1,fun t ht => (hphys.2 t ht).2.2,
    fun t ht => (hfive hP hw hδ hT G.admissible G.fifth t ht).2,
    (hstart hP hw hδ hT G.admissible G.start).2,
    h₃ hprof,h₁ f hf' hprof (hsub hbase) (hsub hwave)⟩
  · exact fun _ ht => scalar_even hP hw hT G.admissible hn ht (G.odd _ (first_mem ht)) f δ
  · exact fun _ ht => scalar_range hP hT G.admissible hn ht f δ
  · exact fun t ht x => (hh₀ t ht x).1
  · exact fun t ht x => (hh₀ t ht x).2

end GsqgSingular.FirstProfile
