/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGluePrepared
public import GsqgSingular.SlowGraphPacket

@[expose] public section

/-!
# The interior comparison for the actual scalar graph
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.BareGlue
open Scales FrameChain LayerScale Causal.Observed
open BareTangent (barePath recoveredEstimate)
open EarlyEnergy (Tuning FrameData OnTrial project)
open RecoveryEnergy (Matched Plateaus)
open TrialUpdate (Domain)
open SlowGraph (Prepared Profile)

variable {p : Tuning} {b c C C₀ C' lo hi first B S t τ e A : ℝ} {i n m l k : ℕ}
  {K : ℕ → ℝ} {z : Domain p.α b first c C K}
  {P : C(Domain p.α b first c C K × Icc 0 (T b), PreparedOld.Input p.α C₀ (L b i))}
  {d : FrameData p C lo hi (L b i)} {v : Stage b}

theorem projected_continuous (hd : d.Fitted v)
    (P : C(Domain p.α b first c C K × Icc 0 (T b), PreparedOld.Input p.α C₀ (L b i)))
    (z : Domain p.α b first c C K) : ContinuousOn (project P z) (Icc 0 d.T) := by
  rw [hd.time,continuousOn_iff_continuous_domRestrict]
  exact (EarlyEnergy.project_cont P).comp
    (show Continuous (fun t : Icc 0 (T b) => (z,t)) from
      continuous_const.prodMk continuous_id)

theorem projected_positive (hd : d.Fitted v) : 0 < d.T := by
  rw [hd.time]
  exact T_pos b

set_option maxHeartbeats 1500000 in
theorem eventually_graph (p : Tuning) (F : Profile p.α e k)
    (hc : 0 < c) (hC : 0 ≤ C) (hC₀ : 1 ≤ C₀) (hlo : 0 < lo)
    (hl : p.C = l) (hl' : 8 ≤ l) (hn : p.m+1+1+1 ≤ k)
    (hD : F.levelBound (p.m+1+1) ≤ p.D) (hρ : F.ρ = PV.Convolution.taper)
    (hi C' floor : ℝ) :
    ∀ᶠ b : ℝ in atTop,
      ∀ {first B S τ R : ℝ} {i n m a : ℕ} {K : ℕ → ℝ}
        {z : Domain p.α b first c C K} {y : ℕ → Stage b}
        {Y : Domain p.α b first c C K → Stage b}
        {P : C(Domain p.α b first c C K × Icc 0 (T b), PreparedOld.Input p.α C₀ (L b i))}
        {θ : Path} {d : FrameData p C lo hi (L b i)},
        OnTrial p.lower p.upper p.C C' B n i m Y P → 8 ≤ m → d.Whole (project P z) θ →
        ∀ (hd : d.Fitted (Y z)) (h : Prepared F p.C C C₀ lo hi R a (L b i)),
        k ≤ a → 0 ≤ R → (Y z).admissible c C τ i →
        0 < first → first ≤ 1 → L b 0 ^ (-floor) ≤ first ^ p.α →
        y i = Y z → Growth b c C' n (lengths y) → Matched n z y →
        ∀ (hi : i < n) (hS : S ∈ Ioc 0 (T b)),
        Plateaus p.lower p.upper B S n z y →
        EqOn (y i).M (matrix p.lower p.upper.le B (T_pos b) n z i) (Icc 0 S) →
        recoveredEstimate p.lower p.upper F.φ l B n z y hi.le hS.1 hS.2 →
        let Wb := h.scalar d (projected_positive hd) (projected_continuous hd P z)
        ∀ t ∈ Icc 0 S,
          JetBound (3*frameRadius p.α b i) 7
            ((barePath p.lower p.upper F.φ l B n z y hi.le hS.1 hS.2 t ∘
              (Y z).F.A (w b i) t) - Wb t) (Real.exp (-400 * Q b (i+1)^l)) := by
  filter_upwards [eventually_prepared p hc F.bump F.small hl hl' C C' floor (F.levelBound 40),
    eventually_all_L (Prepared.uniform_bound p F 40 hC hC₀ hlo hi)] with b hmain hreg
  intro first B S τ R i n m a K z y Y P θ d htrial hm h₀ hd h ha hR had
    hf hf' hfloor hy hg hz hi' hS hpl hM hbare Wb
  have ht := projected_positive hd
  have hX := projected_continuous hd P z
  exact hmain htrial hd hm h₀ (h.packet_slow d ht hX hn ha hR hD hρ θ)
    (h.scalar_initial d ht hX) (hreg i h d ht hX) had
    hf hf' hfloor hy hg hz hi' hS hpl hM hbare

end GsqgSingular.BareGlue

