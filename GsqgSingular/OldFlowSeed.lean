/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowFirstTrial
public import GsqgSingular.OldFlowMeasured
public import GsqgSingular.FirstProfileState

@[expose] public section

/-!
# Starting the observations from the actual first graph

Only the existing level equation data and the regularity of the resulting
periodic scalar are used. The signed harmonic has fixed frequency here.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real Filter MovingFrame Scales FrameChain LayerScale FiniteHistory
open TrialUpdate (Trials)
open FirstProfile GraphLevel
open FirstStretch (trivialFrame)
open GraphKernel (firstWave)
open FirstScale (waveCount first_mem)
open OldField (β₁)
set_option maxRecDepth 4096

variable {α e c lo hi D : ℝ} {φ : ℝ → ℝ}

set_option maxHeartbeats 850000 in
theorem seed_observed (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hp : Band.Bump e φ) (he : e ≤ 1/10) (hl : 0 < lo) (hh : lo ≤ hi)
    (hD : 0 ≤ D) (C P₀ : ℝ) :
    ∃ N Y : ℝ, 0 ≤ N ∧ 0 < Y ∧ ∀ᶠ b : ℝ in atTop,
      ∀ {first B c' C' S β f P μ E : ℝ} {n : ℕ} {Ω : ℕ → Schauder.Window}
        {z : Trials Ω α b first c C} {y : ℕ → Stage b} {u : ℝ → ℂ}
        {F' a : Path} {Z : Event → ℝ} {J : ℕ → ℝ} (hP : 0 < P),
        let m := waveCount α (L b 0)
        let F := scalar hP (T b) f first (signedDensity φ) Z
        0 < first → first ≤ 1 → L b 0 ^ (-P₀) ≤ first^α → f*P = 2*π*m →
        f ∈ Icc lo hi → first = f / (m:ℝ) →
        LayerScale.Growth b c' C' n (lengths y) →
        (∀ j ≤ n, Schauder.amplitude z j = amplitude α b first (lengths y) j) →
        S ≤ T b → physical ha hu n B z S → RecoveryEnergy.Seed ha hu B S β n z F F' →
        GraphData α (L b 0) P first f e D E m J φ u a Z →
        (∀ t ∈ Icc 0 (T b), SmoothPeriodic (F t)) →
        Band.SmoothWave e φ (α-1) f μ u →
        Observed ha hu B S N Y (β₁ α (harmonic f (signedDensity φ) u)) n z y 0
          (trivialFrame (T b)) first 0 f (fun t => t-T b) (fun _ => 1) (OldField.strip φ) := by
  obtain ⟨A,hA,hb,hd⟩ := density_bounds hp
  obtain ⟨N,hN,hfirst⟩ := first_trial ha hu hc hp he (mul_nonneg hA.le (by norm_num :
    (0:ℝ) ≤ 4)) (hl.trans_le hh) (price_nn hA.le hD) C P₀ hi
  refine ⟨N,A*4,hN,by positivity,?_⟩
  filter_upwards [hfirst,eventually_all_L (graph_small D)] with b h hs
  intro first B c' C' S β f P μ E n Ω z y u F' a Z J hP m F hf hf' hfloor hπ hfq hfreq
    hg ham hS hphys hseed G hreg hmode
  have hm : 0 < m := Nat.pos_of_ne_zero fun hm => hf.ne' (by rw [hfreq,hm]; simp)
  have hper := period_eq hm hπ hfreq
  have hw := period_large hf hf' hper
  have hleading := leading_regular hP hw hf hper G.admissible (signedDensity_smooth hp)
    hmode.smooth hπ
  have hprof := graph (M := firstWave u) (f := f) hP hw hf hper (L_pos b 0) hD hA.le (hs 0)
    G.admissible (GraphLevel.normalized hp he) (signedDensity_smooth hp) hb hd hreg hleading
    (fun _ ht => G.size _ (first_mem ht)) (fun _ ht => G.vertical _ (first_mem ht))
    G.temporal G.approximation
  have hY := OldField.eigen_harmonic G.admissible hmode hb
  have hf₀ := hl.trans_le hfq.1
  refine ⟨fun _ => f,fun _ => harmonic f (signedDensity φ) u,fun _ _ => hY,?_,?_⟩
  · intro t ht
    rw [sub_self,abs_zero]
    exact mul_nonneg hN (pow_nonneg (inv_nonneg.mpr (L_pos b 0).le) _)
  · exact h hP hf hfloor hper hf₀ hfq.2 hfreq hf₀ hfq.2 hg ham hS hphys hseed hprof
      hY.toUniform

end GsqgSingular.OldFlow
end
