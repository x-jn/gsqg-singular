/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandMode
public import GsqgSingular.MonotoneBandRegular
public import GsqgSingular.BandNormalization

@[expose] public section

/-!
# The normalized analytic growth pair

Divide both mean-normalized vectors by the positive square root of their
pairing. This gives the pairing-one normalization used in the Hellmann
identity and preserves analytic dependence up to the active edge.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k B : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {z : ℝ × ℝ}

theorem analyticAt_sqrt_pos {x : ℝ} (hx : 0 < x) : AnalyticAt ℝ Real.sqrt x := by
  have hp := sqrt_pos.mpr hx
  have ha : AnalyticAt ℝ (fun r : ℝ => r ^ 2) (√x) := analyticAt_id.pow 2
  have hd : HasDerivAt (fun r : ℝ => r ^ 2) (2 * √x) (√x) := by
    simpa using! (hasDerivAt_id' (√x)).fun_pow 2
  have hn : deriv (fun r : ℝ => r ^ 2) (√x) ≠ 0 := by rw [hd.deriv]; positivity
  have hs : AnalyticAt ℝ (Real.sqrt ∘ fun r : ℝ => r ^ 2) (√x) := by
    refine analyticAt_id.congr ?_
    filter_upwards [Ioi_mem_nhds hp] with r hr
    exact (sqrt_sq (mem_Ioi.mp hr).le).symm
  have h := (analyticAt_comp_iff_of_deriv_ne_zero ha hn).mp hs
  rwa [sq_sqrt hx.le] at h

def phaseScale (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) :=
  (√⟪levelVector s p z,responseVector s p z⟫_ℝ)⁻¹

def phaseXi (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) :=
  phaseScale s p z • levelVector s p z

def phaseEta (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) :=
  phaseScale s p z • responseVector s p z

theorem phase_normalized (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ activeBand ν q) :
    Normalized ν q z.1 z.2 (tauSq ν q z.1 z.2) (phaseXi s p z) (phaseEta s p z) :=
  (levelVector_spec s p hz).normalize s p hz.1 hz.2.1

theorem phaseScale_analyticOn (s : Scales q R ε) (p : Profile ε ν) :
    AnalyticOn ℝ (phaseScale s p) (activeBand ν q) := by
  intro z hz
  let g (w : ℝ × ℝ) := ⟪levelVector s p w,responseVector s p w⟫_ℝ
  have ha : AnalyticWithinAt ℝ g (activeBand ν q) z :=
    ((Hilbert.J : Hilbert.Bilin (Space ν)).analyticAt_bilinear
      (levelVector s p z,responseVector s p z)).comp₂_analyticWithinAt
        (levelVector_analyticOn s p z hz) (responseVector_analyticOn s p z hz)
  have hp : 0 < g z := levelVector_pairing_pos s p hz
  exact ((analyticAt_sqrt_pos hp).comp_analyticWithinAt ha).inv (sqrt_pos.mpr hp).ne'

theorem phaseXi_analyticOn (s : Scales q R ε) (p : Profile ε ν) :
    AnalyticOn ℝ (phaseXi s p) (activeBand ν q) :=
  fun _ hz => (phaseScale_analyticOn s p _ hz).smul (levelVector_analyticOn s p _ hz)

theorem phaseEta_analyticOn (s : Scales q R ε) (p : Profile ε ν) :
    AnalyticOn ℝ (phaseEta s p) (activeBand ν q) :=
  fun _ hz => (phaseScale_analyticOn s p _ hz).smul (responseVector_analyticOn s p _ hz)

theorem activeBand_mem_nhds (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hB : 0 < B) (hc : k < kc ν q B) : activeBand ν q ∈ 𝓝 (k,B) := by
  have hb : B < Bstar ν q :=
    lt_of_not_ge fun h => (hk.trans hc).ne' (kc_zero s p h)
  have ht : Tendsto (fun z : ℝ × ℝ => kc ν q z.2) (𝓝 (k,B)) (𝓝 (kc ν q B)) :=
    (kc_analyticAt s p ⟨hB,hb⟩).continuousAt.tendsto.comp (continuous_snd.tendsto (k,B))
  have h₁ := continuous_fst.tendsto (k,B)
  have h₂ := continuous_snd.tendsto (k,B)
  filter_upwards [h₁.eventually (Ioi_mem_nhds hk),h₂.eventually (Ioi_mem_nhds hB),
    h₁.eventually_lt ht hc] with w hw₁ hw₂ hw₃
  exact ⟨hw₁,(mem_Ioi.mp hw₂).le,hw₃.le⟩

theorem phase_analyticAt (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hB : 0 < B) (hc : k < kc ν q B) :
    AnalyticAt ℝ (fun z : ℝ × ℝ => tauSq ν q z.1 z.2) (k,B) ∧
    AnalyticAt ℝ (phaseXi s p) (k,B) ∧ AnalyticAt ℝ (phaseEta s p) (k,B) := by
  have hz : (k,B) ∈ activeBand ν q := ⟨hk,hB.le,hc.le⟩
  have hm : activeBand ν q ∈ 𝓝[univ] (k,B) :=
    mem_nhdsWithin_of_mem_nhds (activeBand_mem_nhds s p hk hB hc)
  exact ⟨analyticWithinAt_univ.mp ((tauSq_analyticOn s p _ hz).mono_of_mem_nhdsWithin hm),
    analyticWithinAt_univ.mp ((phaseXi_analyticOn s p _ hz).mono_of_mem_nhdsWithin hm),
    analyticWithinAt_univ.mp ((phaseEta_analyticOn s p _ hz).mono_of_mem_nhdsWithin hm)⟩

end GsqgSingular.Band
