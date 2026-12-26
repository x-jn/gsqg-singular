/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphTransport
public import GsqgSingular.LateProfileJets
public import GsqgSingular.LateProfileTrace

@[expose] public section

/-!
# Slow data for the early problem on the entire strip

The scalar bound is chosen before the scale, frequency, frame and exterior
inputs. One spare spatial derivative suffices to obtain joint continuity.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Filter
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph
open Causal GraphLevel

variable {T α ε H l A B R b : ℝ} {m n : ℕ} {P : Profile α ε m}

def Profile.levelBound (P : Profile α ε m) (n : ℕ) :=
  (spatial_estimate P.bump P.positive P.small n zero_le_one).choose

theorem Profile.levelBound_nonneg (P : Profile α ε m) (n : ℕ) : 0 ≤ P.levelBound n :=
  (spatial_estimate P.bump P.positive P.small n zero_le_one).choose_spec.1

namespace Strip
variable (S : Strip T H l) {hl : 1 ≤ l}
    {X : C(Causal.Time T, PreparedOld.Input α B l)} {u : S.Space α ε A hl m}
    (h : S.conclusion P A R b X u)

include h

theorem range : EarlyProfile.Admissible T (S.profile P A u) := by
  have hi := S.identity h
  exact ⟨hi.smooth.continuousOn.comp_continuous
    (continuous_fst.subtypeVal.prodMk continuous_snd) (fun z => ⟨z.1.property,trivial⟩),hi.range⟩

theorem thin (hs : sizeScale l ≤ 1/32) (t : ℝ) :
    LateProfile.Thin ε (Clock.graphPath u) t := by
  unfold conclusion at h
  exact fun x y _ =>
    (Clock.plane_bound u ((S.clock α A hl).clip t) (x,y)).trans (h.small.trans hs)

theorem plateau (hs : sizeScale l ≤ 1/32) (t : ℝ) (z : Point) (hz : |z.2| ≤ 86/100) :
    S.profile P A u t z = 1 := by
  have ht := S.thin h hs t
  unfold conclusion at h
  exact LateProfile.core h.admissible (normalized P.bump P.small) ht z hz

theorem exterior (hs : sizeScale l ≤ 1/32) (t : ℝ) (z : Point) (hz : 114/100 ≤ |z.2|) :
    S.profile P A u t z = 0 := by
  have ht := S.thin h hs t
  unfold conclusion at h
  exact LateProfile.exterior h.admissible ht z hz

variable (hn : n+1 ≤ m) (hR : (S.clock α A hl).Reserve 0 m) (hs : 2^m * sizeScale l ≤ 1)
include hn hR hs

theorem level_control {t : ℝ} (ht : t ∈ Icc 0 T) :
    Estimates.Bounded (Estimates.domain ε) (n+1) 1
      (Estimates.rescale (Clock.graphPath u) t (TimeChange.freq S.f T S.F.g t)) := by
  unfold conclusion at h
  have hv := Clock.rescaled P.positive P.small hR u ⟨t,ht⟩
  exact (hv.truncate hn).enlarge
    ((mul_le_mul_of_nonneg_left h.small (by positivity : 0 ≤ (2:ℝ)^m)).trans hs)


theorem level_estimate {t : ℝ} (ht : t ∈ Icc 0 T) :
    ContDiff ℝ (n+1:ℕ) (S.profile P A u t) ∧
    ∀ k ≤ n+1, ∀ x, ‖iteratedFDeriv ℝ k (S.profile P A u t) x‖ ≤ P.levelBound n := by
  have hv := S.level_control h hn hR hs ht
  unfold conclusion at h
  exact (spatial_estimate P.bump P.positive P.small n zero_le_one).choose_spec.2 _ _
    (TimeChange.freq S.f T S.F.g) _ h.admissible ht hv

theorem spatial : EarlyProfile.Spatial T n (S.profile P A u) := by
  apply EarlyProfile.spatial_iff.mpr
  exact LateProfile.uniform_jets (S.range h).continuous
    (fun t => (S.level_estimate h hn hR hs t.property).1) (P.levelBound_nonneg n)
    (fun t => (S.level_estimate h hn hR hs t.property).2)

theorem supBound {k : ℕ} {D : ℝ} (hk : k ≤ n+1) (hD : P.levelBound n ≤ D)
    {t : ℝ} (ht : t ∈ Icc 0 T) : GlobalEnergy.SupBound 1 k (S.profile P A u t) D := by
  obtain ⟨hu,hv⟩ := S.level_estimate h hn hR hs ht
  exact fun w hw x => (LateProfile.of_spatial hu hv w (hw.trans hk) x).trans hD

end Strip

theorem Ready.derivative_bound {lo : ℝ} {a : ℕ}
    (h : Ready P A H lo R a l) : 2^m * sizeScale l ≤ 1 :=
  (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
      (show 2 ≤ StripTimes.q l by linarith [h.three]) m) (size_pos _).le).trans
        (h.small.trans (by norm_num))


end GsqgSingular.SlowGraph
