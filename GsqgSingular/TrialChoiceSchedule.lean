/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.TrialChoiceEnd
public import GsqgSingular.FirstProfileBasis
public import GsqgSingular.BareTangentBump

@[expose] public section

/-! # A common Gevrey profile and compatible wave and clock parameters -/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.TrialChoice
open Scales FrameChain SmoothStability StripMollify TrialInitial Causal.Observed
open TrialUpdate (Domain Entry box phased agrees)

variable {α b first c C τ c₀ m A B M : ℝ} {n : ℕ} {d : WaveBounds}
  {K H J : ℕ → ℝ} {ha : 1 < α} {hu : α < 2}
  {s : Domain α b first c C K → ℝ → Path → Prop}
  {r : ℕ → Domain α b first c C K → Stage b → ℝ → Path → Prop}
  {o : ℕ → Entry (Domain α b first c C K) b} {x : Domain α b first c C K}
  {g : Path} {W : ℕ → Path}

open FirstProfile (bottom threshold)
open PV.Convolution.Growth (Gevrey)
open TrialUpdate (packetRate packetRate_bounds)
variable {e R a₁ a₂ b₁ b₂ : ℝ} {φ : ℝ → ℝ}

theorem profile (ha : 1 < α) (hu : α < 2) :
    ∃ (R e : ℝ) (φ : ℝ → ℝ), Band.Scales (α-1) R e ∧ Band.Bump e φ ∧ Gevrey univ φ := by
  obtain ⟨R,e,he,h⟩ := Band.scales_exist (show α-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  obtain ⟨φ,hp,hg⟩ := BareTangent.bump_gevrey he
  exact ⟨R,e,φ,h e he le_rfl,hp,hg⟩

theorem bounds (s : Band.Scales (α-1) R e) (h : Band.Bump e φ)
    (ha : 0 < a₁) (hb : 0 < b₁) (hc : 0 < a₂) (_hd : 0 < b₂) :
    ∃ d : WaveBounds, d.good ∧ d.lo = bottom α h ∧ d.hi = threshold α h ∧
      d.shear = Band.beta (Band.density φ) (α-1) ∧
      d.lower ≤ a₁ ∧ b₁ ≤ d.upper ∧ d.lower ≤ a₂ ∧ b₂ ≤ d.upper := by
  have _hprob := h.probability
  have H := Band.beta_pos s h.profile
  have ht := FirstProfile.bottom_pos s h
  have hs := FirstProfile.interval s h
  refine ⟨⟨min a₁ a₂,max b₁ b₂,bottom α h,threshold α h,Band.beta (Band.density φ) (α-1)⟩,
    ⟨lt_min ha hc,lt_max_of_lt_left hb,ht,hs,H.le⟩,rfl,rfl,rfl,
    min_le_left _ _,le_max_left _ _,min_le_right _ _,le_max_right _ _⟩

theorem time_window (hd : d.good) :
    0 < Stretch.window d.hi ∧ Stretch.window d.hi ≤ 1 := by
  have hh := hd.2.2.1.trans_le hd.2.2.2.1
  unfold Stretch.window
  exact ⟨lt_min (by norm_num) (by positivity),(min_le_left _ _).trans (by norm_num)⟩

theorem clocks (ha : 1 < α) (hc : 0 < c) (hd : d.good) :
    ∃ τ : ℝ, 0 < τ ∧ τ ≤ Stretch.window d.hi ∧ τ ≤ 1 ∧
      0 < packetRate α c ∧ packetRate α c ≤ 1 ∧
      64 * packetRate α c ≤ α*c/2 := by
  have h := time_window hd
  exact ⟨_,h.1,le_rfl,h.2,packetRate_bounds (zero_lt_one.trans ha) hc⟩

end GsqgSingular.TrialChoice
