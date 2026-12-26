/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyProfileCompare
public import GsqgSingular.EarlyProfileDrift
public import Mathlib.Topology.ContinuousMap.Bounded.Normed
public import Mathlib.Topology.MetricSpace.Contracting

@[expose] public section

/-!
# The regularized characteristic fixed point on an unbounded plane

Use the space of bounded continuous functions for the exponentially
weighted unknown. Clipping the unweighted input to the unit interval is
nonexpansive. It drops out of the equation at the fixed point because
the terminal profile already has values in this interval.
-/

noncomputable section
open Set Real Filter
open scoped NNReal ContDiff Topology BoundedContinuousFunction

namespace GsqgSingular.EarlyProfile

abbrev Trial (S : ℝ) := (Icc 0 S × Point) →ᵇ ℝ

variable {S σ : ℝ} {K N J G : ℝ≥0} {ξ : ℝ → ℝ} {k : Point → Point} {d : Input}

def decode (hS : 0 ≤ S) (σ : ℝ) (f : Trial S) : Path := fun s x =>
  (projIcc 0 1 (zero_le_one : (0:ℝ) ≤ 1)
    (exp (σ * (S-s)) * f (projIcc 0 S hS s, x))).val

theorem decode_apply (hS : 0 ≤ S) (σ : ℝ) (f : Trial S) (s : Icc 0 S) (x : Point) :
    decode hS σ f s x = (projIcc 0 1 (zero_le_one : (0:ℝ) ≤ 1)
      (exp (σ * (S-s)) * f (s,x))).val := by
  rw [decode, projIcc_of_mem hS s.property]

theorem decode_admissible (hS : 0 ≤ S) (σ : ℝ) (f : Trial S) :
    Admissible S (decode hS σ f) := by
  refine ⟨?_,fun _ _ _ => (projIcc 0 1 (zero_le_one : (0:ℝ) ≤ 1) _).property⟩
  simp only [decode_apply]
  exact ((continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1))).comp
    ((continuous_const.mul (continuous_const.sub continuous_fst.subtypeVal)).rexp.mul
      f.continuous)).subtypeVal

theorem decode_dist (hS : 0 ≤ S) (σ : ℝ) (f g : Trial S) {s : ℝ} (hs : s ∈ Icc 0 S) (x : Point) :
    dist (decode hS σ f s x) (decode hS σ g s x) ≤ exp (σ * (S-s)) * dist f g := by
  let a : Icc 0 S := ⟨s,hs⟩
  let b := exp (σ * (S-s))
  have h := (LipschitzWith.projIcc (zero_le_one : (0:ℝ) ≤ 1)).dist_le_mul
    (b * f (a,x)) (b * g (a,x))
  rw [NNReal.coe_one, one_mul, dist_eq_norm (b * f (a,x)),
    ← mul_sub, norm_mul, Real.norm_of_nonneg (exp_pos _).le, ← dist_eq_norm] at h
  rw [decode_apply hS σ f a, decode_apply hS σ g a]
  exact h.trans (mul_le_mul_of_nonneg_left
    (BoundedContinuousFunction.dist_coe_le_dist (a,x)) (exp_pos _).le)

theorem encode_bound (σ : ℝ) (hσ : 0 ≤ σ) {W : Path} (hw : Admissible S W)
    (z : Icc 0 S × Point) : ‖exp (-(σ * (S-z.1))) * W z.1 z.2‖ ≤ 1 := by
  obtain ⟨h₁,h₂⟩ := hw.range _ z.1.property z.2
  rw [norm_mul, Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg h₁]
  exact (mul_le_of_le_one_left h₁ (exp_le_one_iff.mpr
    (neg_nonpos.mpr (mul_nonneg hσ (sub_nonneg.mpr z.1.property.2))))).trans h₂

def encode (σ : ℝ) (hσ : 0 ≤ σ) {W : Path} (hw : Admissible S W) : Trial S :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun z : Icc 0 S × Point => exp (-(σ * (S-z.1))) * W z.1 z.2)
    ((continuous_const.mul (continuous_const.sub continuous_fst.subtypeVal)).neg.rexp.mul
      hw.continuous) 1 (encode_bound σ hσ hw)

theorem norm_encode (σ : ℝ) (hσ : 0 ≤ σ) {W : Path} (hw : Admissible S W) :
    ‖encode σ hσ hw‖ ≤ 1 :=
  (BoundedContinuousFunction.norm_le zero_le_one).mpr (encode_bound σ hσ hw)

theorem decode_encode (hS : 0 ≤ S) (σ : ℝ) (hσ : 0 ≤ σ) {W : Path} (hw : Admissible S W)
    {s : ℝ} (hs : s ∈ Icc 0 S) : decode hS σ (encode σ hσ hw) s = W s := by
  funext x
  rw [decode_apply hS σ _ ⟨s,hs⟩]
  change (projIcc 0 1 (zero_le_one : (0:ℝ) ≤ 1)
    (exp (σ * (S-s)) * (exp (-(σ * (S-s))) * W s x))).val = _
  rw [← mul_assoc, ← exp_add, add_neg_cancel, exp_zero, one_mul, projIcc_of_mem _ (hw.range s hs x)]

def weight (S : ℝ) (K N J G : ℝ≥0) (k : Point → Point) :=
  exponent (rate K N J k) G (strength N k) S

theorem weight_pos (S : ℝ) (K N J G : ℝ≥0) (k : Point → Point) :
    0 < weight S K N J G k :=
  exponent_pos _ _ (strength_nonneg N k) S

namespace Bounds

def step (h : Bounds S K N J G ξ k d) (f : Trial S) : Path :=
  (h.velocity_drift (decode_admissible h.time (weight S K N J G k) f)).pull h.time d.g

theorem step_admissible (h : Bounds S K N J G ξ k d) (f : Trial S) :
    Admissible S (h.step f) := by
  have hv := h.velocity_drift (decode_admissible h.time (weight S K N J G k) f)
  exact ⟨(hv.pull_continuous h.time h.terminal.continuous).comp
    (continuous_fst.subtypeVal.prodMk continuous_snd),fun t _ x => hv.pull_range h.time h.range t x⟩

def iterateMap (h : Bounds S K N J G ξ k d) (f : Trial S) : Trial S :=
  encode _ (weight_pos S K N J G k).le (h.step_admissible f)

theorem contracting (h : Bounds S K N J G ξ k d) :
    ContractingWith (1/2) h.iterateMap := by
  refine ⟨by norm_num,LipschitzWith.of_dist_le_mul fun f g => ?_⟩
  by_cases he : f = g
  · simp [he]
  let σ := weight S K N J G k
  have hf := decode_admissible h.time σ f
  have hg := decode_admissible h.time σ g
  apply (BoundedContinuousFunction.dist_le (by positivity)).mpr
  rintro ⟨s,x⟩
  rw [show ((1/2 : ℝ≥0) : ℝ) * dist f g = dist f g / 2 by norm_num; ring]
  exact (h.velocity_drift hf).weighted_pull (h.velocity_drift hg)
    h.time (strength_nonneg N k) (dist_pos.mpr he) h.terminal (le_refl σ)
    (fun _ hs => h.velocity_dist hf hg hs (decode_dist h.time σ f g hs)) s x

def weighted (h : Bounds S K N J G ξ k d) : Trial S :=
  ContractingWith.fixedPoint h.iterateMap h.contracting

def profile (h : Bounds S K N J G ξ k d) : Path :=
  decode h.time (weight S K N J G k) h.weighted

theorem admissible (h : Bounds S K N J G ξ k d) : Admissible S h.profile :=
  decode_admissible _ _ _

theorem characteristic (h : Bounds S K N J G ξ k d) {s : ℝ} (hs : s ∈ Icc 0 S) :
    h.profile s = (h.velocity_drift h.admissible).pull h.time d.g s := by
  have he : h.iterateMap h.weighted = h.weighted := h.contracting.fixedPoint_isFixedPt
  have he' := decode_encode h.time _ (weight_pos S K N J G k).le (h.step_admissible h.weighted) hs
  change decode h.time _ (h.iterateMap h.weighted) s = h.step h.weighted s at he'
  rw [he] at he'
  exact he'

theorem profile_terminal (h : Bounds S K N J G ξ k d) : h.profile S = d.g :=
  (h.characteristic (right_mem_Icc.mpr h.time)).trans
    ((h.velocity_drift h.admissible).pull_terminal _ _)

theorem profile_spatial {m : ℕ} (h : Bounds S K N J G ξ k d)
    (hv : Spatial S m d.V) (hξ : ContDiff ℝ m ξ) (hg : ContDiff ℝ m d.g) :
    Spatial S m h.profile := by
  rw [spatial_iff]
  have he : (fun s : Icc 0 S => h.profile s) =
      (fun s : Icc 0 S => (h.velocity_drift h.admissible).pull h.time d.g s) :=
    funext fun s => h.characteristic s.property
  rw [he]
  exact spatial_iff.mp ((h.velocity_drift h.admissible).pull_spatial h.time
    (h.spatial_velocity h.admissible hv hξ) hg)

theorem profile_transport {m : ℕ} (h : Bounds S K N J G ξ k d)
    (hv : Spatial S (m+1) d.V) (hξ : ContDiff ℝ (m+1 : ℕ) ξ)
    (hg : ContDiff ℝ (m+1 : ℕ) d.g) :
    Transport S (velocity d.V d.ν ξ k d.Wb h.profile) h.profile := by
  intro s hs x
  rw [h.characteristic hs]
  exact ((h.velocity_drift h.admissible).pull_transport h.time
    (h.spatial_velocity h.admissible hv hξ) hg s hs x).congr_of_mem
      (fun r hr => congrFun (h.characteristic hr) x) hs

end Bounds

end GsqgSingular.EarlyProfile

