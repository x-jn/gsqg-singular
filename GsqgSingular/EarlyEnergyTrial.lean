/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyStage
public import GsqgSingular.EarlyEnergyMeasured
public import GsqgSingular.BareTangentWind
public import GsqgSingular.BareTangentYoungBounds
public import GsqgSingular.BareGlueDivision
public import GsqgSingular.RecoveryEnergyExterior
public import GsqgSingular.TrialField
public import GsqgSingular.TrialGap

@[expose] public section

/-!
# Measured trial profiles in the comparison frame

The frequency, amplitude and both exterior fields come from the same
trial and the same frame. The old preparation only needs to be close
at the individual observation time. The smooth unmasked young velocity
is exactly the velocity used by the comparison on the physical torus.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.EarlyEnergy
open Scales (L H w Q T T_pos)
open FrameChain (Stage lengths)
open TrialUpdate (Trials)
open RecoveryEnergy (outerVelocity Matched span)
open Causal.Observed (cutoff)
open BareGlue (Track accurate frameRadius wind)
open BareTangent (prepared)
open UniformDecay (time)
open GlobalEnergy (factor shifted)

variable {p : Tuning} {b c C C₀ lo hi f τ first B t : ℝ} {i n m : ℕ}
  {Ω : ℕ → Schauder.Window} {z : Trials Ω p.α b first c C} {y : ℕ → Stage b}
  {W Wb : Path} {g : Field} {d : FrameData p C lo hi (L b i)}
  {P : ℝ → PreparedOld.Input p.α C₀ (L b i)}

namespace FrameData

structure Fitted (d : FrameData p C lo hi (L b i)) (r : Stage b) : Prop where
  time : d.T = Scales.T b
  scale : d.P = H b i
  stretch : d.F.g = r.F.g
  chi : TimeChange.longitudinal d.F = TimeChange.longitudinal r.F
  shear : TimeChange.transverse d.F = TimeChange.transverse r.F

theorem fitted_stage {r : Stage b} {S : ℝ} (had : r.admissible c C τ i)
    (hb : 8 ≤ b) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (hf : f ∈ Icc lo hi)
    (hS : S ∈ Icc 0 (Scales.T b))
    (hj : TimeChange.freq f (Scales.T b) r.F.g S = StripTimes.q (L b i) ^ StripTimes.exponent p.α) :
    (atStage p had hb ht ht' hf hS hj).Fitted r :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def measured (p : Tuning) (B : ℝ) (n : ℕ) (z : Trials Ω p.α b first c C)
    (y : ℕ → Stage b) (i : ℕ) :=
  TrialYoung.outer p.lower p.upper B n i (cutoff p.α b i) z (y i)

def sourcePath (p : Tuning) (B : ℝ) (n : ℕ) (z : Trials Ω p.α b first c C)
    (y : ℕ → Stage b) (i : ℕ) :=
  TrialYoung.movingData p.lower p.upper.le B n i z (y i)

theorem measured_smooth (p : Tuning) (B : ℝ) (n : ℕ) (z : Trials Ω p.α b first c C)
    (y : ℕ → Stage b) (hi : i ≤ n) (ht : t ∈ Icc 0 (Scales.T b)) :
    ContDiff ℝ ∞ (measured p B n z y i t) := by
  have hu := (BareTangent.wind_family p.lower p.upper B n z y hi
    (le_refl (Scales.T b)) 0).slice ⟨t,ht⟩
  exact OldField.scaled_smooth hu ((y i).F.δ (w b i) t) ((y i).F.e t) ((y i).M t)

theorem Fitted.lam (h : d.Fitted (y i)) (t : ℝ) :
    d.lam t = TimeChange.freq d.f (Scales.T b) (y i).F.g t := by
  rw [FrameData.lam,h.stretch,h.time]

theorem Fitted.speed (h : d.Fitted (y i))
    (hf : 0 < first) (hz : Matched n z y) (hi : i+1 ≤ n)
    (ht : t ∈ Icc 0 (Scales.T b)) {θ : Path} :
    (d.packet P θ Wb).ν t =
      GlobalEnergy.factor p.α (Schauder.amplitude z (i+1)) (span y first t (i+1)) := by
  change TimeChange.speed p.α (StripTimes.q (L b i)*d.P) d.T d.F.g t = _
  rw [h.stretch,h.time,h.scale,PacketBudget.q_scales,← Scales.H_succ,
    GlobalEnergy.factor,hz _ hi]
  exact (LayerScale.clock (b := b) (g := lengths y) (i := i+1) (t := t) p.α hf
    (fun j _ => (y j).F.positive _ (right_mem_Icc.mpr (T_pos b).le))
    (fun j _ => (y j).F.positive _ ht)).symm

theorem Fitted.wind (h : d.Fitted (y i)) (z : Trials Ω p.α b first c C) (B : ℝ)
    (n : ℕ) (t : ℝ) {θ : Path} :
    (d.packet P θ Wb).wind (measured p B n z y i) t =
      BareGlue.wind (y i).F (w b i) (outerVelocity p.lower p.upper B n z y i) t := by
  change EarlyProfile.affine (TimeChange.longitudinal d.F) (TimeChange.transverse d.F) t +
    measured p B n z y i t = _
  rw [h.chi,h.shear]
  rfl

theorem mass_eq (hm : p.C = m) (b : ℝ) (i : ℕ) :
    p.M (L b i) = Q b (i+1)^m := by
  rw [Tuning.M,PacketBudget.mass,hm,PacketBudget.q_scales,Real.rpow_natCast]

theorem Whole.measured_profile (h : d.Whole P (sourcePath p B n z y i))
    (hd : d.Fitted (y i)) (hf : 0 < first) (hz : Matched n z y) (hi : i+1 ≤ n)
    (hm : p.C = m)
    (hw : (d.packet P (sourcePath p B n z y i) Wb).Solution p (L b i) d.S g W)
    (he : (d.packet P (sourcePath p B n z y i) Wb).EarlyBounds p (L b i) d.S W 8)
    (ht : t ∈ Icc 0 d.S) (hc : d.Close P (measured p B n z y i) 8 t) :
    accurate p.α (cutoff p.α b i)
      (GlobalEnergy.factor p.α (Schauder.amplitude z (i+1)) (span y first t (i+1)))
      (frameRadius p.α b i) (Q b (i+1)^m)
      (BareGlue.wind (y i).F (w b i) (outerVelocity p.lower p.upper B n z y i) t +
        prepared p.lower p.upper B n z (y i) i t)
      (W t) ((d.packet P (sourcePath p B n z y i) Wb).dt p (L b i) W t) := by
  have ht' : t ∈ Icc 0 (Scales.T b) :=
    Icc_subset_Icc_right (d.time.2.trans_eq hd.time) ht
  have H := h.profile hw he (by decide) ht
    (measured_smooth p B n z y (by omega : i ≤ n) ht') hc
  dsimp only at H
  rw [hd.speed hf hz hi ht',hd.wind, mass_eq hm] at H
  exact H

theorem Whole.measured_slow (h : d.Whole P (sourcePath p B n z y i))
    (hd : d.Fitted (y i)) (hf : 0 < first) (hz : Matched n z y) (hi : i+1 ≤ n)
    (hm : p.C = m)
    (hw : (d.packet P (sourcePath p B n z y i) Wb).Slow p (L b i) d.T)
    (hb : Track d.T 6 Wb (UniformDecay.time d.T Wb))
    (ht : t ∈ Icc 0 d.T) (hc : d.Close P (measured p B n z y i) 8 t) :
    accurate p.α (cutoff p.α b i)
      (GlobalEnergy.factor p.α (Schauder.amplitude z (i+1)) (span y first t (i+1)))
      (frameRadius p.α b i) (Q b (i+1)^m)
      (BareGlue.wind (y i).F (w b i) (outerVelocity p.lower p.upper B n z y i) t)
      (Wb t) (UniformDecay.time d.T Wb t) := by
  have ht' : t ∈ Icc 0 (Scales.T b) := hd.time ▸ ht
  have H := h.background hw hb (hd.time.symm ▸ T_pos b) (by decide) ht
    (measured_smooth p B n z y (by omega : i ≤ n) ht') hc
  dsimp only at H
  rw [hd.speed hf hz hi ht',hd.wind,mass_eq hm] at H
  exact H

theorem Whole.geometry (h : d.Whole P (sourcePath p B n z y i))
    (hw : (d.packet P (sourcePath p B n z y i) Wb).Slow p (L b i) d.T)
    (he : (d.packet P (sourcePath p B n z y i) Wb).EarlyBounds p (L b i) d.S W 8)
    (hm : 10 ≤ p.m) {K : ℝ} (hK : 8 ≤ K) (ht : t ∈ Icc 0 d.S) :
    BareGlue.Confined (frameRadius p.α b i) (W t-Wb t) ∧
    ContDiff ℝ (8:ℕ) (W t-Wb t) ∧
    BareGlue.PlaneBound 8 (W t-Wb t) (Q b (i+1)^K) ∧
    (∀ x : Point, |x.2| ≤ 1/2 → Wb t x = 1 ∧ W t x = 1) ∧
    ∀ x ∈ TrialGap.test, W t x = 0 := by
  obtain ⟨hs,hr,hb⟩ := he.eight hm h.large h.number hK ht
  rw [PacketBudget.q_scales] at hb
  refine ⟨hs,hr,hb,fun x hx => ⟨hw.slowOne t (Icc_subset_Icc_right d.time.2 ht)
    x (by linarith),he.plateau ht x hx⟩,?_⟩
  intro x hx
  have h₂ : 3/2 ≤ x.2 := hx.2.1
  exact (he.margins _ ht).2 _ (by linarith [le_abs_self x.2])

end FrameData

end GsqgSingular.EarlyEnergy
