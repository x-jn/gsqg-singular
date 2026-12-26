/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyProjected
public import GsqgSingular.EarlyEnergyTrial
public import GsqgSingular.TrialChoiceWind

@[expose] public section

/-!
# Packet and background estimates for a fixed exterior selection

The extension off the observed physical prefix is kept unchanged. Only
the equality of one stage at one trial point is needed to invoke the
frequency estimate and to compare the two actual exterior fields.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.EarlyEnergy
open Scales (L H T T_pos)
open FrameChain (Stage lengths)
open TrialUpdate (Domain)
open RecoveryEnergy (Plateaus Matched)
open Causal.Observed (matrix)
open BareGlue (Track)
open UniformDecay (time)
open FrameData (measured sourcePath)

variable {p : Tuning} {b c C C₀ C' lo hi first B S t : ℝ} {i n m l : ℕ}
  {K : ℕ → ℝ} {z : Domain p.α b first c C K} {y : ℕ → Stage b}
  {Y : Domain p.α b first c C K → Stage b}
  {P : C(Domain p.α b first c C K × Icc 0 (T b), PreparedOld.Input p.α C₀ (L b i))}
  {W Wb θ : Path} {g : Field} {d : FrameData p C lo hi (L b i)}

theorem OnTrial.close {j : ℕ}
    (h : OnTrial p.lower p.upper p.C C' B n i m Y P)
    (h₀ : d.Whole (project P z) θ) (hd : d.Fitted (Y z)) (hm : j ≤ m)
    (hy : y i = Y z) (hg : LayerScale.Growth b c C' n (lengths y)) (hz : Matched n z y)
    (hS : S ≤ T b) (hpl : Plateaus p.lower p.upper B S n z y)
    (hM : EqOn (y i).M (matrix p.lower p.upper.le B (T_pos b) n z i) (Icc 0 S))
    (ht : t ∈ Icc 0 S) :
    d.Close (project P z) (measured p B n z (fun _ => Y z) i) j t := by
  have ht' : t ∈ Icc 0 (T b) := Icc_subset_Icc_right hS ht
  have ht'' : t ∈ Icc 0 d.T := by rw [hd.time]; exact ht'
  let u : Icc 0 (T b) := ⟨t,ht'⟩
  have hc := h z y hy hg hz hS hpl u ht (hM ht) (d.lam t)
    (h₀.old.freq t ht'') (h₀.upper t ht'')
  intro j hj x hx hy'
  rw [show project P z t = P (z,u) from project_at P z u]
  exact hc j (hj.trans hm) x hx hy'

theorem FrameData.Fitted.rate {r : Stage b} {A : ℝ → PreparedOld.Input p.α C₀ (L b i)}
    (h : d.Fitted r) (t : ℝ) :
    (d.packet A θ Wb).ν t = r.speed p.α i t := by
  change TimeChange.speed p.α (StripTimes.q (L b i)*d.P) d.T d.F.g t = _
  rw [h.stretch,h.time,h.scale,PacketBudget.q_scales,← Scales.H_succ]
  rfl

theorem OnTrial.early_and_slow
    (h : OnTrial p.lower p.upper p.C C' B n i m Y P)
    (hd : d.Fitted (Y z)) (hm : 8 ≤ m) (hl : p.C = l)
    (h₀ : d.Whole (project P z) (sourcePath p B n z (fun _ => Y z) i))
    (hw : (d.packet (project P z) (sourcePath p B n z (fun _ => Y z) i) Wb).Solution
      p (L b i) d.S g W)
    (he : (d.packet (project P z) (sourcePath p B n z (fun _ => Y z) i) Wb).EarlyBounds
      p (L b i) d.S W 8)
    (hb : (d.packet (project P z) (sourcePath p B n z (fun _ => Y z) i) Wb).Slow
      p (L b i) d.T)
    (ht : Track d.T 6 Wb (time d.T Wb))
    (hy : y i = Y z) (hg : LayerScale.Growth b c C' n (lengths y)) (hz : Matched n z y)
    (hi : i < n) (hS : S ≤ T b) (hpl : Plateaus p.lower p.upper B S n z y)
    (hM : EqOn (y i).M (matrix p.lower p.upper.le B (T_pos b) n z i) (Icc 0 S)) :
    let a := d.packet (project P z) (sourcePath p B n z (fun _ => Y z) i) Wb
    (∀ t ∈ Icc 0 d.S, t ≤ S → TrialChoice.packet p.lower p.upper B n z (Y z) i l t
      (W t) (a.dt p (L b i) W t)) ∧
    ∀ t ∈ Icc 0 S, TrialChoice.slow p.lower p.upper B n z (Y z) i l t (Wb t)
      (time (T b) Wb t) := by
  intro a
  have hc := fun {t : ℝ} (h' : t ∈ Icc 0 S) => h.close h₀ hd hm hy hg hz hS hpl hM h'
  have hs := fun (t : ℝ) (h' : t ∈ Icc 0 S) =>
    FrameData.measured_smooth p B n z (fun _ => Y z) hi.le (Icc_subset_Icc_right hS h')
  constructor
  · intro t ht' htS
    have hts : t ∈ Icc 0 S := ⟨ht'.1,htS⟩
    have hu := h₀.profile hw he (by decide) ht' (hs t hts) (hc hts)
    dsimp only at hu
    rw [hd.rate,FrameData.Fitted.wind (y := fun _ => Y z) (i := i) hd,FrameData.mass_eq hl] at hu
    rw [TrialChoice.packet,TrialChoice.outside]
    exact hu
  intro t hts
  have ht' : t ∈ Icc 0 d.T := by rw [hd.time]; exact Icc_subset_Icc_right hS hts
  have hT : 0 < d.T := by rw [hd.time]; exact T_pos b
  have hu := h₀.background hb ht hT (by decide) ht' (hs t hts) (hc hts)
  dsimp only at hu
  rw [hd.rate,FrameData.Fitted.wind (y := fun _ => Y z) (i := i) hd,FrameData.mass_eq hl] at hu
  rw [TrialChoice.slow,TrialChoice.outside,
    congrArg (fun v : ℝ => UniformDecay.time v Wb t) hd.time.symm]
  exact hu

end GsqgSingular.EarlyEnergy
