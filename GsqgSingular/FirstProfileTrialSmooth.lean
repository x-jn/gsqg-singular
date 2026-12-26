/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfileSeeds
public import GsqgSingular.FirstProfileSmoothFamily
public import GsqgSingular.FirstProfileEvolution
public import GsqgSingular.FirstProfileObservable

@[expose] public section

/-!
# Smooth topology on the full closed first trial
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set GraphLevel Scales FrameChain SmoothStability

variable {α e R κ f b c C U M B : ℝ} {φ : ℝ → ℝ} {h : Band.Bump e φ}
  {p n : ℕ} {d : PacketBudget.coefficientData} {u : ℝ → ℂ} {Z : Carrier.Coeff}
  {v : WaveBounds} {J K I : ℕ → ℝ}

set_option maxHeartbeats 1800000 in
theorem Choice.Produced.smooth {a : Choice α R (L b 0) κ h p d f u Z}
    {s : Band.Scales (α-1) R e} (H : a.Produced s c C U M v K J I B n) :
    let X := Choice.Input α b f c C I
    let δ := width α (L b 0) f
    let r : X → Path := TrialYoung.initialData a.period.ha a.period.hb.le B n (1/16)
    let D := priceAt (plane a.period.ha a.period.hb s h) (sizePrice U d)
    ∃ g : X → Path, ∃ Q : Assignment α b δ f (1/16) M v J r g,
      (∀ x, TrialChoice.spectral (b := b) (first := δ) (c := c) (C := C) (K := I)
        a.period.ha a.period.hb B e D κ φ n x f (g x)) ∧
      Continuous (fun z : X × Icc (0:ℝ) (T b) =>
        (⟨g z.1 z.2,(Q.state z.1).regular z.2 z.2.property⟩ : Smooth)) := by
  obtain ⟨g,Q,Y,hY,hg⟩ := H
  have he : g = fun x => scalar a.period.pos (T b) f (width α (L b 0) f)
      (signedDensity φ) (Y x) := funext fun x => (hg x).1
  subst g
  refine ⟨_,Q,?_,?_⟩
  · intro x
    obtain ⟨h₀,hP,hδ,hY',hf,hk⟩ := hg x
    exact ⟨height α (L b 0) f,a.period.pos,(L b 0)^(-40:ℝ),2^5,u,Y x,
      selectedTrace α f U (L b 0) 5 p d K,h₀,hP,hδ,hY',hf,hk⟩
  exact trial_smooth a.period.ha a.period.hb a.period.hd a.small a.period.pos h
    (fun i => (hg i).2.2.2.1.admissible) hY Q.state

set_option maxHeartbeats 1800000 in
theorem Choice.Produced.evolution {a : Choice α R (L b 0) κ h p d f u Z}
    {s : Band.Scales (α-1) R e} (H : a.Produced s c C U M v K J I B n) :
    let X := Choice.Input α b f c C I
    let δ := width α (L b 0) f
    let r : X → Path := TrialYoung.initialData a.period.ha a.period.hb.le B n (1/16)
    let D := priceAt (plane a.period.ha a.period.hb s h) (sizePrice U d)
    ∃ g : X → Path, ∃ Q : Assignment α b δ f (1/16) M v J r g,
      (∀ x, TrialChoice.spectral (b := b) (first := δ) (c := c) (C := C) (K := I)
        a.period.ha a.period.hb B e D κ φ n x f (g x)) ∧
      Continuous (fun z : X × Icc (0:ℝ) (T b) =>
        (⟨g z.1 z.2,(Q.state z.1).regular z.2 z.2.property⟩ : Smooth)) ∧
      ClosedMotion α b δ r g ∧ ∀ x, ∀ t ∈ Icc 0 (T b),
        mean (fun y => g x t y ^ 2) = mean (fun y => g x 0 y ^ 2) := by
  obtain ⟨g,Q,hs,hg⟩ := H.smooth
  refine ⟨g,Q,hs,hg,closed_motion a.period.ha a.period.hb a.period.hd a.small
    (TrialYoung.initial_continuous a.period.ha a.period.hb.le B n a.period.hd
      (by norm_num : (0:ℝ) < 1/16)) Q.state hg,?_⟩
  intro x t ht
  exact (Q.state x).l2_eq a.period.ha a.period.hb a.period.hd a.small
    (OnCell.trial a.period.ha a.period.hb.le B n a.period.hd x) ht

end GsqgSingular.FirstProfile
