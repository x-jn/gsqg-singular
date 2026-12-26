/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileWindowSpeed
public import GsqgSingular.MovingProfileNarrow
public import GsqgSingular.SlowGraphNorm
public import GsqgSingular.SlowGraphFamily
public import GsqgSingular.EarlyKernelGraph

@[expose] public section

/-! # The unperturbed physical graph on the late interval -/

noncomputable section
open Set
namespace GsqgSingular.MovingProfile

open Scales FrameChain
open EarlyEnergy (Parameters project project_cont)
open SlowGraph (Profile Prepared continuous_slice sizeScale)
open GraphLevel (Admissible signedDensity bands GraphEquation)
open GraphLevel.Estimates (domain Bounded rescale)
open PacketBudget (radius)
open StripTimes (q)
open PV.Convolution (taper)

set_option maxRecDepth 8000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

variable {a : Parameters} {b c C₀ τ e R : ℝ} {m i j N : ℕ} {φ : ℝ → ℝ}
  {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
  {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
  {F : RowFamily a b i X} {Φ : Profile a.α e N}

theorem Timed.slow_window (h : Timed a C₀ c τ b m i Y θ P F)
    (bg : Prepared Φ a.C a.H C₀ a.lo a.hi R j (L b i)) (hR : 0 ≤ R)
    (hj : N ≤ j) (hn : 9 ≤ N) (hφ : Φ.φ = φ) (hρ : Φ.ρ = taper) {k' : ℕ} (hn' : k' ≤ N) (x : X) :
    let S := F.S x
    let ν := (Y x).speed a.α i
    let k := TimeChange.freq F.f (T b) (Y x).F.g
    let β := TimeChange.transverse (Y x).F
    let I := Icc S (T b)
    let Zb := bg.sheet (F.frame x) (T_pos b) (continuous_slice (p := a.tune 8) (X := project P) (project_cont P) x)
    let d := radius a.α 20 (L b i)
    Admissible e I (signedDensity φ) Zb ∧
    (∃ Bt : ℝ, 0 ≤ Bt ∧ graphJets e 1 Bt S (T b) k Zb) ∧
    (∀ t ∈ I, Bounded (domain e) k' (2^k' * sizeScale (L b i)) (rescale Zb t (k t))) ∧
    (∀ t ∈ I, ∀ ξ, ∀ y ∈ bands e, Zb ((t,-ξ),-y) = -Zb ((t,ξ),y)) ∧
    ∀ t ∈ I, GraphEquation I e (EarlyKernel.Gd a.α d) (signedDensity φ)
      k Zb t (ν t) (β t) (PreparedOld.stream a.C a.H (k t) (project P x t)) := by
  intro S ν k β I Zb d
  let hX := continuous_slice (p := a.tune 8) (X := project P) (project_cont P) x
  have hfit := (h.1 x).1
  have hs := (h.1 x).2.2.1.2
  have hz := bg.window_admissible (F.frame x) (T_pos b) hX hs
  rw [hφ] at hz
  have hJets := bg.graphJets (F.frame x) (T_pos b) hX hR hj hs hn (le_refl (1:ℝ))
  rw [h.frequency x] at hJets
  have hi : I ⊆ Icc 0 (T b) := Icc_subset_Icc_left (F.endTime x).1
  refine ⟨hz,hJets,?_,fun _ ht => bg.sheet_odd (F.frame x) (T_pos b) hX (hi ht),?_⟩
  · intro t ht
    have hsize := bg.sheet_size_at (F.frame x) (T_pos b) hX hn' hR hj (hi ht)
    rw [h.frequency x] at hsize
    exact hsize
  · intro t ht
    have hd : Φ.physical d = EarlyKernel.Gd a.α d := by
      rw [Profile.physical,hρ]
      rfl
    have hv : TimeChange.speed a.α (q (L b i)*(F.frame x).P)
        (F.frame x).T (F.frame x).F.g = ν := by
      rw [hfit.stretch,hfit.time,hfit.scale,PacketBudget.q_scales,← H_succ]
      rfl
    have hg := bg.window_equation (F.frame x) (T_pos b) hX ht
    change GraphEquation I e (Φ.physical d) (signedDensity Φ.φ) (F.frame x).lam Zb t
      (TimeChange.speed a.α (q (L b i)*(F.frame x).P) (F.frame x).T (F.frame x).F.g t)
      (TimeChange.transverse (F.frame x).F t)
      (PreparedOld.stream a.C a.H ((F.frame x).lam t) (project P x t)) at hg
    rw [hd,hφ,h.frequency x,hv,hfit.shear] at hg
    exact hg

end GsqgSingular.MovingProfile
end
