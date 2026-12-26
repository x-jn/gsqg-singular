/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileRowsSource
public import GsqgSingular.MovingProfileAttached
public import GsqgSingular.TrialChoiceCoupled

@[expose] public section

/-!
# Exact physical sources on the selected trajectories

The old field is evaluated at its original physical time. The young field
can be periodized in the lattice solves because it vanishes outside the
central physical cell.
-/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.MovingProfile

open Scales FrameChain Propagator
open EarlyEnergy (Parameters project project_cont)
open SlowGraph (Profile Prepared continuous_slice)
open TrialChoice (Program Responses admissibleTimes Components energyOrder jetOrder)
open TrialChoice.Responses (stretchAt)
open LateGraph LateIteration
open LateProfile.Lattice (ExactSource)
open GraphLevel (signedDensity)
open Band (density)
open PacketBudget (radius rounds mass)
open StripTimes (q exponent)

set_option maxRecDepth 9500
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3700000

variable {a : Parameters} {b c C₀ τ e R R₁ η δ : ℝ} {m i j n : ℕ}
  {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
  {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
  {F : RowFamily a b i X} {Φ : Profile a.α e 15}
  {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {w : StripProfile a.α e φ} {σ : Band.Scales (a.α-1) R e}
  {J B : ℕ → ℝ} {Z : Program w σ a.c η J} {W : Z.Cell (L b i)}
  {hb : admissibleTimes a c τ b}
  {hy : ∀ x, (Y x).admissible c a.H τ i}
  {hf : F.f ∈ Icc a.lo a.hi}
  {h : Timed a C₀ c τ b m i Y θ P F} {hr : a.c ≤ 1}
  {bg : Prepared Φ a.C a.H C₀ a.lo a.hi R₁ j (L b i)}

theorem selected_source (u : Components hb hy hf h hr bg (energyOrder a.α) (jetOrder a.α))
    (v : Responses W (hb.motion hy hf h hr))
    (hstd : Responses.Standard Z (hb.motion hy hf h hr) a.C a.H B δ n)
    (hfit : YoungStrip.Late.Fits a.α (exponent a.α) a.H (L b i))
    (hd : 8 ≤ radius a.α 20 (L b i)) (x : X)
    (hsmall : PlainSmall (stretchAt (hb.motion hy hf h hr x)) (u.f x) (1/128)) :
    let l := L b i
    let D := hb.motion hy hf h hr x
    let Bh := hb.shearHat hy hf h hr x
    let ν := (Y x).speed a.α i
    let tc := TimeChange.clock (T b) ν
    let lam := TimeChange.freq F.f (T b) (Y x).F.g
    let y := v.run x a.H a.C tc (u.f x) Bh (u.E₀ x) (u.E₁ x)
    let Zb := bg.sheet (F.frame x) (T_pos b) (continuous_slice (p := a.tune 8) (X := EarlyEnergy.project P) (project_cont P) x)
    let d := radius a.α 20 l
    let N := rounds (mass a.C l)
    (∀ z ≤ N, (y.scheme.run y.row z).Reflects ∧ (y.scheme.run y.row z).Derivatives ∧
      LateAnalytic.Safe (stretchAt D) (u.f x + (y.scheme.run y.row z).v)) →
    ∀ t, ∀ ht : t ∈ Icc (F.S x) (T b),
      PreparedYoung.confined (q l ^ 2) (θ x t) → lam t ∈ Icc a.lo (q l ^ exponent a.α) →
      let s : (Responses.clockAt D).Time := ⟨tc t,(hb.exact hy hf h hr x ht).1⟩
      let Ψb := PreparedOld.stream a.C a.H (lam t) (project P x t)
      ExactSource y.scheme y.row tc ν Zb N t s (EarlyKernel.Gd a.α d)
        (signedDensity φ) (lam t) (TimeChange.transverse (Y x).F t)
        (LateProfile.Forcing.stream a.α d Ψb (θ x t)) Ψb := by
  intro l D Bh ν tc lam y Zb d N hdyn t ht hθ hlam s Ψb
  have htime := (hb i).2 hy hf h x
  have hphase := hb.exact hy hf h hr x ht
  have hs : LateAnalytic.Safe (stretchAt D) (u.f x) :=
    hsmall.mono (show (1:ℝ)/128 ≤ 1/32 by norm_num)
  have hv : ν t ≠ 0 := (htime.rescale.pos _ ht).ne'
  have he (z : ℕ) (hz : z ≤ N) :=
    window_source u x ht hs (hdyn z hz).2.2 (hdyn z hz).1.2.1
  exact rows_source (σ := tc) (ν := ν) (Zb := Zb) (Ψb := Ψb)
    (B := B 14) (c := δ) (t := t) w (by decide : 0 < (14:ℕ)) Z.profile D
    (energyOrder a.α) (jetOrder a.α) (u.f x) Bh (u.E₀ x) (u.E₁ x)
    y.scheme.V y.scheme.X y.row hd hfit (a.positive.trans_le hlam.1)
    hlam.2 hθ hphase.1 hv hphase.2.1 (hb.hat_scaled hy hf h hr x ht)
    rfl (fun z hz => (hstd x).cells 14 (z+1) hz)
    (u.attached x).reflected.1 (fun z hz => (hdyn z hz).1.2.1.1)
    hs (fun z hz => (hdyn z hz).2.2) he (fun z hz => (hdyn z hz).2.1)
    (original_sheet u x ht)

end GsqgSingular.MovingProfile
end
