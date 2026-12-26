/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungHarmonics
public import GsqgSingular.PreparedYoungTransport
public import GsqgSingular.PreparedYoungParity
public import GsqgSingular.CarrierStripRates
public import GsqgSingular.CarrierStripTracked
public import GsqgSingular.CarrierPrincipalTracked

@[expose] public section

/-!
# Exact initial row of the moving iteration

Spatial differentiation of a localized primitive must differentiate
every window. Time differentiation leaves the windows fixed, but
multiplies each frozen stream by the horizontal frequency.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 160000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000
open Set Real
open scoped ENNReal ComplexConjugate
namespace GsqgSingular.PreparedYoung.Packet
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving CutBound)
open LateIteration (Parity Tracked clamp)
open Carrier Carrier.Lift
open Carrier.Principal (ell)

variable {α ε B c : ℝ} {p : ℕ} {φ : ℝ → ℝ} {f : ℝ → ℂ} {Z : Coeff}

section
variable (P : Moving) (G : Grid) (K : ℝ) (m : ℕ)
    (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
    (H : Region α ε P.f φ)
    (hK : 0 ≤ K) (Δ : ℝ) (U V : C(P.Time,Jet (domain ε) m))
    (hb : CutBound G Δ 0 m K P.base B c)

def dZero : P.Paths G K (domain ε) m :=
  predicted (P.admissible hK) Δ p
    (Carrier.Principal.primitive G (ENNReal.ofReal K) P.W H.small H.upper V)
    (fun j => (P.f:ℂ) • Allowance.shellPath P G K m (s.bundle_regular H) j)

include hb

theorem initial_space :
    Spatial (uZero P G K m s H hK Δ U) (vZero P G K m s H hK Δ U) := by
  unfold uZero vZero
  refine Spatial.carrier (Carrier.Principal.symbol_primitive H.small H.upper G _ P.W U)
    hK hb (fun j hj => ?_)
  exact Allowance.shell_dx P G K m s H P.fpos (rpow_pos_of_pos P.Lpos _)
    (Finset.mem_Icc.mpr ⟨(show 1 ≤ 2 by norm_num).trans (Finset.mem_Icc.mp hj).1,
      (Finset.mem_Icc.mp hj).2⟩)

theorem initial_time (hh : P.h = P.f * P.L^(-40:ℝ)) (h : P.TimeDeriv U V) :
    Temporal (uZero P G K m s H hK Δ U) (dZero P G K m s H hK Δ V) := by
  unfold uZero dZero
  refine Temporal.carrier (Carrier.Principal.primitive_time H.small H.upper G _ P h)
    hK hb (fun j hj => ?_)
  exact Allowance.shell_velocity P G K m s H P.fpos (rpow_pos_of_pos P.Lpos _) hh
    ((show 1 ≤ 2 by norm_num).trans (Finset.mem_Icc.mp hj).1)

theorem initial_parity
    (res : Resolves α ε P.f (P.L^(-40:ℝ)) φ)
    (hf : Band.SmoothWave ε φ (α-1) P.f (P.L^(-40:ℝ)) f)
    (ht : P.TimeDeriv U V)
    (hu : ∀ t, ∀ y ∈ domain ε, Horizontal.value 0 (U t) (-y) = -conj (Horizontal.value 0 (U t) y)) :
    Parity 1 (uZero P G K m s H hK Δ U) ∧
    Parity (-1) (vZero P G K m s H hK Δ U) ∧
    Parity 1 (dZero P G K m s H hK Δ V) := by
  have hv := Carrier.Principal.reflected_rate P
    (P.early.trans_lt (neg_lt_zero.mpr P.Spos)) ht hu
  have hu' := Carrier.Principal.parity_ell H.small H.upper G (ENNReal.ofReal K) P.W hu
  have hw := Carrier.Principal.parity_primitive H.small H.upper G (ENNReal.ofReal K) P.W hu
  have hv' := Carrier.Principal.parity_primitive H.small H.upper G (ENNReal.ofReal K) P.W hv
  have hp (j : ℕ) := Allowance.shellPath_parity P G K m (s.prim_regular H) j
    (prim_signs s H res hf)
  have hz (j : ℕ) := Allowance.shellPath_parity P G K m s.regular j
    (displacement_signs s H res hf)
  have hd (j : ℕ) := Allowance.shellPath_smul_parity P G K m (s.bundle_regular H) j
    (bundle_signs s H res hf) P.f
  unfold uZero vZero dZero
  exact ⟨parity_primitive hK hb hw (fun j _ => hp j),
    parity_initial hK hb hu' hw (fun j _ => hz j) (fun j _ => hp j),
    parity_primitive hK hb hv' (fun j _ => hd j)⟩

end

section
variable {X : Type*} [TopologicalSpace X] (I : Set ℝ) [CompactSpace I]
    (Q : X → Moving) (G : Grid) (K : ℝ) (m : ℕ)
    (s : ∀ x, Solution α ε (Q x).f ((Q x).L^(-40:ℝ)) φ f p Z)
    (H : ∀ x, Region α ε (Q x).f φ)
    (hK : 0 ≤ K) (Δ : ℝ) (U V : ∀ x, C((Q x).Time,Jet (domain ε) m))

theorem shell_congr (P : Moving) (G : Grid) (K : ℝ) (m : ℕ)
    {Z' : Coeff} (hZ : ∀ j k, Regular ε (Z j k)) (hZ' : ∀ j k, Regular ε (Z' j k))
    (j : ℕ) (he : Z = Z') :
    Allowance.shellPath P G K m hZ j = Allowance.shellPath P G K m hZ' j := by
  subst Z'
  rfl

theorem initial_tracked
    (hb : ∀ x, CutBound G Δ 0 m K (Q x).base B c)
    (ha : Continuous fun x => (Q x).a)
    (hr : Continuous fun x => (Q x).r₀)
    (hh : Continuous fun x => (Q x).h)
    (x₀ : X) (hf : ∀ x, (Q x).f = (Q x₀).f) (hl : ∀ x, (Q x).L = (Q x₀).L)
    (hu : Continuous fun x => (U x).comp (clamp I (Q x)))
    (hv : Continuous fun x => (V x).comp (clamp I (Q x))) :
    Tracked I (Q:=Q) (fun x => uZero (Q x) G K m (s x) (H x) hK Δ (U x)) ∧
    Tracked I (Q:=Q) (fun x => vZero (Q x) G K m (s x) (H x) hK Δ (U x)) ∧
    Tracked I (Q:=Q) (fun x => dZero (Q x) G K m (s x) (H x) hK Δ (V x)) := by
  have hu' := Carrier.Principal.tracked_ell (H x₀).small (H x₀).upper G I K
    (Q:=Q) (U:=U) hu
  have hw := Carrier.Principal.tracked_primitive (H x₀).small (H x₀).upper G I K
    (Q:=Q) (U:=U) hu
  have hv' := Carrier.Principal.tracked_primitive (H x₀).small (H x₀).upper G I K
    (Q:=Q) (U:=V) hv
  let R := fun j x => Allowance.shellPath (Q x) G K m (s x).regular j
  let A := fun j x => Allowance.shellPath (Q x) G K m ((s x).prim_regular (H x)) j
  let D := fun j x => ((Q x).f:ℂ) •
    Allowance.shellPath (Q x) G K m ((s x).bundle_regular (H x)) j
  have hR (j : ℕ) : Tracked I (Q:=Q) (R j) :=
    Allowance.shellPath_tracked G K m (s x₀).regular j I Q ha hr hh
  have hA (j : ℕ) : Tracked I (Q:=Q) (A j) := by
    have he (x : X) : A j x =
        Allowance.shellPath (Q x) G K m ((s x₀).prim_regular (H x₀)) j := by
      refine shell_congr (Q x) G K m ((s x).prim_regular (H x))
        ((s x₀).prim_regular (H x₀)) j ?_
      rw [hf x,hl x]
    rw [funext he]
    exact Allowance.shellPath_tracked G K m ((s x₀).prim_regular (H x₀)) j I Q ha hr hh
  have hD (j : ℕ) : Tracked I (Q:=Q) (D j) := by
    have he (x : X) : D j x = ((Q x₀).f:ℂ) •
        Allowance.shellPath (Q x) G K m ((s x₀).bundle_regular (H x₀)) j := by
      unfold D
      refine congrArg₂ (fun (b : ℂ) (v : (Q x).Paths G K (domain ε) m) => b • v)
        (congrArg Complex.ofReal (hf x))
        (shell_congr (Q x) G K m ((s x).bundle_regular (H x))
          ((s x₀).bundle_regular (H x₀)) j ?_)
      rw [hf x]
    rw [funext he]
    exact tracked_smul
      (Allowance.shellPath_tracked G K m ((s x₀).bundle_regular (H x₀)) j I Q ha hr hh) _
  exact ⟨tracked_primitive (p:=p) (Z:=A) hK hb hw (fun j _ => hA j),
    tracked_initial (p:=p) (Z:=R) (V:=A) hK hb hu' hw
      (fun j _ => hR j) (fun j _ => hA j),
    tracked_primitive (p:=p) (Z:=D) hK hb hv' (fun j _ => hD j)⟩

end
end GsqgSingular.PreparedYoung.Packet
