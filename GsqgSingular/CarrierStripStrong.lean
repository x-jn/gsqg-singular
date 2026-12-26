/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierStripModes
public import GsqgSingular.CarrierStripLate
public import GsqgSingular.CarrierStripDegree

@[expose] public section

/-!
# The strong horizontal and vertical bound for each moving shell

An uncapped order 2m estimate pays for a full factor (1+|k|)^m
in addition to all the vertical derivatives through order m. The
same majorant works at every time, including the early interval.
-/

noncomputable section

namespace GsqgSingular.Carrier.Lift
open Set MeasureTheory Horizontal Horizontal.VerticalJet Horizontal.Weights
open Horizontal.KernelData (Strip)
open scoped ENNReal ComplexConjugate
open PacketBudget LateGraph Propagator
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 800000

set_option synthInstance.maxSize 512
set_option maxHeartbeats 1400000

namespace Allowance
variable {α ε Ω Q K C F : ℝ} {p m j : ℕ} {φ : ℝ → ℝ} {D : coefficientData} {Z : Coeff}
    {f : ℝ → ℂ} {G : Capped.Grid} (P : LateGraph.Moving)

def exactSquare : Weights P.Time where
  ω := 1
  ρ := P.W.ρ
  w := amp P ^ 2
  ω_pos _ := zero_lt_one
  ρ_nonneg := P.W.ρ_nonneg
  w_pos t := by change 0 < P.r t ^ 2; exact sq_pos_of_pos (P.r_pos _)

theorem exactSquare_amp (t : P.Time) : |amp P t|^2 ≤ (exactSquare P).w t := by
  change |P.r t|^2 ≤ P.r t ^ 2
  rw [abs_of_pos (P.r_pos _)]

def Strong (G : Capped.Grid) (K : ℝ) (m : ℕ)
    (v : P.Paths G K (domain ε) m) (C F : ℝ) : Prop :=
  ∃ g : ℤ → ℝ, Summable g ∧ (∀ i, 0 ≤ g i) ∧ (∑' i, g i) ≤ C ∧
    ∀ (i : ℤ) (t : P.Time),
      Real.exp (P.radius t * |G.freq i|) * (1+|G.freq i|)^m *
        ‖Capped.coeff v i t‖ ≤ g i * F * P.r t ^ 2

theorem strong_of_lift (u : Strip (exactSquare P) G.measure ε (m+m))
    (v : P.Paths G K (domain ε) m)
    (he : ∀ i t, derivativeCLM (domain ε) (m+m) (by omega : 0+m ≤ m+m)
      (coeff u (G.freq i) t) = Capped.coeff v i t)
    (hF : 0 < F) (hu : ‖u‖ ≤ C * F) :
    Strong P G K m v C F := by
  let a := fun i => (exactSquare P).envelope (G.freq i) (coeff u (G.freq i))
  have hs : HasSum a ‖u‖ := first_mass u
  have ha : HasSum (fun i => a i / F) (‖u‖ / F) := by
    simpa only [div_eq_mul_inv] using hs.mul_right F⁻¹
  refine ⟨_,ha.summable,fun i => div_nonneg ((exactSquare P).envelope_nonneg _ _) hF.le,
    ha.tsum_eq.trans_le ((div_le_iff₀ hF).mpr hu),?_⟩
  intro i t
  rw [div_mul_cancel₀ _ hF.ne',← he i t, mul_assoc]
  let k := G.freq i
  let z := coeff u k t
  have hx := (exactSquare P).le_envelope k (coeff u k) t
  change Real.exp (P.radius t * |k|) / (P.r t)^2 * A 1 k z ≤ a i at hx
  rw [div_mul_eq_mul_div,div_le_iff₀ (sq_pos_of_pos (P.r_pos _))] at hx
  refine le_trans ?_ hx
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  rw [show 1+|G.freq i| = Horizontal.P 1 k by simp [Horizontal.P,k]]
  exact (mul_le_mul_of_nonneg_left (norm_le_A zero_le_one k _)
    (pow_nonneg (P_nonneg zero_le_one k) _)).trans
    (derivative_le_A zero_le_one k z (by omega : 0+m ≤ m+m) (by omega : 0+m+m ≤ m+m))


variable (G : Capped.Grid) (K : ℝ) (m : ℕ)

theorem strong_shell (hZ : ∀ j k, Regular ε (Z j k)) (j : ℕ)
    (h₀ : 0 < ε) (hε : ε ≤ 1/10) (hF : 0 < F)
    (hu : ‖shellWave (exactSquare P) (integers G) (m+m) hZ (amp P) j‖ ≤ C * F) :
    Strong P G K m (shellPath P G K m hZ j) C F := by
  refine strong_of_lift P _ _ ?_ hF hu
  intro i t
  rw [← shellPath_coeff P G K (m+m) hZ j (exactSquare P) i]
  exact shellPath_lower P G K (m+m) hZ j (by omega) h₀ hε i t

variable (s : Solution α ε P.f (P.L^(-40:ℝ)) φ f p Z)
    (H : Region α ε P.f φ) (res : Resolves α ε P.f (P.L^(-40:ℝ)) φ)
    (hΩ : P.f ≤ Ω) (h₁ : 1 ≤ Ω) (hd : ∀ a, ∀ z ∈ pairs p, 0 ≤ D a z)
    (hc : Entries p ε (P.L^(-40:ℝ)) Z D) (hr : P.r₀ ≤ P.L^(-78:ℝ))
    (hj : j ∈ Finset.Icc 2 p)

include H res hΩ h₁ hd hc hr hj

theorem strong_wave :
    Strong P G K m (shellPath P G K m s.regular j)
      (tailCost Ω Ω p D (m+m)) (P.L^2) :=
  strong_shell P G K m s.regular j H.small H.upper (pow_pos P.Lpos _)
    (degree_wave (integers G) (m+m) s H res hΩ P.large hd hc (V := exactSquare P)
      (fun _ => h₁) (radius_le P hΩ) (exactSquare_amp P) (amp_limit P hr) hj)


theorem strong_primitive
    (hq : GraphKernel.ProfileJet ε (m+m+1) (fun t => (GraphLevel.signedDensity φ t : ℂ)) Q) :
    Strong P G K m (shellPath P G K m (s.prim_regular H) j)
      (primitiveCharge p α Ω Q Ω D (m+m)) (P.L^40) :=
  strong_shell P G K m (s.prim_regular H) j H.small H.upper (pow_pos P.Lpos _)
    (degree_primitive (integers G) (m+m) s H res hΩ P.large hd hc (V := exactSquare P)
      (fun _ => h₁) (radius_le P hΩ) (exactSquare_amp P) (amp_limit P hr) hj P.fpos hq)

end Allowance
end GsqgSingular.Carrier.Lift
