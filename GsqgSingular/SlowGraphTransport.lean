/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.SlowGraphIdentity
public import GsqgSingular.EarlyProfileBackground
public import GsqgSingular.GraphLevelPrincipal

@[expose] public section

/-!
# The slow profile solves the spatially localized transport equation

The square cutoff is exactly the one defining the early principal value.
Outside the active region the level identity permits an arbitrary exterior
velocity. Thus it also applies to the vertically localized old field.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1100000
open Set Filter MeasureTheory
open scoped ENNReal ContDiff
namespace GsqgSingular.SlowGraph
open Causal PacketBudget PV.Convolution

variable {T α ε H l A B R b d : ℝ} {m : ℕ}

def Profile.tapered {φ : ℝ → ℝ} (hφ : Band.Bump ε φ) (ha : 1 < α) (hb : α < 2)
    (he : 0 < ε) (he' : ε ≤ 1/10) (hm : 0 < m) : Profile α ε m :=
  ⟨φ,taper,hφ,taper_even,taper_smooth.continuous.measurable,
    fun r => by rw [abs_of_nonneg (taper_mem r).1]; exact (taper_mem r).2,
    fun _ ht => taper_one (by simpa only [Real.norm_eq_abs] using ht),ha,hb,he,he',hm⟩

theorem Profile.physical_eq {P : Profile α ε m} (hρ : P.ρ = taper) (d : ℝ) (z : Point) :
    P.physical d z.1 z.2 = (EarlyKernel.outer d * PV.Convolution.green α) z := by
  rw [Pi.mul_apply,GraphLevel.Principal.green_eq_potential P.lower P.upper]
  change P.ρ (z.1/d) * P.ρ (z.2/d) * _ =
    taper (d⁻¹*z.1) * taper (d⁻¹*z.2) * _
  rw [hρ,div_eq_mul_inv,div_eq_mul_inv,mul_comm z.1,mul_comm z.2]

theorem generator (v : Point) :
    ∃ D : Point →L[ℝ] ℝ, GraphLevel.hamiltonian D = v := by
  refine ⟨(ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v.2 -
      (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight v.1, ?_⟩
  simp [GraphLevel.hamiltonian]

namespace Strip
variable (S : Strip T H l) {P : Profile α ε m} {hl : 1 ≤ l}
    {X : C(Time T, PreparedOld.Input α B l)} {u : S.Space α ε A hl m}
    (h : S.conclusion P A R b X u)

def speed (α : ℝ) := TimeChange.speed α (StripTimes.q l * S.P) T S.F.g

theorem speed_continuous (α : ℝ) : ContinuousOn (S.speed α) (Icc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr (S.speedPath α).continuous

theorem shear_continuous : ContinuousOn (TimeChange.transverse S.F) (Icc 0 T) :=
  continuousOn_iff_continuous_domRestrict.mpr S.shearPath.continuous

def Agrees (A : ℝ) (X : C(Time T, PreparedOld.Input α B l))
    (O : Velocity) : Prop :=
  ∀ t : Time T, ∀ z : Point, 7/10 ≤ |z.2| → |z.2| ≤ 13/10 →
    O t z = Synthesis.rotatedGradient (S.forcing A X t) z

theorem forcing_smooth (hΞ : 0 < PreparedOld.cutoff α A B l) (t : Time T) :
    ContDiff ℝ ∞ (S.forcing A X t) :=
  PreparedOld.plane_smooth hΞ (div_pos (S.frequency_pos t) (cells_pos H l)) _ _


theorem exterior_generator {O : Velocity} (hO : S.Agrees A X O)
    (hΞ : 0 < PreparedOld.cutoff α A B l) (t : Time T) (z : Point) :
    ∃ D : Point →L[ℝ] ℝ, GraphLevel.hamiltonian D = O t z ∧
      (3/4 < |z.2| → |z.2| < 5/4 → HasFDerivAt (S.forcing A X t) D z) := by
  by_cases hz : 3/4 < |z.2| ∧ |z.2| < 5/4
  · have hd := (S.forcing_smooth (X := X) hΞ t).differentiable (by simp) z
    exact ⟨fderiv ℝ (S.forcing A X t) z,
      (hO t z (by linarith [hz.1]) (by linarith [hz.2])).symm,
      fun _ _ => hd.hasFDerivAt⟩
  · obtain ⟨D,hD⟩ := generator (O t z)
    exact ⟨D,hD,fun h₁ h₂ => (hz ⟨h₁,h₂⟩).elim⟩

include h

theorem velocity_eq (hρ : P.ρ = taper) {t : ℝ} (ht : t ∈ Icc 0 T) (z : Point) :
    GraphLevel.velocity (P.physical (radius α 20 l)) (S.profile P A u t) z =
      EarlyKernel.Kd α (radius α 20 l) (S.profile P A u t) z := by
  have hs : ContDiff ℝ 1 (S.profile P A u t) := by
    unfold conclusion at h
    exact GraphLevel.slice_smooth (h.admissible.W_C1 (uniqueDiffOn_Icc S.time)
      S.frequency_regular) ht
  rw [(S.identity h).velocity_eq _ ht,
    (EarlyKernel.Kd_potential P.lower P.upper (radius_pos _ _ _) hs z).2]
  simp_rw [Profile.physical_eq hρ]
  rfl


theorem transport (hρ : P.ρ = taper) {O : Velocity} (hO : S.Agrees A X O)
    (hΞ : 0 < PreparedOld.cutoff α A B l) :
    EarlyProfile.Transport T
      (EarlyProfile.affine (TimeChange.longitudinal S.F) (TimeChange.transverse S.F) +
        EarlyProfile.background α (radius α 20 l) (S.speed α) (S.profile P A u) O)
      (S.profile P A u) := by
  intro t ht z
  let s : Time T := ⟨t,ht⟩
  have hdfreq := TimeChange.freq_derivative (χ := TimeChange.longitudinal S.F) S.f T
    (S.F.positive t ht) (S.F.dg t ht)
  obtain ⟨D,hD,hg⟩ := S.exterior_generator hO hΞ s z
  have hi := S.identity h
  have hv := S.velocity_eq h hρ ht z
  unfold conclusion at h
  have he := hi.transport t ht _ _ _ _ (S.frequency_pos s).ne' hdfreq (h.equation s) z D hg
  rw [GraphLevel.drift,hD,hv,add_assoc] at he
  exact he

end Strip

end GsqgSingular.SlowGraph
