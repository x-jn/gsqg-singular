/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfilePerturb
public import GsqgSingular.LateProfileShift
public import GsqgSingular.BareGlueOne
public import GsqgSingular.BareGlueDivision
public import GsqgSingular.BareTangentWind
public import GsqgSingular.BareTangentYoungBounds
public import GsqgSingular.RecoveryEnergyExterior
public import GsqgSingular.TrialField
public import GsqgSingular.ScalesUniform

@[expose] public section

/-!
# The two local tests in the actual trial

Here the scalar rate is the derivative on the closed late slab and
the old field is measured at the stage under test. Only the estimate
at the time of observation requires a comparison of prepared and
measured old velocities.
-/

noncomputable section
open Set Filter
open scoped ContDiff
namespace GsqgSingular.LateProfile.Trial
open GraphLevel GraphLevel.Estimates
open GlobalEnergy (shifted)
open BareGlue (accurate wind frameRadius PlaneBound Confined)
open RecoveryEnergy (outerVelocity)
open Causal.Observed (cutoff)
open Scales (L Q T w eventually_all_L)
open TrialUpdate (Trials)
open FrameChain (Stage)
open TimeChange (longitudinal transverse)
open Plane (copy Overlap rate)

variable {α β B b first c C e : ℝ} {φ : ℝ → ℝ} {m n i : ℕ}
  {Ω : ℕ → Schauder.Window}

theorem wind_eq (ha : 1 < α) (hu : α < 2) (E : ℝ)
    (z : Trials Ω α b first c C) (p : Stage b) (n i : ℕ) (t : ℝ) :
    wind p.F (w b i) (outerVelocity ha hu E n z (fun _ => p) i) t =
      EarlyProfile.affine (longitudinal p.F) (transverse p.F) t +
        TrialYoung.outer ha hu E n i (cutoff α b i) z p t := rfl

theorem outer_smooth (ha : 1 < α) (hu : α < 2) (E : ℝ)
    (z : Trials Ω α b first c C) (p : Stage b)
    (hi : i ≤ n) {t : ℝ} (ht : t ∈ Icc 0 (T b)) :
    ContDiff ℝ (6:ℕ) (TrialYoung.outer ha hu E n i (cutoff α b i) z p t) := by
  have hh := (BareTangent.wind_family ha hu E n z (fun _ => p) hi
    (le_refl (T b)) 0).slice ⟨t,ht⟩
  exact (OldField.scaled_smooth hh (p.F.δ (w b i) t) (p.F.e t) (p.M t)).of_le (by simp)

set_option maxHeartbeats 900000 in
theorem packet (ha : 1 < α) (hu : α < 2)
    (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10)
    (hB : 0 ≤ B) (hm : 0 < m) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
    ∀ {Ω : ℕ → Schauder.Window} {first c C E a t : ℝ} {n : ℕ}
      {z : Trials Ω α b first c C} {p : Stage b} {Z : Event → ℝ}
      {lam : ℝ → ℝ} {U : Point → Point},
      let s := t+a
      let d := cutoff α b i
      let M := PacketBudget.mass (m:ℝ) (L b i)
      let I := Icc a (T b)
      let W := scalarPath (signedDensity φ) lam Z
      let O := EarlyProfile.affine (longitudinal p.F) (transverse p.F) s
      let V := TrialYoung.outer ha hu E n i d z p s
      let Y := BareTangent.prepared ha hu E n z p i s
      let ν := p.speed α i s
      let err := defect I ν (O+U+Y) (EarlyKernel.Kd α d (W s)) W s
      0 ≤ a → t ∈ Icc 0 (T b-a) → i ≤ n →
      Admissible e I (signedDensity φ) Z → Thin e Z s →
      Bounded (domain e) 7 B (rescale Z s (lam s)) →
      ContDiff ℝ (6:ℕ) U →
      (∀ k ≤ 8, ∀ x : Point, |x.1| ≤ PacketBudget.boxSize α (L b i) → |x.2| ≤ 2 →
        ‖iteratedFDeriv ℝ k U x - iteratedFDeriv ℝ k V x‖ ≤ Real.exp (-50000*M)) →
      ContDiff ℝ (6:ℕ) err → GlobalEnergy.SupBound 1 6 err (Real.exp (-2000*M)) →
      accurate α d ν (frameRadius α b i) (Q b (i+1)^m)
        (wind p.F (w b i) (outerVelocity ha hu E n z (fun _ => p) i) s + Y)
        (shifted a W t) (shifted a (rate a (T b) W) t) := by
  filter_upwards [eventually_all_L (Plane.measured_profile h he he' hB
    (by exact_mod_cast hm : (0:ℝ) < m))] with b hp
  intro i Ω first c C E a t n z p Z lam U s d M I W O V Y ν err
    ha₀ ht hi H hz hreg hu' hc hr herr
  have hs : s ∈ I := Plane.late_mem a (T b) ht
  have hs' : s ∈ Icc 0 (T b) := ⟨ha₀.trans hs.1,hs.2⟩
  have hV : ContDiff ℝ (6:ℕ) V := outer_smooth ha hu E z p hi hs'
  have hM : M = Q b (i+1)^m := by
    rw [show M = StripTimes.q (L b i) ^ (m:ℝ) from rfl,
      PacketBudget.q_scales,Real.rpow_natCast]
  rw [wind_eq,← hM]
  exact hp i (lam := lam) (α := α) (d := d) (ν := ν)
    (O := O) (Y := Y) H hs hz hreg hu' hV hc hr herr

theorem finite_field (ha : 1 < α) (hβ : 1 ≤ β)
    (h : Band.Bump e φ) (he : 0 < e) (he' : e ≤ 1/10) (hB : 0 ≤ B) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
    ∀ {Z Z₀ : Event → ℝ} {lam : ℝ → ℝ} {a t P r c₀ : ℝ},
      let I := Icc a (T b)
      let s := t+a
      let W := scalarPath (signedDensity φ) lam (copy P Z Z₀)
      let Wb := scalarPath (signedDensity φ) lam Z₀
      let v := shifted a W t - Wb s
      t ∈ Icc 0 (T b-a) →
      Admissible e I (signedDensity φ) Z → Admissible e I (signedDensity φ) Z₀ →
      Overlap e I r P Z Z₀ → r < P → 0 < c₀ → c₀ ≤ lam s →
      r < c₀ * PacketBudget.radius α 40 (L b i) → 2 ≤ PacketBudget.radius α 40 (L b i) →
      Thin e Z s → Thin e Z₀ s →
      Bounded (domain e) 8 B (rescale Z s (lam s)) →
      Bounded (domain e) 8 B (rescale Z₀ s (lam s)) →
      Confined (frameRadius α b i) v ∧ ContDiff ℝ (8:ℕ) v ∧
        PlaneBound 8 v (Q b (i+1)^β) := by
  filter_upwards [eventually_all_L (Plane.packet_bound ha hβ h he he' hB)] with b hp
  intro i Z Z₀ lam a t P r c₀ I s W Wb v ht H Hb ho hr hc hl hR hR' hz hb hf hf'
  rw [← PacketBudget.q_scales b i]
  exact hp i (lam := lam) H Hb ho hr (Plane.late_mem a (T b) ht) hc hl hR hR' hz hb hf hf'

end GsqgSingular.LateProfile.Trial
