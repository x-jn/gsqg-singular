/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileRate
public import GsqgSingular.LateGraphMotion
public import GsqgSingular.FrameExistence

@[expose] public section

/-!
# Closed-window identities for the physical packet

The frame equations give the phase and fast clock derivatives.
Matching the fast scale to the selected motion makes the terminal
frequency a lower bound everywhere on the physical window.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 1000000
open Set
namespace GsqgSingular.LateProfile
open EarlyEnergy (FrameData Tuning)
open LateGraph
open TimeChange (longitudinal)
open StripTimes (q q_pos)

variable {p : Tuning} {H lo hi l L E : ℝ} {b c : ℕ}

theorem strip_phase (d : FrameData p H lo hi l) (hS : d.S < d.T) :
    let I := Icc d.S d.T
    let χ := longitudinal d.F
    let ν := clockSpeed d
    TimeChange.Change d.S d.T ν ∧ ContinuousOn ν I ∧
      ContDiffOn ℝ 1 d.lam I ∧ ContinuousOn χ I ∧
      ∀ t ∈ I, HasDerivWithinAt d.lam (-2*χ t*d.lam t) I t := by
  intro I χ ν
  have hI : I ⊆ Icc 0 d.T := Icc_subset_Icc_left d.time.1
  have hT := d.F.positive _ (right_mem_Icc.mpr (d.time.1.trans d.time.2))
  have hN := mul_pos (q_pos l) (zero_lt_one.trans_le d.data.scale)
  have hc : ContinuousOn ν (Icc 0 d.T) := fun t ht =>
    (TimeChange.speed_derivative (χ := χ) p.α (q l*d.P) hT
      (d.F.positive _ ht) (d.F.dg _ ht)).continuousWithinAt
  have hn := TimeChange.change d.time hc
    (fun t ht => TimeChange.speed_pos p.α hN hT (d.F.positive _ (hI ht)))
  have hm : Continuous (fun t : Icc (0:ℝ) d.T => d.N t) :=
    continuousOn_iff_continuous_domRestrict.mp d.cont
  have he : Continuous (fun t : Icc (0:ℝ) d.T => d.F.e t) :=
    continuousOn_iff_continuous_domRestrict.mp (show ContinuousOn d.F.e (Icc 0 d.T)
      from fun t h => (d.F.de t h).continuousWithinAt)
  have hχ : ContinuousOn χ I :=
    (show ContinuousOn χ (Icc 0 d.T) from continuousOn_iff_continuous_domRestrict.mpr
      (FrameExistence.dot_continuous he (hm.clm_apply he))).mono hI
  have hd (t) (ht : t ∈ I) : HasDerivWithinAt d.lam (-2*χ t*d.lam t) I t :=
    (TimeChange.freq_derivative (χ := χ) d.f d.T (d.F.positive _ (hI ht))
      (d.F.dg _ (hI ht))).mono hI
  refine ⟨hn,hc.mono hI,?_,hχ,hd⟩
  have hu := uniqueDiffOn_Icc hS
  exact (contDiffOn_one_iff_derivWithin hu).mpr
    ⟨fun _ ht => (hd _ ht).differentiableWithinAt,
      ((continuousOn_const.mul hχ).mul (d.lam_cont_full.mono hI)).congr
        (fun t ht => (hd t ht).derivWithin (hu t ht))⟩

theorem strip_motion (d : FrameData p H lo hi l) (hS : d.S < d.T) (hlo : 0 < lo)
    (D : Motion L E)
    (hs : MapsTo (TimeChange.clock d.T (clockSpeed d)) (Icc d.S d.T)
      (Icc (D.clock p.α b c).a 0))
    (hf : ∀ t, ∀ ht : t ∈ Icc d.S d.T,
      (D.stretch p.α b c).lam ⟨TimeChange.clock d.T (clockSpeed d) t,hs ht⟩ = d.lam t) :
    ∀ t ∈ Icc d.S d.T, lo ≤ d.lam t ∧ clockSpeed d t ≤ q l ^ (3:ℕ) := by
  have hn := (strip_phase d hS).1
  have hT := d.F.positive _ (right_mem_Icc.mpr (d.time.1.trans d.time.2))
  have hp := hlo.trans_le d.frequency.1
  have hN := mul_pos (q_pos l) (zero_lt_one.trans_le d.data.scale)
  intro t ht
  have ht' := right_mem_Icc.mpr d.time.2
  have hg := d.F.positive t (Icc_subset_Icc_left d.time.1 ht)
  have h₀ : d.lam d.T ≤ d.lam t := by
    rw [← hf _ ht',← hf _ ht]
    exact D.law.monotone.1 (hs ht) (hs ht') (hn.strict.monotoneOn ht ht' ht.2)
  have h₁ := (TimeChange.freq_final d.f hT).symm.le.trans h₀
  refine ⟨d.frequency.1.trans h₁,?_⟩
  unfold clockSpeed
  rw [TimeChange.speed_eq p.α (q l*d.P) hp hT hg]
  apply le_trans _ d.data.height
  apply mul_le_of_le_one_right hN.le
  exact Real.rpow_le_one (div_nonneg hp.le (hp.trans_le h₁).le)
    ((div_le_one (hp.trans_le h₁)).mpr h₁) (half_pos (zero_lt_one.trans p.lower)).le

end GsqgSingular.LateProfile
