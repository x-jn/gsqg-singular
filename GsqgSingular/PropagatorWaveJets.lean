module

public import GsqgSingular.PropagatorWaveLate

@[expose] public section

/-! # Both vertical estimates for the principal wave

Retain the stronger estimate on the interval ending at the earlier
junction p. This trace is what permits the loss in the weighted
terminal estimate to be only a fixed power of L.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Horizontal.VerticalJet
open Hyperplane (Schedule WaveBounds FullGraph radius radius_pos)

variable {ε α a e d l h r₀ Q C D L η K p : ℝ} {φ : ℝ → ℝ}
    {M : ℕ} (w : StripProfile α ε φ) {S : Schedule a 0 d}
    {X : ℝ → Jet (domain ε) M} {x₀ g : Jet (domain ε) M}
    {Y : ℝ → FullGraph (Band.density φ)}

structure WaveJetBounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a p e Q : ℝ) (i : ℕ) (ρ : ℝ → ℝ) (g : E) (X : ℝ → E) : Prop where
  initial : ∀ r ∈ Icc a p, ‖X r‖ ≤ Q^i*ρ p
  early : ∀ r ∈ Icc a e, ‖X r‖ ≤ Q^i*ρ e
  late : ∀ r ∈ Icc e 0, ‖X r - ρ r • g‖ ≤ Q^(-(1/4):ℝ)*ρ r

theorem wave_jets (n : ℕ) (hres : w.SpeedEstimate M C) (hslope : w.WaveSlope M K 1 D)
    (hQ : 4 ≤ Q) (hL : 4 ≤ L) (hC : C ∈ Icc 0 L) (hc : C ≤ Q) (hD : 0 ≤ D)
    (hη : 0 ≤ η) (hK : K ≤ L) (hl : l ∈ Icc 0 K) (hh : 0 ≤ h) (hr : 0 < r₀)
    (hp : p ∈ Icc a 0) (he : e ∈ Icc p 0) (hlen : 0-p ≤ L^42)
    (hw : ∀ r ∈ Icc p 0, S.lam r ≤ K ∧ S.shear r ≤ 1)
    (hclose : ∀ r ∈ Icc p 0, |S.lam r-l| + S.shear r ≤ η)
    (hlong : 0-a ≤ Q^2) (hcoeff : ∀ t ∈ Icc a 0, S.lam t + S.shear t ≤ Q^n)
    (hX : Solves (w.jetField S M 1) 0 a 0 a x₀ X)
    (hg : w.graphMatrix M (l,0) g = h • g) (hG : 1+‖g‖ ≤ Q)
    (hGN : ‖w.embed M g‖ ≤ Real.sqrt 2)
    (hY : WaveBounds a p e Q (Q^(30*n+200)) (radius h r₀) (w.embed M g) Y)
    (hXY : ∀ t ∈ Icc a 0, w.embed M (X t) = Y t)
    (hi : ‖x₀‖ ≤ Q^(traceDegree α M n) * ‖Y a‖)
    (hpay : D*η*‖g‖*L^42 ≤ Q^(-(1/3):ℝ))
    (hcost : L^(jetPower α M 1 42)*(2*Q^(-(1/3):ℝ)) ≤ Q^(-(1/4):ℝ))
    (htail : ∀ t, e ≤ t → 2*Q^(waveDegree α M n+1)*radius h r₀ p ≤
      Q^(-(1/3):ℝ)/2*radius h r₀ t) :
    WaveJetBounds a p e Q (waveDegree α M n) (radius h r₀) g X := by
  let ρ := radius h r₀
  have hq : 1 ≤ Q := by linarith only [hQ]
  have hq₀ := zero_lt_one.trans_le hq
  have hn : 0 ≤ L := by linarith only [hL]
  have h₀ := left_mem_Icc.mpr (hp.1.trans hp.2)
  rw [← hXY _ h₀] at hi
  have main := w.wave_early n hres (show C ∈ Icc 0 Q from ⟨hC.1,hc⟩) hQ
    hp hlong hcoeff hX hi (radius_pos hr h p).le
  have hinit : ∀ t ∈ Icc a p, ‖X t‖ ≤ Q^(waveDegree α M n)*ρ p := by
    apply main
    intro t ht
    rw [hXY t (Icc_subset_Icc_right hp.2 ht)]
    exact (hY.initial_window t ht).trans (wave_term hQ (radius_pos hr _ _).le hGN _)
  refine ⟨hinit,?_,?_⟩
  · refine w.wave_early n hres ⟨hC.1,hc⟩ hQ (Icc_subset_Icc_left hp.1 he)
      hlong hcoeff hX hi (radius_pos hr h e).le ?_
    intro t ht
    rw [hXY t (Icc_subset_Icc_right he.2 ht)]
    refine (hY.early t ht).trans ?_
    have hc₀ := wave_term hQ (radius_pos hr h e).le hGN 0
    rw [pow_zero,mul_one] at hc₀
    exact hc₀.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq (by omega))
      (radius_pos hr _ _).le)
  intro t ht
  have hE (r : ℝ) (hr' : r ∈ Icc p 0) :
      ‖w.embed M (X r)-ρ r • w.embed M g‖ ≤
        Q^(waveDegree α M n+1)*ρ p + Q^(-(1/3):ℝ)*ρ r := by
    rw [hXY r (Icc_subset_Icc_left hp.1 hr'),
      add_comm (Q^(waveDegree α M n+1)*ρ p)]
    refine (hY.double _ hr').trans (add_le_add ?_ ?_)
    · refine mul_le_mul_of_nonneg_right ?_ (radius_pos hr _ _).le
      have h₂ : ‖w.embed M g‖ ≤ 2 :=
        hGN.trans (Real.sqrt_le_self_iff.mpr (.inr one_le_two))
      have hx := mul_le_mul_of_nonneg_left h₂ (Real.rpow_nonneg hq₀.le (-(1/3):ℝ))
      linarith only [hx]
    · exact (wave_term hQ (radius_pos hr h p).le hGN _).trans
        (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hq
          ((waveDegree_ge α M n).trans (Nat.le_succ _))) (radius_pos hr _ _).le)
  have hv := w.wave_late hres hslope hq hL hC hD hη hK hl hh hr hp hlen hw hclose
    hX hg hG hpay (hinit p (right_mem_Icc.mpr hp.1)) hE t (Icc_subset_Icc_left he.1 ht)
  exact hv.trans (wave_pay_tail hn hq₀.le (htail t ht.1) hcost (radius_pos hr _ _).le)

end GsqgSingular.Propagator.StripProfile
