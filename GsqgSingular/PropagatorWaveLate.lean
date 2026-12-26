module

public import GsqgSingular.PropagatorWaveCost

@[expose] public section

/-! # Recovering derivatives on the double terminal window -/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Filter Horizontal.VerticalJet
open Hyperplane (Schedule radius radius_pos radius_mono)

variable {ε α a b d l h r₀ Q C D L η K p : ℝ} {φ : ℝ → ℝ}
    {M i : ℕ} (w : StripProfile α ε φ) {S : Schedule a b d}
    {X : ℝ → Jet (domain ε) M} {x₀ g : Jet (domain ε) M}

theorem embed_real (g : Jet (domain ε) M) (x : ℝ) :
    w.embed M (x • g) = x • w.embed M g :=
  map_smul ((w.embed M).restrictScalars ℝ) x g

private theorem wave_start (hQ : 1 ≤ Q) (hr : 0 < r₀)
    (hg : 1+‖g‖ ≤ Q) (hp : ‖x₀‖ ≤ Q^i*radius h r₀ p) :
    ‖x₀ - radius h r₀ p • g‖ ≤ Q^(i+1)*radius h r₀ p := by
  have hρ := radius_pos hr h p
  have hq : 0 < Q := zero_lt_one.trans_le hQ
  refine (_root_.norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_of_nonneg hρ.le,pow_succ]
  have h₁ : Q^i + ‖g‖ ≤ Q^i*Q := by
    have h₂ := le_mul_of_one_le_left (norm_nonneg g) (show 1 ≤ Q^i from one_le_pow₀ hQ)
    linarith only [h₂,mul_le_mul_of_nonneg_left hg (pow_nonneg hq.le i)]
  linarith only [hp,mul_le_mul_of_nonneg_right h₁ hρ.le]

theorem wave_late (hres : w.SpeedEstimate M C) (hslope : w.WaveSlope M K 1 D)
    (hQ : 1 ≤ Q) (hL : 4 ≤ L) (hC : C ∈ Icc 0 L) (hD : 0 ≤ D)
    (hη : 0 ≤ η) (hK : K ≤ L) (hl : l ∈ Icc 0 K) (hh : 0 ≤ h) (hr : 0 < r₀)
    (hp : p ∈ Icc a b) (hlen : b-p ≤ L^42)
    (hw : ∀ r ∈ Icc p b, S.lam r ≤ K ∧ S.shear r ≤ 1)
    (hclose : ∀ r ∈ Icc p b, |S.lam r-l| + S.shear r ≤ η)
    (hX : Solves (w.jetField S M 1) 0 a b a x₀ X)
    (he : w.graphMatrix M (l,0) g = h • g) (hg : 1+‖g‖ ≤ Q)
    (hpay : D*η*‖g‖*L^42 ≤ Q^(-(1/3):ℝ))
    (hi : ‖X p‖ ≤ Q^i*radius h r₀ p)
    (hE : ∀ t ∈ Icc p b, ‖w.embed M (X t) - radius h r₀ t • w.embed M g‖ ≤
      Q^(i+1)*radius h r₀ p + Q^(-(1/3):ℝ)*radius h r₀ t) :
    ∀ t ∈ Icc p b, ‖X t - radius h r₀ t • g‖ ≤
      L^(jetPower α M 1 42) * (Q^(i+1)*radius h r₀ p + Q^(-(1/3):ℝ)*radius h r₀ t) := by
  let W (t : ℝ) := Q^(i+1)*radius h r₀ p + Q^(-(1/3):ℝ)*radius h r₀ t
  have hq := zero_lt_one.trans_le hQ
  have hW : MonotoneOn W (Icc p b) := by
    intro s _ t _ hst
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (radius_mono hh hr hst)
      (Real.rpow_nonneg hq.le _))
  have hs : Icc p b ⊆ Icc a b := Icc_subset_Icc_left hp.1
  have hY := subtract_line (hX.restrict hp (right_mem_Icc.mpr hp.2)) hp.2 he r₀
  have hF := ((w.waveSource_continuous S l h r₀ g).mono hs).intervalIntegrable_of_Icc
    (μ := volume) hp.2
  have hw' (r : ℝ) (hr' : r ∈ Icc p b) : S.lam r ≤ L^1 ∧ S.shear r ≤ L^1 := by
    rw [pow_one]
    exact ⟨(hw r hr').1.trans hK,(hw r hr').2.trans (by linarith only [hL])⟩
  have hl' : 1*(b-p) ≤ L^42 := by rw [one_mul]; exact hlen
  refine w.jet_growth_monotone 1 42 hres hC hL zero_le_one hp.1 le_rfl hw' hl' hY hF hW ?_ ?_
  · intro t ht
    have hb := w.waveSource_integral S hslope hD hl hp.1 hw hη hclose hh hr g ht
    refine add_le_add (wave_start hQ hr hg hi) (hb.trans ?_)
    exact mul_le_mul_of_nonneg_right ((mul_le_mul_of_nonneg_left hlen
      (by positivity : 0 ≤ D*η*‖g‖)).trans hpay) (radius_pos hr _ _).le
  intro t ht
  rw [map_sub,w.embed_real]
  exact hE t ht

end GsqgSingular.Propagator.StripProfile
