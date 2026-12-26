module

public import GsqgSingular.PropagatorJetBand

@[expose] public section

/-! # The moving jet estimate on the extended path

The parameter A₀ controls all the lower derivatives in the early
residual. C₀ is the small coefficient of the same derivative. The
fixed exponent needed for the early loss depends on their bounds,
the trace bound, and the analytic slope, independently of Γ and B.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Horizontal.VerticalJet Set MeasureTheory

variable {E : Set ℝ} [CompactSpace E] {M : ℕ}
    {A : ℝ → Jet E M →L[ℝ] Jet E M} {X F N : ℝ → Jet E M} {x : Jet E M}
    {s₀ k A₀ C₀ C K₀ K U V P S Q f f₀ r₀ L α h Γ B aI : ℝ}
    {τ : ℝ → ℝ} {g : ℕ → ℝ}

structure EarlyJetInput (A : ℝ → Jet E M →L[ℝ] Jet E M) (F X N : ℝ → Jet E M)
    (τ ρ v : ℝ → ℝ) (a s k A₀ C₀ V D : ℝ) : Prop where
  nonneg : ∀ r ∈ Icc a s, 0 ≤ τ r
  energy : ∀ r ∈ Icc a s, Real.exp (ρ r*k) * (1+|k|)^M * τ r ≤ V * v r
  source : ∀ᵐ r ∂volume.restrict (Icc a s),
    Real.exp (ρ r*k) * (∑ i ∈ Finset.range (M+1), horizontal M k i * jetNorm N i r) ≤ D
  residual : ∀ j ≤ M, ∀ y : E, ∀ᵐ r ∂volume.restrict (Icc a s), ∃ ω : ℝ,
    jetSpeed j y (X r) (A r (X r) + F r) ω ≤ (C₀ * jetNorm X j r +
      A₀ * (jetNorm N j r + (τ r + ∑ i ∈ Finset.range j, jetNorm X i r))) * k

def earlyGain (M : ℕ) (f₀ K₀ A₀ m : ℝ) :=
  (1 + lowFactor M f₀) * (3 + 2*A₀*(1/m))^(M+1) * (2 + lowFactor M f₀ * K₀)

theorem moving_early_jet [Nonempty E]
    (hX : Solves A F s₀ 0 s₀ x X) (he : -S ∈ Icc s₀ 0) (hs : -(Q^2) ≤ s₀)
    (hk : 0 ≤ k) (hf : 0 < f) (hf₀ : f ≤ f₀) (hp : 1 ≤ P) (hQ : 0 < Q) (hS : 0 < S)
    (hr : 0 < r₀) (hΓ : 1 ≤ Γ) (hV : 0 ≤ V) (haI : 0 ≤ aI)
    (hK₀ : 0 ≤ K₀) (hA₀ : 0 ≤ A₀) (hC₀ : 0 ≤ C₀)
    (hsmall : C₀ * (1 / rate f P (Q^2)) ≤ 1/2)
    (hi : ‖x‖ ≤ K₀ * (Γ * amplitude r₀ h (-S)) * V) (hz : 7/2 < k → x = 0)
    (hI : EarlyJetInput A F X N τ (movingRadius f P Q S)
      (energyWeight (Γ * amplitude r₀ h (-S)) r₀ h S)
      s₀ (-S) k A₀ C₀ V (Γ * amplitude r₀ h (-S) * aI)) :
    let ω := Γ * amplitude r₀ h (-S)
    let d := earlyGain M f₀ K₀ A₀ (rate f P (Q^2))
    ∀ j ≤ M, ∀ r ∈ Icc (-(Q^2)) (-S), Real.exp (movingRadius f P Q S r*k) *
      horizontal M k j * jetNorm X j (max s₀ r) ≤ d * ω * (V+aI) := by
  intro ω d
  let H := lowFactor M f₀
  let I := (2 + H*K₀) * ω * (V+aI)
  have hH : 0 ≤ H := lowFactor_nonneg _ _
  have hΓ₀ := zero_lt_one.trans_le hΓ
  have hω : 0 < ω := mul_pos hΓ₀ (mul_pos hr (Real.exp_pos _))
  have hI₀ : 0 ≤ I := by unfold I; positivity
  have hp₀ := zero_lt_one.trans_le hp
  have hs₀ : s₀ ∈ Icc (-(Q^2)) 0 := ⟨hs,he.1.trans he.2⟩
  have hρ {t : ℝ} (ht : t ∈ Icc (-(Q^2)) 0) :=
    movingRadius_bounds hf hp₀ hQ hS (hs.trans he.1) ht
  have hρ₀ : 0 ≤ movingRadius f P Q S s₀ :=
    le_trans (by unfold baseRadius; positivity) (hρ hs₀).1
  have hinit (j : ℕ) (_ : j ≤ M) :
      Real.exp (movingRadius f P Q S s₀*k) * horizontal M k j * jetNorm X j s₀ ≤ I := by
    have htrace : jetNorm X j s₀ ≤ K₀ * ω * V := by
      rw [jetNorm,hX.2.1]
      exact (norm_component_le E M j x).trans hi
    have hzero (hk' : 7/2 < k) : jetNorm X j s₀ = 0 := by
      rw [jetNorm,hX.2.1,hz hk',map_zero,norm_zero]
    refine (weighted_trace M j hf hf₀ hp hk (hρ hs₀).2 (jetNorm_nonneg X j _)
      htrace hzero).trans ?_
    change H * (K₀ * ω * V) ≤ (2 + H*K₀) * ω * (V+aI)
    linarith only [show 0 ≤ ω*V by positivity,show 0 ≤ ω*aI by positivity,
      show 0 ≤ H*K₀*ω*aI by positivity]
  have hv (r : ℝ) (hr' : r ∈ Icc s₀ (-S)) :
      Real.exp (movingRadius f P Q S r*k) * (1+|k|)^M * τ r ≤ V*(2*ω) :=
    (hI.energy r hr').trans (mul_le_mul_of_nonneg_left (energyWeight_early hr.le hΓ hr'.2 h) hV)
  have hsum : ω*aI + V*(2*ω) ≤ I := by
    unfold I
    linarith only [show 0 ≤ ω*aI by positivity,show 0 ≤ H*K₀*ω*(V+aI) by positivity]
  have hmain := vertical_early hX he hk (rate_pos hf hp₀ (sq_pos_of_pos hQ))
    hA₀ hC₀ hI₀ (movingRadius_continuous f P Q S).continuousOn
    (fun _ hv _ hr' => (movingRadius_early f P Q hr'.2 hv.2).ge) hinit hsmall
    hI.nonneg hv hI.source hsum hI.residual
  intro j hj r hr'
  have hzero (hk' : 7/2 < k) : jetNorm X j s₀ = 0 := by
    rw [jetNorm,hX.2.1,hz hk',map_zero,norm_zero]
  refine (earlyjet_extension M j hf hf₀ hp hk he.1 hρ₀
    (fun _ ht => (hρ (Icc_subset_Icc_right he.2 ht)).2)
    (jetNorm_nonneg X j s₀) hzero (hmain j hj) r hr').trans_eq ?_
  unfold d earlyGain I H
  ring

/-- The two choices of exponents interact only through this single
gap condition. The pre-factor 1 + lowFactor is independent of L. -/
theorem earlyGain_gap {d e C₆ C₇ m : ℝ}
    (hL : 1 ≤ L) (hl : 41 ≤ Real.log L) (hG : 4*(1 + lowFactor M f₀) ≤ L)
    (hK : 0 ≤ K₀) (hA : 0 ≤ A₀) (hm : 0 < m)
    (hQ : Q = Real.exp ((Real.log L)^2)) (hE : 2 + lowFactor M f₀ * K₀ ≤ Q^e)
    (hD : 3 + 2*A₀*(1/m) ≤ Q^d)
    (hgap : d * ((M+1:ℕ):ℝ) + e + C₆ + 1 ≤ C₇) :
    earlyGain M f₀ K₀ A₀ m * Q^C₆ ≤ (1/L^40)/4 * Q^C₇ := by
  subst Q
  let Q := Real.exp ((Real.log L)^2)
  have hq : 1 ≤ Q := Real.one_le_exp (sq_nonneg _)
  have hq₀ := zero_lt_one.trans_le hq
  have hF := lowFactor_nonneg M f₀
  have hp := earlyjet_power (c := e) (a := 1) hq hm hA
    (by positivity : 0 ≤ 2 + lowFactor M f₀ * K₀)
    (by simpa only [mul_one] using hE) hD M
  rw [mul_one] at hp
  rw [earlyGain,mul_assoc (1 + lowFactor M f₀)]
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
    (by positivity)).trans (moving_jet_gap hL hl hG hgap)

/-- Ev:lj on both moving windows and the entire constant extension.
Here K includes the bound on the late coefficient divided by λ_f. -/
theorem ev_lj_moving [Nonempty E]
    (hX : Solves A F s₀ 0 s₀ x X) (he : -S ∈ Icc s₀ 0) (hs : -(Q^2) ≤ s₀)
    (ha : 1 < α) (ha' : α < 2) (hL : 1 ≤ L) (hp : P ∈ Icc 1 (L^20))
    (hk : 0 ≤ k) (hf : 0 < f) (hf₀ : f ≤ f₀) (hQ : 0 < Q)
    (hS : 0 < S) (hS' : S ≤ U * L^41) (hh : 0 ≤ h)
    (hr : 0 < r₀) (hΓ : 1 ≤ Γ) (hB : 1 ≤ B) (hstep : Γ ≤ jetRatio α L * B)
    (hV : 0 ≤ V) (haI : 0 ≤ aI) (hg : ∀ j ≤ M, 0 ≤ g j)
    (hK₀ : 0 ≤ K₀) (hA₀ : 0 ≤ A₀) (hC₀ : 0 ≤ C₀)
    (hsmall : C₀ * (1 / rate f P (Q^2)) ≤ 1/2)
    (hi : ‖x‖ ≤ K₀ * (Γ * amplitude r₀ h (-S)) * V) (hz : 7/2 < k → x = 0)
    (hgap : earlyGain M f₀ K₀ A₀ (rate f P (Q^2)) * Γ ≤ (1/L^40)/4 * B)
    (hK : 0 ≤ K) (hlarge : 4*(64*K*U) ≤ L) (hC : 0 ≤ C) (hcost : C ≤ K * f)
    (hI : EarlyJetInput A F X N τ (movingRadius f P Q S)
      (energyWeight (Γ * amplitude r₀ h (-S)) r₀ h S)
      s₀ (-S) k A₀ C₀ V (Γ * amplitude r₀ h (-S) * aI))
    (hJ : LateJetInput A F X N τ (movingRadius f P Q S)
      (energyWeight (Γ * amplitude r₀ h (-S)) r₀ h S)
      (jetWeight B (jetRatio α L) r₀ h S) g (-S) k r₀ C V (2-α) (singularCutoff α L)) :
    let J := verticalSup (-(Q^2)) s₀ (movingRadius f P Q S) (jetWeight B (jetRatio α L) r₀ h S) k X
    ∀ j ≤ M, 0 ≤ J j ∧ J j ≤ (1/L^40) * (V + ∑ i ∈ Finset.range j, J i) +
      128*K*P*S*r₀*g j + (1/L^40)/2 * aI := by
  have hL₀ := zero_lt_one.trans_le hL
  have hp₀ := zero_lt_one.trans_le hp.1
  have hB₀ := zero_lt_one.trans_le hB
  obtain ⟨hη,hη'⟩ := jetRatio_bounds hL α
  have hratio (j : ℕ) (r : ℝ) := movingJetWeight_ratios hη hη' hr hB hΓ hstep j h S r
  have hmain := moving_early_jet hX he hs hk hf hf₀ hp.1 hQ hS hr hΓ hV haI hK₀
    hA₀ hC₀ hsmall hi hz hI
  have hinit (j : ℕ) (hj : j ≤ M) :=
    moving_jet_initial (M := M) (j := j) (ρ := movingRadius f P Q S)
      (J := jetNorm X j) (s := s₀) (u := -(Q^2)) (k := k) (h := h)
      hr (by positivity : 0 ≤ 1/L^40) hη hB hV haI le_rfl hgap (hmain j hj)
  intro J j hj
  obtain ⟨h₀,h₁⟩ := late_at_scale hX hs he ha ha' hL hp hS hS' hk
    (rate_pos hf hp₀ hS) (by positivity : 0 ≤ 64*K) hlarge hC hr
    (late_slope_cost hf hp₀ hS hcost) hV (by positivity : 0 ≤ (1/L^40)/4 * aI) hg
    (fun j _ => (jetWeight_mono hr.le hh hη B S j).monotoneOn _)
    (fun j _ r _ => jetWeight_pos hr hB₀ hη h S j r)
    (movingRadius_continuous f P Q S).continuousOn
    (fun _ _ _ hr' => (movingRadius_late f P Q hr'.1 hr'.2).ge)
    (fun j _ r _ => (hratio j r).1) (fun j _ i hij r _ => (hratio j r).2 i hij)
    hinit hJ j hj
  exact ⟨h₀,h₁.trans_eq (by ring)⟩

end GsqgSingular.Propagator
