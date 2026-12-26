module

public import GsqgSingular.PropagatorHigh
public import GsqgSingular.PropagatorScales
public import GsqgSingular.HyperplaneUniform

@[expose] public section

/-! # The high-frequency branch of ev:lv for the moving and frozen bands

The source G denotes the real components of i ι N, before multiplication
by λ k. Thus its energy weight is √2 ‖G‖. The constants come from the
two quadratic forms of the actual profile, uniformly over all the
schedules and harmonics in the stated ranges.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter Hyperplane
open Band (Scales Space Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}
    (σ : Scales q R ε) (p : Profile ε ν)
    {L P Q S f c e k s₀ h ω a aI δ : ℝ} {G : ℝ → Pair (Space ν)}

def highLower : ℝ := (high_windows σ p).choose
def highUpper : ℝ := (high_windows σ p).choose_spec.choose
def highBound (B : ℝ) := Real.sqrt ((highUpper σ p + 5/4 * B) / highLower σ p)

theorem highLower_pos : 0 < highLower σ p :=
  (high_windows σ p).choose_spec.choose_spec.1

theorem highUpper_one : 1 ≤ highUpper σ p :=
  (high_windows σ p).choose_spec.choose_spec.2.1

theorem highBound_nonneg (B : ℝ) : 0 ≤ highBound σ p B := Real.sqrt_nonneg _

theorem highBound_flow (w : Schedule s₀ 0 δ) (hk : 0 ≤ k) (hk' : 7/2 < k)
    (hl : 3/4 * Band.kc ν q 0 ≤ w.lam 0)
    (t : ℝ) (ht : t ∈ Icc s₀ 0) (B : ℝ) (hB : w.shear t ≤ B) :
    ∀ v ∈ Icc t 0, ∀ u ∈ Icc v 0,
      ‖flow (w.evolution σ p hk).contA v u‖ ≤ highBound σ p B :=
  (high_windows σ p).choose_spec.choose_spec.2.2 w hk hk' hl t ht B hB

omit [IsProbabilityMeasure ν] in
theorem scaled_integrable (w : Schedule s₀ 0 δ) (k : ℝ) (hs : s₀ ≤ 0)
    (hG : IntervalIntegrable G volume s₀ 0) :
    IntervalIntegrable (fun r => (w.lam r * k) • G r) volume s₀ 0 :=
  hG.continuousOn_smul (by rw [uIcc_of_le hs]; exact w.cont_lam.mul continuousOn_const)

/-- The high branch always starts from zero at the actual left endpoint. -/
def highPath (w : Schedule s₀ 0 δ) (hk : 0 ≤ k) (hs : s₀ ≤ 0)
    (hG : IntervalIntegrable G volume s₀ 0) : ℝ → Pair (Space ν) :=
  solveInt (w.evolution σ p hk).contA (scaled_integrable w k hs hG) s₀ 0

theorem highPath_solves (w : Schedule s₀ 0 δ) (hk : 0 ≤ k) (hs : s₀ ≤ 0)
    (hG : IntervalIntegrable G volume s₀ 0) :
    Solves (w.evolution σ p hk).A (fun r => (w.lam r * k) • G r)
      s₀ 0 s₀ 0 (highPath σ p w hk hs hG) :=
  solveInt_solves _ _ (left_mem_Icc.mpr hs) 0

theorem scaled_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hf : 0 ≤ f) (hk : 0 ≤ k) (x : E) :
    Real.sqrt 2 * ‖(f * k) • x‖ = f * k * (Real.sqrt 2 * ‖x‖) := by
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hf hk)]
  ring

/-- The high part of ev:lv and ev:thin on the moving strip.
Take c = 3 κ₀/4, e = C_Λ, h = λ_f μ, S = c₀ L/h and
ω = Q^C₆ r_e. The upper bound on S suffices for the powers here. -/
theorem moving_high (M : ℕ) (w : Schedule s₀ 0 δ) (hk : 7/2 < k)
    (hL : 1 ≤ L) (hlq : L ≤ Q) (hp : P ∈ Icc 1 (L^20))
    (hc : 0 < c) (hf : c ≤ f) (hlarge : 128 / c ≤ Q)
    (hscale : (highUpper σ p + 5/4) / highLower σ p ≤ Q)
    (hS : 0 < S) (hS' : S ≤ L^41 / c) (he : -S ∈ Icc s₀ 0)
    (hω : 0 < ω) (hh : 0 ≤ h) (ha : 0 ≤ a) (haI : 0 ≤ aI)
    (hcut : 3/4 * Band.kc ν q 0 ≤ f) (hfin : w.lam 0 = f) (hexp : 0 ≤ e)
    (hglobal : ∀ r ∈ Icc s₀ 0, w.lam r + w.shear r ≤ Q^e)
    (hlate : ∀ r ∈ Icc (-S) 0, |w.lam r - f| + w.shear r ≤ min f 1)
    (hG : IntervalIntegrable G volume s₀ 0)
    (hgI : ∀ᵐ r ∂volume.restrict (Icc s₀ (-S)),
      Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
        (Real.sqrt 2 * ‖G r‖) ≤ 2 * ω * aI)
    (hgJ : ∀ᵐ r ∂volume.restrict (Icc (-S) 0),
      Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M *
        (Real.sqrt 2 * ‖G r‖) ≤ (1 / L^78) * amplitude (1 / L^78) h r * a) :
    let X := highPath σ p w (by linarith only [hk] : 0 ≤ k) (he.1.trans he.2) hG
    let V := vSup (-(Q^2)) (movingRadius f P Q S) (energyWeight ω (1/L^78) h S) M k
      (fun t => X (max s₀ t))
    X s₀ = 0 ∧ 0 ≤ V ∧
      V ≤ 128 * P * Q^2 / f * highBound σ p (Q^e) * Q^e * aI +
        128 * P * S * highBound σ p 1 * (1/L^78) * a ∧
      V ≤ 128 * highBound σ p 1 / c / L^17 * a + Q^(24 + 2 * e) * aI := by
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hs := he.1.trans he.2
  have hs₀ := left_mem_Icc.mpr hs
  have hcut' := hcut.trans_eq hfin.symm
  have hB : w.shear s₀ ≤ Q^e :=
    (le_add_of_nonneg_left (w.lam_nonneg _ hs₀)).trans (hglobal _ hs₀)
  have hB' : w.shear (-S) ≤ 1 :=
    (le_add_of_nonneg_left (abs_nonneg _)).trans
      ((hlate _ (left_mem_Icc.mpr he.2)).trans (min_le_right _ _))
  have hu : ∀ r ∈ Icc s₀ (-S), w.lam r ∈ Icc 0 (Q^e) := by
    intro r hr
    have hr' := Icc_subset_Icc_right he.2 hr
    exact ⟨w.lam_nonneg _ hr',
      (le_add_of_nonneg_right (w.shear_nonneg _ hr')).trans (hglobal _ hr')⟩
  have hv : ∀ r ∈ Icc (-S) 0, w.lam r ∈ Icc 0 (2*f) := by
    intro r hr
    have hr' := Icc_subset_Icc_left he.1 hr
    refine ⟨w.lam_nonneg _ hr',?_⟩
    linarith only [abs_le.mp ((le_add_of_nonneg_right (w.shear_nonneg _ hr')).trans
      ((hlate r hr).trans (min_le_left _ _))) |>.2]
  have hL₀ := zero_lt_one.trans_le hL
  have hQ := hL₀.trans_le hlq
  have hC := highBound_nonneg σ p 1
  have hsrc : ∀ᵐ r ∂volume.restrict (Icc s₀ 0),
      Real.sqrt 2 * ‖(w.lam r * k) • G r‖ ≤ w.lam r * k * (Real.sqrt 2 * ‖G r‖) := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with r hr
    exact (scaled_norm (w.lam_nonneg _ hr) hk₀ (G r)).le
  have hpath := highPath_solves σ p w hk₀ hs hG
  obtain ⟨h₀,h₁,h₂⟩ := ev_lv_moving (N := fun r => Real.sqrt 2 * ‖G r‖) M (hc.trans_le hf) (zero_lt_one.trans_le hp.1)
    hQ hS hk hω (by positivity : 0 ≤ 1 / L^78) hh (Real.rpow_pos_of_pos hQ e).le
    (highBound_nonneg σ p (Q^e)) hC haI ha he (w.evolution σ p hk₀).contA
    (scaled_integrable w k hs hG) hpath (highBound_flow σ p w hk₀ hk hcut' _ hs₀ _ hB)
    (highBound_flow σ p w hk₀ hk hcut' _ he _ hB') hu hv hsrc hgI hgJ
  exact ⟨h₀,h₁,h₂,ev_thin_moving hL hlq hc hf hlarge hp hS' (highLower_pos σ p)
    (zero_le_one.trans (highUpper_one σ p)) hscale hexp hC ha haI h₂⟩

/-- The high part of the first periodic strip. Its length L^40 and
source allowance L⁻¹⁵⁶ are independent of the lattice. -/
theorem first_high (M : ℕ) (hk : 7/2 < k) (hL : 1 ≤ L) (hp : P ∈ Icc 1 (L^20))
    (hf : 0 < f) (hcut : 3/4 * Band.kc ν q 0 ≤ f) (ha : 0 ≤ a)
    (hG : IntervalIntegrable G volume (-(L^40)) 0)
    (hg : ∀ᵐ r ∂volume.restrict (Icc (-(L^40)) 0),
      Real.exp (firstRadius f P (L^40) r * k) * (1 + |k|)^M *
        (Real.sqrt 2 * ‖G r‖) ≤ (1 / L^78)^2 * a) :
    let w := Schedule.frozen (-(L^40)) 0 f 0 hf.le le_rfl
    let X := highPath σ p w (by linarith only [hk] : 0 ≤ k)
      (neg_nonpos.mpr (pow_nonneg (zero_le_one.trans hL) _)) hG
    let V := vSup (-(L^40)) (firstRadius f P (L^40)) (fun _ => 1/L^78) M k X
    X (-(L^40)) = 0 ∧ 0 ≤ V ∧
      V ≤ 32 * P * L^40 * highBound σ p 0 * (1/L^78) * a ∧
      V ≤ 32 * highBound σ p 0 / L^17 * a := by
  have hk₀ : 0 ≤ k := by linarith only [hk]
  have hL₀ := zero_lt_one.trans_le hL
  have ht := pow_pos hL₀ 40
  have hs := neg_nonpos.mpr ht.le
  let w := Schedule.frozen (-(L^40)) 0 f 0 hf.le le_rfl
  have hC := highBound_nonneg σ p 0
  have hb := highBound_flow σ p w hk₀ hk hcut _ (left_mem_Icc.mpr hs) 0 le_rfl
  have hpath := highPath_solves σ p w hk₀ hs hG
  obtain ⟨h₀,h₁,h₂⟩ := ev_lv_first (N := fun r => Real.sqrt 2 * ‖G r‖) M hf
    (zero_lt_one.trans_le hp.1) ht hk (by positivity : 0 < 1 / L^78) hC ha
    (w.evolution σ p hk₀).contA (scaled_integrable w k hs hG) hpath hb
    (.of_forall fun r => (scaled_norm hf.le hk₀ (G r)).le) hg
  exact ⟨h₀,h₁,h₂,h₂.trans (mul_le_mul_of_nonneg_right (high_first_power hL hp hC) ha)⟩

end GsqgSingular.Propagator
