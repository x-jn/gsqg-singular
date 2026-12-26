module

public import GsqgSingular.HyperplaneClock

@[expose] public section

/-!
# Keeping the factor k at tiny frequencies

When the frozen rate is below the weight exponent, only the early
forcing determines the initial data. In particular the late forcing
cannot remove the factor k from the source of the graph equation.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Filter Set
open Band (Scales Profile)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a e t k μ L Q δ l η r₀ I N : ℝ}

theorem sigma_linear (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ k > 0, Band.sigma ν q k 0 ≤ k * C := by
  obtain ⟨C,hC,h⟩ := diagonal_uniform s p
  refine ⟨C,hC,?_⟩
  intro k hk
  rcases lt_or_ge k (Band.kc ν q 0) with hu | hu
  · obtain ⟨a,x,y,ha,hx,hm,_⟩ := Band.growing_mode s p hk le_rfl hu
    have hx' : x ≠ 0 := by intro he; simp [he] at hx
    have hd := h k 0 hk.le le_rfl
    rw [mul_zero,add_zero] at hd
    rw [mode_sigma s p hk ha hx hm]
    exact mul_le_mul_of_nonneg_left ((mode_rate_le s p hk le_rfl ha hx' hm).trans hd) hk.le
  · rw [Band.sigma,Band.tauSq_stable s p hk le_rfl hu,Real.sqrt_zero,mul_zero]
    exact mul_nonneg hk.le (zero_le_one.trans hC)

theorem tiny_forward (s : Scales q R ε) (p : Profile ε ν) :
    ∀ᶠ L : ℝ in atTop, ∀ {l k : ℝ}, 0 < l → k ∈ Ioc (0:ℝ) (scaleQ L)⁻¹ →
      Band.sigma ν q (l*k) 0 < l * scaleMu L := by
  obtain ⟨C,hC,hs⟩ := sigma_linear s p
  filter_upwards [eventually_gt_atTop C,scaleQ_large 41] with L hL hQ
  intro l k hl hk
  refine (hs _ (mul_pos hl hk.1)).trans_lt ?_
  rw [mul_assoc]
  refine mul_lt_mul_of_pos_left ((mul_le_mul_of_nonneg_right hk.2
    (zero_le_one.trans hC)).trans_lt ?_) hl
  have hL' := (zero_lt_one.trans_le hC).trans hL
  rw [inv_mul_eq_div,scaleMu,div_lt_iff₀ (scaleQ_pos L), inv_mul_eq_div,
    lt_div_iff₀ (pow_pos hL' 40)]
  rw [show (41:ℕ) = 40+1 by rfl,pow_succ'] at hQ
  exact (mul_lt_mul_of_pos_right hL (pow_pos hL' 40)).trans_le hQ

/-- Account for losses at a junction, both at tiny frequencies and for
the nonzero terminal condition of the principal wave. -/
theorem junction_losses (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {a e t k : ℝ} (w : Schedule a t ((Q ^ 3)⁻¹)) (hk : 0 ≤ k),
      k ≤ 7/2 → e ∈ Icc a t → t - a ≤ Q^2 → (∀ r ∈ Icc a t, w.lam r + w.shear r ≤ Q^n) →
      ∃ N, (w.evolution s p hk).Bounds N ∧
        let B := startFactor ((Q ^ 3)⁻¹ / 2) N
        let R := Real.sqrt (factor ((Q ^ 3)⁻¹ / 2) N)
        B * (e - a) ≤ Q ^ (30*n+200) ∧ B + R * (B + 1) ≤ Q ^ (30*n+200) := by
  obtain ⟨M,hM,hu⟩ := uniform_bounds s p
  filter_upwards [scaleQ_tendsto.eventually_ge_atTop 6,scaleQ_tendsto.eventually_ge_atTop M]
    with L hQ hm
  intro Q a e t k w hk hcut he hlen hw
  have hQ₀ : 0 < Q := scaleQ_pos L
  have hδ : 0 < (Q ^ 3)⁻¹ := by positivity
  have hB := hu w hk hδ (4 * Q ^ n) (Q ^ n) (by positivity) (by positivity)
    (fun r hr => by
      rw [mul_comm (4:ℝ)]
      exact mul_le_mul ((le_add_of_nonneg_right (w.shear_nonneg _ hr)).trans (hw _ hr))
        (hcut.trans (by norm_num)) hk (by positivity))
    (fun r hr => (le_add_of_nonneg_left (w.lam_nonneg _ hr)).trans (hw _ hr))
  refine ⟨_,hB,?_⟩
  intro B R
  have hb : 0 ≤ B := startFactor_nonneg hB.pos _
  have hr : 0 ≤ R := Real.sqrt_nonneg _
  have hone : (1:ℝ) ∈ Icc 0 Q := ⟨zero_le_one,hM.trans hm⟩
  have hzero : (0:ℝ) ∈ Icc 0 Q := ⟨le_rfl,hQ₀.le⟩
  have hp := transfer_power hQ ⟨zero_le_one.trans hM,hm⟩ hzero hone hone he hlen n
  rw [transfer,joiningLoss] at hp
  simp only [mul_one,zero_mul,mul_zero,add_zero] at hp
  change B * (2 + (e - a)) + R * (B * (2 + (e - a)) + 2) ≤ Q ^ (30*n+200) at hp
  have h₀ := mul_nonneg hb (sub_nonneg.mpr he.1)
  have h₁ : B ≤ B * (2 + (e - a)) := by linarith only [h₀,hb]
  have h₂ : 0 ≤ R * (B * (2 + (e - a)) + 2) := by
    have := sub_nonneg.mpr he.1
    positivity
  constructor
  · exact le_trans (by linarith only [h₂,hb]) hp
  · exact (add_le_add h₁ (mul_le_mul_of_nonneg_left
      (add_le_add h₁ (by norm_num : (1:ℝ) ≤ 2)) hr)).trans hp

variable {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}
variable {F : ℝ → Graph ν}

theorem Window.forward_early (s : Scales q R ε) (p : Profile ε ν)
    (v : Window ν q R L μ l k η r₀ e w P Y)
    (hB : (w.evolution s p v.freq.1.le).Bounds N)
    (hw : Band.sigma ν q (l*k) 0 < l*μ) (hF : IntervalIntegrable F volume a t)
    (hI : ∀ᵐ r, r ∈ Icc a e → ‖F r‖ ≤ I) {r : ℝ} (hr : r ∈ Icc a e) :
    ‖v.path s p hF r‖ ≤ startFactor (δ/2) N * ((e - a) * I) := by
  have he := v.join
  let S := w.evolution s p v.freq.1.le
  have hi := hF.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc he))
  have hzero := (v.choice.zero s p (mul_pos (v.tuned.pos s p) v.freq.1) hw).2
  have ht : S.NonnegOnPlane e Y := by
    rw [hzero]
    exact w.mean_plane s p _ he
  have hx : v.path s p hF r = (S.restrict le_rfl he.2).selected Y 0 hi r := by
    rw [Window.path,ite_eq_right hw.not_ge]
    exact S.pathTo_selected hF he Y 0 hi hr
  rw [hx]
  have h := Evolution.selected_bound (hB.restrict le_rfl he.2) v.choice.nonzero ht 0 hi hr
  rw [dataSize,abs_zero,zero_div,zero_add] at h
  exact h.trans (mul_le_mul_of_nonneg_left (early_mass he.1 hi hI)
    (startFactor_nonneg hB.pos N))

/-- The energy-space estimate behind `ev:tiny`, on the full early interval
and with no estimate at all on the late source. -/
theorem tiny_large (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {a e t l k r₀ I : ℝ} {w : Schedule a t ((Q ^ 3)⁻¹)}
        {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν} {F : ℝ → Graph ν}
        (v : Window ν q R L (scaleMu L) l k (Real.sqrt Q)⁻¹ r₀ e w P Y),
        k ≤ Q⁻¹ → t - a ≤ Q ^ 2 → (∀ r ∈ Icc a t, w.lam r + w.shear r ≤ Q ^ n) →
        ∀ hF : IntervalIntegrable F volume a t, 0 ≤ I →
          (∀ᵐ r, r ∈ Icc a e → ‖F r‖ ≤ k * I) →
          ∀ r ∈ Icc a e, ‖v.path s p hF r‖ ≤ Q ^ (30*n+200) * k * I := by
  filter_upwards [tiny_forward s p,junction_losses s p n] with L hσ hB
  intro Q a e t l k r₀ I w P Y F v hsmall hlen hw hF hi hI r hr
  obtain ⟨N,hN,hJ,_⟩ := hB w v.freq.1.le v.freq.2 v.join hlen hw
  have h := v.forward_early s p hN (hσ (v.tuned.pos s p) ⟨v.freq.1,hsmall⟩) hF hI hr
  rw [← mul_assoc,← mul_assoc] at h
  exact h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hJ v.freq.1.le) hi)

end GsqgSingular.Hyperplane
