/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileMargins

@[expose] public section

/-!
# Uniform entry bounds for the moving wave

Both the positive floor and the finite ceiling are fixed independently
of the geometric cutoff, a particular trial and the selected mode.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open MovingFrame Stretch OldField StripTimes PacketBudget
open GraphLevel (signedDensity Admissible scalarPath Event)
open FirstProfile (waveFloor waveCap waveFloor_pos waveCap_pos)

variable {α R e B D C G E l t r f μ lo hi κ c : ℝ} {φ : ℝ → ℝ}

def Bounds (c C L r : ℝ) (A : Mat) : Prop :=
  (c ≤ (entries A).b ∧ (entries A).b ≤ C) ∧
  |(entries A).a| ≤ C*r+(L⁻¹)^400 ∧
  (c*r-(L⁻¹)^400 ≤ (entries A).c ∧ (entries A).c ≤ C*r+(L⁻¹)^400)

theorem Bounds.mono {c' C' L : ℝ} {A : Mat}
    (h : Bounds c C L r A) (hc : c' ≤ c) (hC : C ≤ C') (hr : 0 ≤ r) :
    Bounds c' C' L r A :=
  ⟨⟨hc.trans h.1.1,h.1.2.trans hC⟩,
    h.2.1.trans (add_le_add (mul_le_mul_of_nonneg_right hC hr) le_rfl),
    (sub_le_sub (mul_le_mul_of_nonneg_right hc hr) le_rfl).trans h.2.2.1,
    h.2.2.2.trans (add_le_add (mul_le_mul_of_nonneg_right hC hr) le_rfl)⟩

theorem baseSpeed_pos (s : Band.Scales (α-1) R e)
    (hp : Band.Bump e φ) : 0 < baseSpeed α φ := by
  let : IsProbabilityMeasure (Band.density φ) := hp.probability
  exact Band.beta_pos s hp.profile

/-- The compact coefficient is bounded on a frequency interval twice
as large as the eventual admissible frequency range. -/
theorem static_bounds (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ) (hl : 0 < lo)
    (hh : lo ≤ hi) (hκ : 0 < κ) (hb : ∀ y, |signedDensity φ y| ≤ B) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ baseSpeed α φ ∈ Icc c C ∧
      ∀ᶠ l : ℝ in atTop, ∀ {k f μ : ℝ} {u : ℝ → ℂ} {Z : Event → ℝ} {I : Set ℝ},
        k ∈ Icc (lo/2) (2*hi) → Admissible e I (signedDensity φ) Z →
        Band.SmoothWave e φ (α-1) f μ u → (∀ y ∈ Band.I e, κ ≤ (u y).re) →
        compactWave α (radius α 20 l) k (signedDensity φ) u ∈ Icc c C := by
  let c := min (baseSpeed α φ) (2*(lo/2)^2 * waveFloor α (2*hi) κ)
  let C := max (baseSpeed α φ) (4*(2*hi)^2 * waveCap α)
  have hh' := hl.trans_le hh
  have hβ := baseSpeed_pos s hp
  have hF := waveFloor_pos ha hu (show 0 ≤ 2*hi by positivity) hκ
  have h₁ : c ≤ baseSpeed α φ := min_le_left _ _
  have h₂ : baseSpeed α φ ≤ C := le_max_left _ _
  refine ⟨c,C,by unfold c; positivity,h₁.trans h₂,⟨h₁,h₂⟩,?_⟩
  filter_upwards [cutoff_error ha hu B (lt_min hF zero_lt_one)] with l hE
  intro k f μ u Z I hk A h hr
  have hv := compact_bounds ha hu (radius_pos α 20 l) (half_pos hl)
    hk hκ A (GraphLevel.normalized hp s.thin) (GraphLevel.signedDensity_smooth hp) h hr hb hE
  exact ⟨(min_le_right _ _).trans hv.1,hv.2.trans (le_max_right _ _)⟩

set_option maxHeartbeats 650000 in
theorem matrix_late (ha : 1 < α) (hu : α < 2)
    (s : Band.Scales (α-1) R e) (hp : Band.Bump e φ) (hl : 0 < lo)
    (hh : lo ≤ hi) (hκ : 0 < κ) (hD : 0 ≤ D) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ l : ℝ in atTop,
      ∀ {t f μ r : ℝ} {W : Field} {lam : ℝ → ℝ} {u : ℝ → ℂ}
        {Z : Event → ℝ} {I : Set ℝ},
        0 ≤ r → r ≤ start l → Uniform 1 W → Core W →
        Admissible e I (signedDensity φ) Z → t ∈ I → lam t ∈ Icc (lo/2) (2*hi) →
        Band.SmoothWave e φ (α-1) f μ u → (∀ y ∈ Band.I e, κ ≤ (u y).re) →
        W = scalarPath (signedDensity φ) lam Z t →
        localGraph α e l D I lam Z u t r →
        Bounds c C (nextScale l) r (center α (radius α 20 l) W) := by
  obtain ⟨B,hB,hb,hb'⟩ := FirstProfile.density_bounds hp
  obtain ⟨c,C,hc,hC,hβ,h₁⟩ := static_bounds ha hu s hp hl hh hκ hb
  obtain ⟨G,hG,h₂⟩ := late_errors ha hu s hp hB hb hb' hD
  have hC' := hc.trans_le hC
  refine ⟨c/2,max (2*C) G,half_pos hc,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,cutoff_lower ha hu,h₁,matrix_elements ha hu hc hG hC]
    with l hl₀ hd h₁' hm
  intro t f μ r W lam u Z I hr hs hw hz A ht hk H hR heq hloc
  have hL : 0 < nextScale l := Real.rpow_pos_of_pos hl₀ _
  have h₃ := h₁' hk A H hR
  obtain ⟨h₄,h₅⟩ := h₂ hl₀ hd hr hw hz A ht H heq hloc
  have hε : nextScale l ^ (-400:ℝ) = ((nextScale l)⁻¹)^400 := by
    simpa only [Nat.cast_ofNat] using inv_power hL 400
  have hv := hm r _ _ _ _ _ hr hs hβ.1 hβ.2 h₃.1 h₃.2 h₄ h₅
  rw [hε] at hv
  obtain ⟨ha,hb,hc,hd,he⟩ := hv
  exact ⟨⟨ha,hb.trans (le_max_left _ _)⟩,
    hc.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_right _ _) hr) le_rfl),
    hd,he.trans (add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hr) le_rfl)⟩

end GsqgSingular.MovingProfile
end
