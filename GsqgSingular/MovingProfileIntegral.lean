/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileClock
public import GsqgSingular.MovingProfileDrift
public import GsqgSingular.MovingProfileTaylor

@[expose] public section

/-!
# The integrated vertical drift

The bound is uniform over the true supremum on the noncompact
central slab. The early profile only needs to have bounded amplitude,
and the late graph only needs an amplitude bound.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV OldField StripTimes TimeChange
open GraphLevel (signedDensity Admissible scalarPath Event)

variable {α e D lo : ℝ} {φ : ℝ → ℝ}

theorem drift_budget (ha : 1 < α) (hu : α < 2)
    (hp : Band.Bump e φ) (he : e ≤ 1/10) (hl : 0 < lo) (hD : 0 ≤ D) :
    ∀ᶠ l : ℝ in atTop, ∀ {a T d f : ℝ} {v : ℝ → ℝ} {W : ℝ → Field},
      small ≤ d → lo ≤ f → a ∈ Icc 0 T → Change 0 T v → ContinuousOn v (Icc 0 T) →
      (∫ t in (0:ℝ)..a, v t) ≤ q l ^ (-1000:ℝ) → |clock T v a| ≤ (q l)^2 →
      (∀ t ∈ Icc 0 T, Uniform 1 (W t)) → (∀ t ∈ Icc 0 T, Core (W t)) →
      (Continuous fun z : Icc (0:ℝ) T × Point => W z.1.val z.2) →
      (∀ t ∈ Icc a T, ∀ z, |W t z - strip φ z| ≤
        D * (epsilon l ^ 2 + amplitude l f (clock T v t))) →
      IntervalIntegrable (drift α d v W) volume 0 T ∧
      (∫ t in (0:ℝ)..T, drift α d v W t) ≤ nextScale l ^ (-37:ℝ) := by
  obtain ⟨C,hC,h⟩ := drift_bound ha hu
  let G := C*(2+D)
  have hG : 0 < G := by unfold G; positivity
  filter_upwards [eventually_gt_atTop 0,total_budget hl hG] with l h₀ hbudget
  intro a T d f v W hd hf ht hc hv h₁ h₂ hw hk hW heq
  have hi := drift_integrable ha hu hd hc.start hp he hw hk hW hv
  have hr : Icc a T ⊆ Icc 0 T := Icc_subset_Icc ht.1 le_rfl
  have hc' := TimeChange.change ht hv (fun t h => hc.pos t (hr h))
  refine ⟨hi,hbudget hf ht hc' hv hi h₁ h₂ ?_ ?_⟩
  · intro t hT
    have hx : t ∈ Icc 0 T := ⟨hT.1,hT.2.trans ht.2⟩
    have hp' := hc.pos t hx
    have hh := h (v := v) hd hp he (hw t hx) (hk t hx) zero_le_two (scalar_coarse hp he (hw t hx))
    refine hh.2.2.trans ?_
    rw [abs_of_pos hp']
    unfold G
    linarith only [show 0 ≤ C*D*v t by positivity]
  · intro t hT
    have hx := hr hT
    have hp' := hc.pos t hx
    have hn := amplitude_pos h₀ f (clock T v t)
    have hh := h (v := v) hd hp he (hw t hx) (hk t hx)
      (mul_nonneg hD (add_nonneg (sq_nonneg _) hn.le)) (heq t hT)
    refine hh.2.2.trans ?_
    rw [abs_of_pos hp']
    unfold G
    linarith only [show 0 ≤ C*epsilon l^2*v t by positivity,
      show 0 ≤ C*amplitude l f (clock T v t)*v t by positivity]

theorem graph_drift (ha : 1 < α) (hu : α < 2)
    (hp : Band.Bump e φ) (he : e ≤ 1/10) (hl : 0 < lo) (hD : 0 ≤ D) :
    ∀ᶠ l : ℝ in atTop, ∀ {a T d f : ℝ} {v lam : ℝ → ℝ} {W : ℝ → Field}
      {Z : Event → ℝ},
      small ≤ d → lo ≤ f → a ∈ Icc 0 T → Change 0 T v → ContinuousOn v (Icc 0 T) →
      (∫ t in (0:ℝ)..a, v t) ≤ q l ^ (-1000:ℝ) → |clock T v a| ≤ (q l)^2 →
      (∀ t ∈ Icc 0 T, Uniform 1 (W t)) → (∀ t ∈ Icc 0 T, Core (W t)) →
      (Continuous fun z : Icc (0:ℝ) T × Point => W z.1.val z.2) →
      Admissible e (Icc a T) (signedDensity φ) Z →
      EqOn W (scalarPath (signedDensity φ) lam Z) (Icc a T) →
      (∀ t ∈ Icc a T, ∀ X, size e lam Z t X
        (D * (epsilon l ^ 2 + amplitude l f (clock T v t)))) →
      IntervalIntegrable (drift α d v W) volume 0 T ∧
      (∫ t in (0:ℝ)..T, drift α d v W t) ≤ nextScale l ^ (-37:ℝ) := by
  obtain ⟨B,hB,hb,_⟩ := FirstProfile.density_bounds hp
  filter_upwards [eventually_gt_atTop 0,
    drift_budget ha hu hp he hl (by positivity : 0 ≤ 2*B*D)] with l h₀ h
  intro a T d f v lam W Z hd hf ht hc hv h₁ h₂ hw hk hW A heq hz
  refine h hd hf ht hc hv h₁ h₂ hw hk hW ?_
  intro t hT z
  have hn := amplitude_pos h₀ f (clock T v t)
  rw [heq hT,mul_assoc (2*B) D]
  exact scalar_small hp A hT hb (mul_nonneg hD (add_nonneg (sq_nonneg _) hn.le))
    (hz t hT z.1)

end GsqgSingular.MovingProfile
end
