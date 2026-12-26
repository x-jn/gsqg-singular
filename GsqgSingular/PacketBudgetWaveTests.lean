/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetTrackedWitness

@[expose] public section

/-!
# Testing any carrier obeying the fixed coefficient prices

The choice of the carrier does not depend on the jet order in this
estimate. The threshold is allowed to depend on that order.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open StripTimes Filter
open PV.Convolution (taper taper_smooth)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {α ε R H C E c : ℝ} {φ : ℝ → ℝ} {p m : ℕ} {D : coefficientData}

universe u

theorem wave_tests (s : Band.Scales (α-1) R ε) (hφ : Band.Bump ε φ)
    (hp : 1 ≤ p) (hm : 0 < m) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : 0 < c) (hE : 0 < E)
    (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z)
    (V c₀ ρ B : ℝ) (C₂ C₁ CQ : ℕ → ℕ → ℝ) :
    ∀ᶠ l : ℝ in atTop, ∀ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
      Carrier.WaveAt α ε R ρ B (nextScale l) V c₀ φ hφ p D C₂ C₁ CQ ω f Z →
      EveryClock l α ε H C E c ω m p φ Z ∧ TrackedAt.{u} l α ε H C E c ω m p φ taper Z := by
  let := hφ.probability
  have hu := Band.kc_lt s hφ.profile le_rfl
  have ht := prescribed_tracked.{u} s hφ hp hm hH hC hc hE hD
  filter_upwards [prescribed_commutator s hφ hm hH hC hc hE hD,
    prescribed_trailing hp s hφ hm hH hC hc hE hD,ht] with l hcut htail htrack ω f Z hsol
  obtain ⟨H₀,_,_,hfreq,_,_,_,_,_,hZ,hsize,_,hband,hreal,_⟩ := hsol
  have hz (j) : Z j 0 = 0 := by
    by_contra hn
    exact (hband j 0 hn).2.2.1 rfl
  have ht₃ : ∀ s, taper s ≠ 0 → |s| ≤ 1 :=
    fun _ hn => le_of_not_gt fun hy => hn (taper_window.zero _ hy.le)
  constructor
  · intro P lam B h hf hr hg
    subst ω
    exact ⟨hcut P lam B h (hfreq.upper.trans hu.le) hr hg Z H₀ hZ.regular hz hreal hsize
        taper taper_smooth.continuous.measurable taper_window.bound taper_window.one ht₃,
      htail P lam B h (hfreq.upper.trans hu.le) hr hg Z H₀ hZ.regular hz hreal hsize
        taper taper_smooth.continuous.measurable taper_window.bound taper_window.one ht₃⟩
  intro F _ a P lam B
  exact htrack ω Z (hfreq.upper.trans hu.le) H₀ hZ.regular hz hreal hsize
    taper taper_window a P lam B

end GsqgSingular.PacketBudget
