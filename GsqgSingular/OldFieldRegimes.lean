/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldSobolev
public import GsqgSingular.StretchClock

@[expose] public section

/-!
# The moving row in physical time

The order of the two time cuts is proved from the clock. The earlier
piece is controlled by the Sobolev norm of the transported difference.
Between the cuts we use the small graph, and on the terminal interval
we use the packet error at its instantaneous phase.
-/

noncomputable section
open Real Set Filter
namespace GsqgSingular.OldField
open GraphLevel StripTimes Scales
open GraphKernel (firstWave)
open TimeChange (clock physical freq)
open StretchClock (entry Ready)

variable {α e A B c G : ℝ} {φ : ℝ → ℝ}

theorem regimes (ha : 1 < α) (hu : α < 2) (hA : 0 ≤ A)
    (hB : B = 10*(A+100)) (hc : 0 < c) (hG : 0 < G) (hp : Band.Bump e φ) (D : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let l := L b (i+1)
      let q₀ := Q b (i+1)
      ∀ {t₀ T τ S H C d κ f : ℝ} {ν g B₀ B₁ η : ℝ → ℝ} {u : ℝ → ℂ}
        {W F : Path} {Z Z₀ : Event → ℝ},
        let a := entry 0 T τ ν
        let s := clock T ν
        let lam := TimeChange.freq κ T g ∘ physical t₀ T ν
        let I := TimeChange.span t₀ T ν
        let r := fun v => Stretch.wave l⁻¹ f v
        S ≤ T → 1/2 ≤ d → Ready t₀ T τ H ν →
        TimeChange.Late t₀ T α C (L b i) q₀ τ κ g B₀ B₁ ν →
        EarlyProfile.Admissible S W →
        Admissible e (Icc 0 t₀) (signedDensity φ) Z₀ →
        (∀ t ∈ Icc 0 (min t₀ S),
          (∀ x, ∀ y ∈ bands e, |Z₀ ((t,x),y)| ≤ epsilon (L b i)^2) ∧
          EqOn (F t) (slice (GraphLevel.W (signedDensity φ) η Z₀) t) (GlobalEnergy.box d) ∧
          EarlyProfile.Margins (W t) ∧ ContDiff ℝ 2 (W t - F t) ∧
          HasCompactSupport (W t - F t) ∧
          EarlyEnergy.sobolev 2 (W t - F t) ≤ exp (-(c/2)*l)) →
        Admissible e I (signedDensity φ) Z →
        (∀ t ∈ Icc t₀ S, EqOn (W t)
          (slice (GraphLevel.W (signedDensity φ) lam Z) (s t)) (GlobalEnergy.box d)) →
        (∀ v ∈ Icc (s t₀) (-τ), ∀ X : ℝ, |X| ≤ d → ∀ y ∈ bands e,
          |Z ((v,lam v*X),y)| ≤ epsilon (L b i)^2 + exp (-(c/2)*l)) →
        (∀ v ∈ Icc (-τ) 0, ∀ X : ℝ, |X| ≤ d → ∀ y ∈ bands e,
          |Z ((v,lam v*X),y) - r v*firstWave u (lam v*X,y)| ≤
            packetCost α A B c G D (L b i) (r v)) →
        (∀ t ∈ Icc 0 S, Measurable (W t) ∧ ∀ x, W t x ∈ Icc 0 1) ∧
        (∀ t ∈ Ioo 0 (min a S), ∃ E ∈ Icc 0 ((q₀⁻¹)^510),
          Tested e φ u κ 0 E (W t) d) ∧
        (∀ t ∈ Icc a S, ∃ ξ E, 0 ≤ E ∧ E ≤ (l⁻¹)^40*r (s t)+(q₀⁻¹)^510 ∧
          |ξ-κ| ≤ 1*(l⁻¹)^30 ∧ Tested e φ u ξ (r (s t)) E (W t) d) := by
  filter_upwards [eventually_transport hp hc,eventually_before hp hc,
    terminal_input ha hu hA hB hc hG D] with b h₀ h₁ h₂
  intro i l q₀ t₀ T τ S H C d κ f ν g B₀ B₁ η u W F Z Z₀ a s lam I r hT hd
    hR hL hW hZ₀ hP hZ hQ hBf hLt
  have he : a = entry t₀ T τ ν := by
    have hh := hR.ext.left hR.entry_mem
    rw [hR.at_entry] at hh
    exact hh
  have hmem {t} (ht : t ∈ Icc t₀ S) : s t ∈ I := by
    unfold I
    rw [← hL.rescale.onto]
    exact ⟨t,Icc_subset_Icc_right hT ht,rfl⟩
  refine ⟨fun t ht => transport_input hW ht,?_,?_⟩
  · intro t ht
    have ht' := lt_min_iff.mp ht.2
    rcases le_total t t₀ with ht₀|ht₀
    · obtain ⟨hz,heq,hm,hr,hC,hN⟩ := hP t ⟨ht.1.le,le_min ht₀ ht'.2.le⟩
      exact h₀ i hZ₀ ⟨ht.1.le,ht₀⟩ hz heq hm hr hC hN
    have hh : t ∈ Icc t₀ S := ⟨ht₀,ht'.2.le⟩
    have hs : s t ∈ Icc (s t₀) (-τ) :=
      ⟨(hmem hh).1,hR.before ⟨ht.1.le,ht'.1.le.trans_eq he⟩⟩
    exact h₁ i hZ (hmem hh) hd (hQ t hh) (hBf _ hs)
  intro t ht
  have ht' : t ∈ Icc (entry t₀ T τ ν) T := ⟨he.ge.trans ht.1,ht.2.trans hT⟩
  have hh : t ∈ Icc t₀ S := ⟨hR.entry_old.1.trans ht'.1,ht.2⟩
  have hs := (hR.after ht').1
  have hs' : s t ∈ Icc (-2*τ) 0 := ⟨by linarith only [hs.1,hR.inv.origin],hs.2⟩
  have hr : 0 ≤ r (s t) := by unfold r Stretch.wave; positivity
  exact h₂ i hZ (hmem hh) hs' hL.coefficients hr (hQ t hh) (hLt _ hs)

end GsqgSingular.OldField
end
