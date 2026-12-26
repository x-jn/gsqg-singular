/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldSlices
public import GsqgSingular.StretchClock

@[expose] public section

/-!
# Testing the measured moving profile without moving the phase

This is a physical-time entrance compatible with the matrix estimate.
It only uses the scalar error before the last window and the displacement
error of the packet on that window. Comparison takes place inside the
scalar cutoff. The two radii are kept distinct.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.OldField
open Scales StripTimes PacketBudget GraphLevel
open TimeChange (freq clock physical)
open StretchClock (entry Ready)
open Causal.Observed (comparison cutoff)

variable {α e E D : ℝ} {φ : ℝ → ℝ}

theorem measured_costs (ha : 1 < α) (hu : α < 2) (hD : 0 ≤ D) (E : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let d := comparison α b i
      let l := L b (i+1)
      let q₀ := Q b (i+1)
      d ≤ Causal.Observed.cutoff α b i ∧ E*epsilon (L b i)^2 ≤ (q₀⁻¹)^510 ∧
      q₀ ^ (-(1/2):ℝ) ≤ (l⁻¹)^30 ∧
      ∀ r : ℝ, 0 ≤ r → D * (nextScale (L b i)^(-75:ℝ)*r + epsilon (L b i)^2) ≤
        (l⁻¹)^40*r + (q₀⁻¹)^510 := by
  let G := 1+D+|E|
  have hG : 0 < G := by unfold G; positivity
  have h₁ := neg_power_small zero_lt_one zero_lt_one (by norm_num : (0:ℝ) < 1/2) 30
  filter_upwards [eventually_profile_length ha hu,eventually_all_L (epsilon_cost hG 510),
    eventually_all_L h₁,eventually_all_L (eventually_ge_atTop G)] with b hC hε hQ hL
  intro i d l q₀
  have hq := hQ i
  rw [one_mul,one_mul,q_scales,next_scales,show (-30:ℝ) = -((30:ℕ):ℝ) by norm_num,
    negative_nat (L_pos _ _).le] at hq
  have he := hε i
  rw [q_scales] at he
  have hd : d^2 = Causal.Observed.cutoff α b i := Real.sq_sqrt (Causal.Observed.cutoff_pos _ _ _).le
  have hd' : 4 ≤ d := hC i
  have hDg : D ≤ G := by unfold G; linarith only [abs_nonneg E]
  have hEg : E ≤ G := by unfold G; linarith only [hD,le_abs_self E]
  have hG₁ : 1 ≤ G := by unfold G; linarith only [hD,abs_nonneg E]
  have hl : 1 ≤ l := hG₁.trans (hL _)
  refine ⟨le_trans (by nlinarith only [hd'] : d ≤ d^2) hd.le,
    (mul_le_mul_of_nonneg_right hEg (sq_nonneg _)).trans he,hq,?_⟩
  intro r hr
  rw [mul_add,← mul_assoc,next_scales]
  refine add_le_add (mul_le_mul_of_nonneg_right ?_ hr)
    ((mul_le_mul_of_nonneg_right hDg (sq_nonneg _)).trans he)
  have hl' := zero_lt_one.trans_le hl
  calc
    D * l ^ (-75:ℝ) ≤ l * l ^ (-75:ℝ) :=
      mul_le_mul_of_nonneg_right (hDg.trans (hL _)) (Real.rpow_nonneg hl'.le _)
    _ = l ^ (-74:ℝ) := by
      rw [show (-74:ℝ) = 1+(-75) by norm_num,rpow_add hl',rpow_one]
    _ ≤ l ^ (-((40:ℕ):ℝ)) := rpow_le_rpow_of_exponent_le hl (by norm_num)
    _ = (l⁻¹)^40 := negative_nat hl'.le _

theorem measured (ha : 1 < α) (hu : α < 2) (hD : 0 ≤ D) (E : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let l := L b (i+1)
      let q₀ := Q b (i+1)
      let d := comparison α b i
      ∀ {t₀ T τ S H C κ f V e : ℝ} {ν g B₀ B₁ φ : ℝ → ℝ} {u : ℝ → ℂ}
        {W : Path} {Z : Event → ℝ},
        let a := entry 0 T τ ν
        let s := clock T ν
        let lam := TimeChange.freq κ T g
        let r := fun v => Stretch.wave l⁻¹ f v
        S ≤ T → Ready t₀ T τ H ν →
        TimeChange.Late t₀ T α C (L b i) q₀ τ κ g B₀ B₁ ν V →
        EarlyProfile.Admissible T W →
        (∀ t ∈ Icc 0 T, ∀ z : Point, |z.2| ≤ 3/4 → W t z = 1) →
        Admissible e (Icc t₀ T) (signedDensity φ) Z →
        EqOn W (slice (GraphLevel.W (signedDensity φ) lam Z)) (Icc t₀ T) →
        (∀ t ∈ Icc 0 T, s t ≤ -τ →
          ∀ z : Point, |z.1| ≤ radius α 20 (L b i) → |W t z-strip φ z| ≤ E*epsilon (L b i)^2) →
        (∀ t ∈ Icc t₀ T, s t ∈ Icc (-τ) 0 → ∀ X : ℝ, |X| ≤ radius α 20 (L b i) →
          ∀ y ∈ bands e, |Z ((t,lam t*X),y) - r (s t)*GraphKernel.firstWave u (lam t*X,y)| ≤
            D*(nextScale (L b i)^(-75:ℝ)*r (s t)+epsilon (L b i)^2)) →
        (∀ t ∈ Icc 0 S, Measurable (W t) ∧ ∀ x, W t x ∈ Icc 0 1) ∧
        (∀ t ∈ Ioo 0 (min a S), ∃ E ∈ Icc 0 ((q₀⁻¹)^510), Tested e φ u κ 0 E (W t) d) ∧
        (∀ t ∈ Icc a S, ∃ ξ E, 0 ≤ E ∧ E ≤ (l⁻¹)^40*r (s t)+(q₀⁻¹)^510 ∧
          |ξ-κ| ≤ 1*(l⁻¹)^30 ∧ Tested e φ u ξ (r (s t)) E (W t) d) := by
  filter_upwards [measured_costs ha hu hD E] with b h
  intro i l q₀ d t₀ T τ S H C κ f V e ν g B₀ B₁ φ u W Z a s lam r hS hR hL hW
    hcore hZ heq hpre hpost
  obtain ⟨hd,he,hfreq,hcost⟩ := h i
  have ha' : a = entry t₀ T τ ν := by
    have hh := hR.ext.left hR.entry_mem
    rw [hR.at_entry] at hh
    exact hh
  refine ⟨fun t ht => transport_input hW (Icc_subset_Icc_right hS ht),?_,?_⟩
  · intro t ht
    obtain ⟨ht₁,ht₂⟩ := lt_min_iff.mp ht.2
    have hT : t ∈ Icc 0 T := ⟨ht.1.le,ht₂.le.trans hS⟩
    have hs := hR.before (show t ∈ Icc 0 (entry t₀ T τ ν) from ⟨ht.1.le,ht₁.le.trans_eq ha'⟩)
    refine ⟨_,⟨by positivity,le_rfl⟩,Or.inl ⟨rfl,fun z _ hz => hcore t hT z (by linarith),?_⟩⟩
    intro z hz
    exact (hpre t hT hs z ((abs_le.mpr ⟨hz.1.1,hz.2.1⟩).trans hd)).trans he
  intro t ht
  have ht' : t ∈ Icc (entry t₀ T τ ν) T := ⟨ha'.ge.trans ht.1,ht.2.trans hS⟩
  have hh : t ∈ Icc t₀ T := ⟨hR.entry_old.1.trans ht'.1,ht'.2⟩
  have hs := (hR.after ht').1
  have hs' : s t ∈ Icc (-2*τ) 0 := ⟨by linarith only [hs.1,hR.inv.origin],hs.2⟩
  have hr : 0 ≤ r (s t) := by unfold r Stretch.wave; positivity
  have hp : 0 ≤ (l⁻¹)^40*r (s t)+(q₀⁻¹)^510 := by positivity
  refine late_input (lam := lam) hZ hh (fun _ _ => congrFun (heq hh) _) hp le_rfl ?_ ?_
  · rw [one_mul]
    exact (physical_frequency hL hh hs').trans hfreq
  exact fun X hX y hy => (hpost t hh hs X (hX.trans hd) y hy).trans (hcost _ hr)

end GsqgSingular.OldField
end
