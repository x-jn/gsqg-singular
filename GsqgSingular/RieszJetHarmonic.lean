/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszHarmonic
public import GsqgSingular.RieszJetInverse

@[expose] public section

/-!
# The harmonic estimates in the weighted and vertical norms

The same pair of strips and the same rate are used at every order.
All constants and the length threshold are chosen before the frequency.
-/

noncomputable section
open Set MeasureTheory Real Filter
namespace GsqgSingular.Riesz
open Band (Bump Scales density kc shiftCost shiftCost_nonneg)
open Hyperplane (resolventWeight)

variable {α L δ R ε a k μ t j ζ C : ℝ} {φ : ℝ → ℝ} {ν : Measure ℝ} {m n : ℕ}

def JetHarmonics (ε : ℝ) (φ : ℝ → ℝ) (α L k μ : ℝ) (m : ℕ) (C : ℝ) : Prop :=
  ∀ j : ℤ, ∀ ζ : ℝ, ζ ≠ 0 → (|(j:ℝ)| = 1 ∧ 2*(k*μ) ≤ |ζ|) ∨ 2 ≤ |(j:ℝ)| →
    JetInverse ε φ α L (k*j) ζ m (C * shiftCost j |ζ|)

def WaveBounds (ε : ℝ) (φ : ℝ → ℝ) (α L k μ C : ℝ) (D : ℕ → ℝ) : Prop :=
  SignedHarmonics (density φ) α L k μ C ∧ ∀ m, JetHarmonics ε φ α L k μ m (D m)

def WaveConstants (ε : ℝ) (φ : ℝ → ℝ) (α R C : ℝ) (D : ℕ → ℝ) : Prop :=
  0 < C ∧ (∀ m, 0 < D m) ∧
  ∀ m, ∀ L, RegularLength φ α R ε L → ∀ δ > 0, δ*L = 2*π →
  ∀ n : ℤ, n ≠ 0 → ∀ ζ : ℝ, ζ ≠ 0 → ∀ K : ℝ, 0 ≤ K →
    WeightedInverse (density φ) α L (δ*n) ζ K →
      JetInverse ε φ α L (δ*n) ζ m (D m * (K + (|ζ|+|δ*n|)⁻¹))

theorem WaveConstants.lift {D : ℕ → ℝ} (h : WaveConstants ε φ α R C D)
    (hL : RegularLength φ α R ε L) (hδ : 0 < δ) (hper : δ*L = 2*π)
    (hn : 0 < n) (hk : δ*n = k) (ha : 0 < a) (ha' : a ≤ 1) (hl : a ≤ k)
    (hμ : 0 < μ) (hh : SignedHarmonics (density φ) α L k μ C) :
    WaveBounds ε φ α L k μ C (fun m => D m*(C+a⁻¹)) := by
  refine ⟨hh,fun m j ζ hζ hj => ?_⟩
  have hj' : 0 < |(j:ℝ)| := by rcases hj with hj|hj <;> linarith
  have hne : j*(n:ℤ) ≠ 0 :=
    mul_ne_zero (Int.cast_ne_zero.mp (abs_pos.mp hj')) (by positivity)
  have he : δ*(((j*(n:ℤ)):ℤ):ℝ) = k*j := by
    rw [Int.cast_mul,Int.cast_natCast,mul_comm (j:ℝ),← mul_assoc,hk]
  have hi := h.2.2 m L hL δ hδ hper _ hne ζ hζ (C * shiftCost j |ζ|)
    (mul_nonneg h.1.le (shiftCost_nonneg _ (abs_nonneg _)))
  rw [he] at hi
  apply (hi (hh j ζ hj)).weaken
  rw [mul_assoc,add_mul]
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Band.localCost_le ha ha' hl hμ (abs_nonneg ζ) hj)) (h.2.1 m).le

theorem harmonic_jets (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let a := 3/4*kc (density φ) (α-1) 0
    ∃ (C : ℝ) (D : ℕ → ℝ), 0 < C ∧ (∀ m, 0 < D m) ∧
      ∀ᶠ n : ℕ in atTop, ∀ k ∈ Icc a R, ∀ μ ∈ Ioc (0:ℝ) 1,
      AtRate (density φ) (periodicWeak (density φ) α (movingLength n k) k) μ →
        WaveBounds ε φ α (movingLength n k) k μ C D := by
  intro a
  have hb := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  have h₀ : 0 < a := by unfold a; positivity
  let b := min 1 a
  have h₁ : 0 < b := lt_min zero_lt_one h₀
  obtain ⟨C,hC,h⟩ := harmonic_resolvent ha hu s p
  choose D hD hd using jet_inverse_of_weighted s p
  have hw : WaveConstants ε φ α R C D := ⟨hC,hD,hd⟩
  refine ⟨C,fun m => D m*(C+b⁻¹),hC,fun m => mul_pos (hD m) (by positivity),?_⟩
  filter_upwards [h,on_moving_period s.Rpos (regularLength_eventually s p),
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*R))]
    with n hn hL hn'
  intro k hk μ hμ hat
  have hk' : k ∈ Ioc 0 R := ⟨h₀.trans_le hk.1,hk.2⟩
  obtain ⟨hn₀,hδ,_,_,hper,he⟩ := movingLength_facts hk'.1 (by linarith [hk.2] : 5*k < n)
  rw [Int.cast_natCast] at he
  exact hw.lift (hL k hk') hδ hper hn₀ he h₁ (min_le_left _ _)
    ((min_le_right _ _).trans hk.1) hμ.1 (hn k hk μ hμ hat)

def seriesPrice (a R : ℝ) := max 1 ((1+R)/a^2)

theorem shift_to_series (ha : 0 < a) (hk : k ∈ Icc a R) (hμ : μ ∈ Ioc (0:ℝ) 1)
    (ht : 1 ≤ t) (j : ℝ) :
    shiftCost j (t*(k*μ)) ≤ seriesPrice a R * resolventWeight k μ t j := by
  have hp := ha.trans_le hk.1
  have hm := hμ.1
  have ht' := zero_lt_one.trans_le ht
  rw [shiftCost,resolventWeight]
  split
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
    rw [← div_eq_mul_inv,div_div,div_le_div_iff₀ (by positivity) (by positivity)]
    have h₁ := (mul_le_of_le_one_right hp.le hμ.2).trans hk.2
    have h₂ : 1+t*(k*μ) ≤ t*(1+R) := by linarith only [ht,mul_le_mul_of_nonneg_left h₁ ht'.le]
    have h₃ := pow_le_pow_left₀ ha.le hk.1 2
    linarith only [mul_le_mul_of_nonneg_right (mul_le_mul h₂ h₃ (by positivity)
      (by have := hp.trans_le hk.2; positivity)) (show 0 ≤ t*μ^2 by positivity)]
  exact le_mul_of_one_le_left (by positivity) (le_max_left _ _)

theorem WaveBounds.series {D : ℕ → ℝ} (h : WaveBounds ε φ α L k μ C D)
    (hC : 0 < C) (hD : ∀ m, 0 < D m) (ha : 0 < a)
    (hk : k ∈ Icc a R) (hμ : μ ∈ Ioc (0:ℝ) 1) (j : ℤ)
    (hj : (|(j:ℝ)| = 1 ∧ 2 ≤ t) ∨ (2 ≤ |(j:ℝ)| ∧ 1 ≤ t)) :
    let ζ := t*(k*μ)
    let W := seriesPrice a R * resolventWeight k μ t j
    WeightedInverse (density φ) α L (k*j) ζ (C*W) ∧
      ∀ m, JetInverse ε φ α L (k*j) ζ m (D m*W) := by
  intro ζ W
  have ht : 1 ≤ t := by rcases hj with hj|hj <;> linarith
  have hp := ha.trans_le hk.1
  have hm := hμ.1
  have ht' := zero_lt_one.trans_le ht
  have hz : 0 < ζ := by unfold ζ; positivity
  have hh : (|(j:ℝ)| = 1 ∧ 2*(k*μ) ≤ |ζ|) ∨ 2 ≤ |(j:ℝ)| := by
    rw [abs_of_pos hz]
    rcases hj with ⟨he,hs⟩|hj
    · exact Or.inl ⟨he,mul_le_mul_of_nonneg_right hs (by positivity)⟩
    exact Or.inr hj.1
  have hw : shiftCost j |ζ| ≤ W := by
    rw [abs_of_pos hz]
    exact shift_to_series ha hk hμ ht _
  exact ⟨(h.1 j ζ hh).weaken (mul_le_mul_of_nonneg_left hw hC.le),
    fun m => (h.2 m j ζ hz.ne' hh).weaken (mul_le_mul_of_nonneg_left hw (hD m).le)⟩

end GsqgSingular.Riesz
