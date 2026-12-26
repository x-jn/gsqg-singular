/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetWave

@[expose] public section

/-!
# Uniform control with a separate time supremum in each amplitude and mode

This is stronger than placing a supremum outside the sum of the norms.
Positive amplitudes may approach zero. The parameter set needs only to
be nonempty. No maximizing time or regularity in time is assumed.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Finset Filter Horizontal Horizontal.VerticalJet GraphKernel

variable {p n m a j : ℕ} {α ε ω Ω ρ Q t B L r r₀ : ℝ}
    {φ : ℝ → ℝ} {Z F : Carrier.Coeff} {R : coefficientData}

def remainderEntry (p : ℕ) (ε ρ B r : ℝ) (a m : ℕ) (F : Carrier.Coeff)
    (w : ℕ × ℤ) :=
  let j := w.1+(p+1)
  r^j * ((1+(j:ℝ))*B^j * (spatial ρ a w.2 * Carrier.size ε m (F j w.2)))

theorem remainderEntry_nonneg (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (a m p : ℕ) (w : ℕ × ℤ) :
    0 ≤ remainderEntry p ε ρ B r a m (Carrier.form α ε ω φ p Z) w := by
  simp only [remainderEntry]
  exact mul_nonneg (by positivity) (mul_nonneg (by positivity) (mul_nonneg
    (spatial_nonneg _ _ _) ((H.form_regular (fun i _ l => hZ i l)).size_nonneg H.small H.upper)))

theorem remainderEntry_row (H : Carrier.Region α ε ω φ) (Z : Carrier.Coeff)
    (ρ B r : ℝ) (a m p i : ℕ) :
    let F := Carrier.form α ε ω φ p Z
    let row := fun k : ℤ => remainderEntry p ε ρ B r a m F (i,k)
    Summable row ∧ ∑' k, row k = remainderMass p ε ρ B r a m F i := by
  intro F row
  have hz (k : ℤ) (hk : k ∉ Carrier.shell (i+(p+1))) : row k = 0 := by
    simp only [row,remainderEntry,F,Carrier.form_zero hk,
      Carrier.size_zero H.small H.upper,mul_zero]
  refine ⟨summable_of_ne_finset_zero hz,?_⟩
  rw [tsum_eq_sum hz]
  simp only [row,remainderEntry,remainderMass,weighted,formNorm,mul_sum]

theorem remainderEntry_total (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B) (hr : 0 ≤ r)
    (h : Summable (remainderMass p ε ρ B r a m (Carrier.form α ε ω φ p Z))) :
    let F := Carrier.form α ε ω φ p Z
    let W := remainderEntry p ε ρ B r a m F
    Summable W ∧ ∑' w, W w = ∑' i, remainderMass p ε ρ B r a m F i := by
  intro F W
  have h₀ (i : ℕ) := remainderEntry_row H Z ρ B r a m p i
  have h₁ : Summable W :=
    (summable_prod_of_nonneg (remainderEntry_nonneg H hZ hB hr a m p)).mpr
      ⟨fun i => (h₀ i).1, h.congr fun i => (h₀ i).2.symm⟩
  exact ⟨h₁,h₁.tsum_prod.trans (tsum_congr fun i => (h₀ i).2)⟩

theorem normalized_power (hr : 0 < r) (hu : r ≤ r₀) (hj : 2 ≤ j) {c : ℝ} (hc : 0 ≤ c) :
    r^j * c / (r₀*r) ≤ r₀^j * c / r₀^2 := by
  have h₀ := hr.trans_le hu
  have hs : j = (j-2)+2 := by omega
  rw [hs,pow_add,pow_add]
  calc
    _ = r^(j-2)*c * (r/r₀) := by field_simp
    _ ≤ r^(j-2)*c := mul_le_of_le_one_right (by positivity) ((div_le_one h₀).mpr hu)
    _ ≤ r₀^(j-2)*c := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hr.le hu _) hc
    _ = _ := by field_simp

variable {I : Type*} [Nonempty I]

def peakEntry (p : ℕ) (ε ρ B r₀ : ℝ) (a m : ℕ) (F : Carrier.Coeff) (r : I → ℝ)
    (w : ℕ × ℤ) :=
  ⨆ s : I, remainderEntry p ε ρ B (r s) a m F w / (r₀ * r s)

theorem peak_absorb (H : Carrier.Region α ε ω φ)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B) (hp : 1 ≤ p)
    {R₀ : ℝ} {u : I → ℝ} (h₀ : 0 < r₀)
    (hu : ∀ s, 0 < u s) (hmax : ∀ s, u s ≤ r₀)
    (h : Summable (remainderMass p ε ρ B r₀ a m (Carrier.form α ε ω φ p Z)))
    (hb : ∑' i, remainderMass p ε ρ B r₀ a m (Carrier.form α ε ω φ p Z) i ≤
      R₀ * r₀^2) :
    let F := Carrier.form α ε ω φ p Z
    let P := peakEntry p ε ρ B r₀ a m F u
    (∀ w, BddAbove (Set.range fun s =>
      remainderEntry p ε ρ B (u s) a m F w / (r₀*u s))) ∧
    (∀ w, 0 ≤ P w) ∧ Summable P ∧ ∑' w, P w ≤ R₀ := by
  intro F P
  let W := remainderEntry p ε ρ B r₀ a m F
  let X (w : ℕ × ℤ) (s : I) := remainderEntry p ε ρ B (u s) a m F w / (r₀*u s)
  obtain ⟨hs,he⟩ := remainderEntry_total H hZ hB h₀.le h
  have hm (w : ℕ × ℤ) (s : I) : X w s ≤ W w / r₀^2 :=
    normalized_power (hu s) (hmax s) (by omega : 2 ≤ w.1+(p+1))
      (mul_nonneg (by positivity) (mul_nonneg (spatial_nonneg _ _ _)
        ((H.form_regular (fun i _ l => hZ i l)).size_nonneg H.small H.upper)))
  have hdd (w) : BddAbove (Set.range (X w)) := ⟨W w / r₀^2, by
    rintro _ ⟨s,rfl⟩
    exact hm w s⟩
  have hn (w) : 0 ≤ P w := by
    obtain ⟨s⟩ := ‹Nonempty I›
    exact (div_nonneg (remainderEntry_nonneg H hZ hB (hu s).le a m p w)
      (mul_nonneg h₀.le (hu s).le)).trans (le_ciSup (hdd w) s)
  have hp' (w) : P w ≤ W w / r₀^2 := ciSup_le (hm w)
  have hc := hs.div_const (r₀^2)
  have hsum := Summable.of_nonneg_of_le hn hp' hc
  refine ⟨hdd,hn,hsum,(hsum.tsum_le_tsum hp' hc).trans ?_⟩
  rw [tsum_div_const]
  exact (div_le_iff₀ (by positivity : 0 < r₀^2)).mpr (he.trans_le hb)

/-- Summation before taking the time supremum over the modes is also
valid. This form exposes the nonnegative summable envelope itself. -/
theorem peak_by_frequency {W : ℕ × ℤ → ℝ} (hW : Summable W) :
    (∀ k : ℤ, Summable fun i : ℕ => W (i,k)) ∧
    Summable (fun k : ℤ => ∑' i : ℕ, W (i,k)) ∧
    ∑' k : ℤ, ∑' i : ℕ, W (i,k) = ∑' w, W w := by
  refine ⟨fun k => hW.prod_symm.prod_factor k,hW.prod_symm.prod,?_⟩
  rw [hW.tsum_prod]
  have hs : Summable (Function.uncurry (fun i k => W (i,k))) := hW
  exact hs.tsum_comm

theorem peak_wave (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 ≤ B) (hρ : 0 ≤ ρ)
    (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * L^(-40:ℝ) ≤ 1/2)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * (L^(-40:ℝ))⁻¹^spent z.1 z.2)
    (a : ℕ) (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    {u : I → ℝ} (hu : ∀ s, 0 < u s) (hmax : ∀ s, u s ≤ L^(-78:ℝ)) :
    let r₀ := L^(-78:ℝ)
    let F := Carrier.form α ε ω φ p Z
    let P := peakEntry p ε ρ B r₀ a m F u
    (∀ w, BddAbove (Set.range fun s =>
      remainderEntry p ε ρ B (u s) a m F w / (r₀*u s))) ∧
    (∀ w, 0 ≤ P w) ∧ Summable P ∧
    ∑' w, P w ≤ waveConstant p a m α Ω Q ρ B R * L^defect p := by
  have h₀ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) (-78:ℝ)
  obtain ⟨h₁,h₂,h₃⟩ := marked_defect H hω hZ hB hρ hp hL hR hs hsize a hq h₀.le le_rfl
  exact peak_absorb H hZ hB hp h₀ hu hmax h₁ ((h₂.trans h₃).trans_eq (mul_right_comm _ _ _))

end GsqgSingular.PacketBudget
