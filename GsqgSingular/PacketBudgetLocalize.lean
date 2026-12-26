/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetLift
public import GsqgSingular.PacketBudgetPeaks

@[expose] public section

/-!
# Fourier localization of the omitted nonlinear potential

The argument works for the normalized potential and for the normalized
amplitude derivative r∂ᵣ. Both use the same active interval and the
same Fourier weights. The cutoff majorant may depend on the amplitude
degree through a fixed exponential Bʲ.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.VerticalJet Horizontal.Capped GraphKernel

variable {T : Type*} [Nonempty T] {p n m a j : ℕ}
    {α ε ω Ω ρ Q K B L r₀ : ℝ} {φ : ℝ → ℝ} {Z F : Carrier.Coeff}
    {R : coefficientData} {u : T → ℝ} {d : ℕ → ℝ}

def powerIndex (p : ℕ) (w : ℕ × ℤ) := w.1+(p+1)

def normalizedJet (p : ℕ) (X : pairJet ε m)
    (d : ℕ → ℝ) (r₀ : ℝ) (u : T → ℝ) (w : ℕ × ℤ) (s : T) :=
  (d (powerIndex p w) * (u s)^powerIndex p w / (r₀*u s)) • X w

omit [Nonempty T] in
theorem normalizedJet_le (H : Carrier.Region α ε ω φ)
    (h₀ : 0 < r₀) (hu : ∀ s, 0 < u s) (hB : 0 < B)
    (hd : ∀ j, |d j| ≤ 1+(j:ℝ)) {X : pairJet ε m}
    (hX : ∀ w, value 0 (X w) = F (powerIndex p w) w.2)
    (hdd : ∀ w, BddAbove (Set.range fun s =>
      remainderEntry p ε ρ B (u s) a m F w / (r₀*u s))) (w : ℕ × ℤ) (s : T) :
    spatial ρ a w.2 * ‖normalizedJet p X d r₀ u w s‖ ≤
      peakEntry p ε ρ B r₀ a m F u w / B^powerIndex p w := by
  have hs := hu s
  refine (le_div_iff₀ (pow_pos hB _)).mpr (le_trans ?_ (le_ciSup (hdd w) s))
  let j := powerIndex p w
  change spatial ρ a w.2 * ‖(d j * (u s)^j / (r₀*u s)) • X w‖ * B^j ≤
    (u s)^j * ((1+(j:ℝ))*B^j * (spatial ρ a w.2 * Carrier.size ε m (F j w.2))) / (r₀*u s)
  rw [← hX w,Carrier.size_value H.small H.upper,norm_smul,Real.norm_eq_abs,
    abs_div,abs_mul,abs_of_pos (pow_pos hs j),abs_of_pos (mul_pos h₀ hs)]
  have hw := spatial_nonneg ρ a w.2
  calc
    _ = |d j| * (spatial ρ a w.2 * ‖X w‖ * B^j * (u s)^j / (r₀*u s)) := by ring
    _ ≤ (1+(j:ℝ)) * (spatial ρ a w.2 * ‖X w‖ * B^j * (u s)^j / (r₀*u s)) :=
      mul_le_mul_of_nonneg_right (hd j) (by positivity)
    _ = _ := by ring

/-- Vertical representatives exist on the entire set of omitted
amplitude degrees and at every frequency, including zero. -/
theorem tail_jets (H : Carrier.Region α ε ω φ) (hZ : ∀ j k, Carrier.Regular ε (Z j k))
    (p m : ℕ) :
    ∃ X : pairJet ε m, ∀ w, value 0 (X w) =
      Carrier.form α ε ω φ p Z (powerIndex p w) w.2 := by
  choose X hX using fun w : ℕ × ℤ =>
    H.form_regular (p := p) (Z := Z) (j := powerIndex p w) (k := w.2) (fun j _ k => hZ j k) m
  exact ⟨X,hX⟩

def masked (p : ℕ) (G : Grid) (C : ℕ → ℤ → ℂ) (X : pairJet ε m)
    (d : ℕ → ℝ) (r₀ : ℝ) (u : T → ℝ) :=
  shifted G Prod.snd (fun w => C (powerIndex p w)) (normalizedJet p X d r₀ u)

theorem localize_tail (H : Carrier.Region α ε ω φ) (hω : ω ≤ Ω)
    (hZ : ∀ j k, Carrier.Regular ε (Z j k)) (hB : 0 < B) (hρ : 0 ≤ ρ)
    (hp : 1 ≤ p) (hL : 1 ≤ L)
    (hR : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ R b z)
    (hs : waveRadius p (B*Real.exp ρ) Ω R * L^(-40:ℝ) ≤ 1/2)
    (hsize : ∀ b, ∀ z ∈ Carrier.pairs p,
      amplitudeSize ε Z (b+1) z ≤ R b z * (L^(-40:ℝ))⁻¹^spent z.1 z.2)
    (hq : ProfileJet ε (m+1) (fun s => (GraphLevel.signedDensity φ s : ℂ)) Q)
    (hu : ∀ s, 0 < u s) (hmax : ∀ s, u s ≤ L^(-78:ℝ))
    (hd : ∀ j, |d j| ≤ 1+(j:ℝ)) {X : pairJet ε m}
    (hX : ∀ w, value 0 (X w) = Carrier.form α ε ω φ p Z (powerIndex p w) w.2)
    (G : Grid) (hK : 0 ≤ K) {C : ℕ → ℤ → ℂ}
    (hc : ∀ j > p, Summable (windowCost G a K ρ (C j)) ∧
      ∑' n, windowCost G a K ρ (C j) n ≤ B^j) :
    let F := masked p G C X d (L^(-78:ℝ)) u
    (∀ n t, Summable (fun w => ‖F w n t‖) ∧ Summable (fun w => F w n t)) ∧
    (∀ n, BddAbove (Set.range fun t => ‖∑' w, F w n t‖)) ∧
    Summable (spreadPeak (gridWeight G a K ρ) F) ∧
    ∑' n, spreadPeak (gridWeight G a K ρ) F n ≤ waveConstant p a m α Ω Q ρ B R * L^defect p := by
  intro F
  let r₀ := L^(-78:ℝ)
  let P := peakEntry p ε ρ B r₀ a m (Carrier.form α ε ω φ p Z) u
  let D := fun w => B^powerIndex p w
  let M := fun w => P w / D w
  have h₀ : 0 < r₀ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  obtain ⟨hdd,_,hp₀,hp₁⟩ := peak_wave H hω hZ hB.le hρ hp hL hR hs hsize a hq hu hmax
  have he : (fun w => D w * M w) = P := by
    funext w
    exact mul_div_cancel₀ _ (pow_ne_zero _ hB.ne')
  have hm : Summable (fun w => D w * M w) := he.symm ▸ (show Summable P from hp₀)
  have hc' (w) := hc (powerIndex p w) (by unfold powerIndex; omega)
  obtain ⟨h₁,h₂,h₃,h₄⟩ := lift_bound (C := fun w => C (powerIndex p w)) (D := D)
    (M := M) G hK hρ Prod.snd (normalizedJet_le H h₀ hu hB hd hX hdd)
    (fun w => (hc' w).1) (fun w => (hc' w).2) hm
  exact ⟨h₁,h₂,h₃,h₄.trans ((tsum_congr (congrFun he)).trans_le hp₁)⟩

end GsqgSingular.PacketBudget
