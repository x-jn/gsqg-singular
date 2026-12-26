/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldHarmonic
public import GsqgSingular.OldFieldFrequency
public import GsqgSingular.OldFieldPlateau
public import GsqgSingular.FirstProfileModulus

@[expose] public section

/-!
# Displaced layers at varying frequency

The phase of the actual wave is retained. The frequency changes only
in the coefficient at the origin. A vertical derivative estimate is
used on the original bands, with no extension into the intervening gap.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.OldField
open GraphLevel FirstProfile
open GraphKernel (firstWave)

variable {α e f μ B D E K r s : ℝ} {p φ lam : ℝ → ℝ} {I : Set ℝ} {Z : Event → ℝ}
  {u : ℝ → ℂ}

theorem graph_flat (A : Admissible e I p Z) (hn : Normalized e p)
    (ht : s ∈ I) (lam : ℝ → ℝ) (R : ℝ) :
    (∀ z, slice (W p lam Z) s z ∈ Icc 0 1) ∧ Plateau R (slice (W p lam Z) s) := by
  refine ⟨fun z => (A.W_bounds (lam := lam) ht z.1 z.2 hn.upper hn.mass).1,?_⟩
  intro z _ hz
  exact (A.W_bounds (lam := lam) ht z.1 z.2 hn.upper hn.mass).2.1 (by linarith)

theorem graph_small (hp : Band.Bump e φ) (A : Admissible e I (signedDensity φ) Z)
    (ht : s ∈ I) (hB : 0 ≤ B) (hE : 0 ≤ E) (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hz : ∀ x, ∀ y ∈ bands e, |Z ((s,x),y)| ≤ E) (lam : ℝ → ℝ) (z : Point) :
    |slice (W (signedDensity φ) lam Z) s z - strip φ z| ≤ 2*B*E := by
  rw [graph_eq,strip,← zero_column hp A.narrow]
  exact column_small (u := fun y => Z ((s,lam s*z.1),y)) A.integrable hB hE hb
    (fun _ hy => hz _ _ (supported A hy)) (A.integrable_levels ht _ _)

theorem graph_leading (hp : Band.Bump e φ) (A : Admissible e I (signedDensity φ) Z)
    (ht : s ∈ I) (hB : 0 ≤ B) (hD : 0 ≤ D) (hE : 0 ≤ E) (hK : 0 ≤ K)
    (hb : ∀ y, |signedDensity φ y| ≤ B)
    (hd : ∀ y z, |signedDensity φ y - signedDensity φ z| ≤ D*|y-z|)
    (hz : ∀ x, ∀ y ∈ bands e, |Z ((s,x),y)| ≤ K)
    (hl : ∀ x, ∀ y ∈ bands e, ‖fderivWithin ℝ Z (shape I (bands e)) ((s,x),y) ((0,0),1)‖ ≤ K)
    (hm : ∀ x, ∀ y ∈ bands e, |Z ((s,x),y) - r * firstWave u (x,y)| ≤ E)
    (lam : ℝ → ℝ) (z : Point) :
    |slice (W (signedDensity φ) lam Z) s z - strip φ z -
      r * harmonic (lam s) (signedDensity φ) u z| ≤ 4*B*K^2 + 2*D*K^2 + B*E := by
  let X := lam s*z.1
  let p := signedDensity φ
  have h₁ := column_taylor (u := fun y => Z ((s,X),y)) (Y := z.2) A.integrable hB hD
    (mul_nonneg zero_le_two hK) hK hb (fun y => hd y z.2) (fun y hy => hz X y (supported A hy))
    (fun y hy hw => vertical_lip A ht hK (hz X) (hl X) (supported A hy) (supported A hw))
    (A.integrable_levels ht X z.2)
  have h₂ : |p z.2 * (Z ((s,X),z.2) - r * firstWave u (X,z.2))| ≤ B*E := by
    by_cases hy : p z.2 = 0
    · rw [hy,zero_mul,abs_zero]
      positivity
    rw [abs_mul]
    exact mul_le_mul (hb _) (hm X z.2 (supported A hy)) (abs_nonneg _) hB
  rw [graph_eq,strip,← zero_column hp A.narrow]
  change |column p (fun y => Z ((s,X),y)) z.2 - profile p id z.2 -
    r * (p z.2 * firstWave u (X,z.2))| ≤ _
  unfold p at *
  apply abs_le.mpr
  constructor <;> linarith only [(abs_le.mp h₁).1,(abs_le.mp h₁).2,
    (abs_le.mp h₂).1,(abs_le.mp h₂).2]

theorem weighted_size (A : Admissible e I p Z) (h : Band.SmoothWave e φ (α-1) f μ u)
    (hp : ∀ y, |p y| ≤ B) (y : ℝ) :
    |(p*waveCos u) y| + |(p*waveSin u) y| ≤ B*4 := by
  rw [Pi.mul_apply,Pi.mul_apply,abs_mul,abs_mul,← mul_add]
  have hB := (abs_nonneg _).trans (hp y)
  by_cases hy : p y = 0
  · rw [hy,abs_zero,zero_mul]
    positivity
  exact mul_le_mul (hp y) (eigen_amplitude A h hy) (by positivity) hB

theorem harmonic_at (A : Admissible e I p Z) (h : Band.SmoothWave e φ (α-1) f μ u)
    (hp : ∀ y, |p y| ≤ B) (l : ℝ) : Harmonic (B*4) l (harmonic l p u) := by
  have hu : Measurable u := h.smooth.continuous.measurable
  rw [harmonic_mode_eq]
  refine harmonic_mode ?_ ?_ (fun y => ?_) (fun y => ?_) (weighted_size A h hp) l
  · exact A.density.measurable.mul (measurable_const.mul (Complex.continuous_re.measurable.comp hu))
  · exact A.density.measurable.mul (measurable_const.mul (Complex.continuous_im.measurable.comp hu))
  · by_cases hy : p y = 0
    · simp [A.odd,hy]
    have hy' : y ∈ Horizontal.VerticalJet.domain e := (supported A hy).elim Or.inr Or.inl
    simp [A.odd,waveCos,h.symmetry y hy']
  · by_cases hy : p y = 0
    · simp [A.odd,hy]
    have hy' : y ∈ Horizontal.VerticalJet.domain e := (supported A hy).elim Or.inr Or.inl
    simp [A.odd,waveSin,h.symmetry y hy']

theorem eigen_frequency (ha : 1 < α) :
    ∃ C : ℝ, 0 < C ∧ ∀ {I : Set ℝ} {p φ : ℝ → ℝ} {Z : Event → ℝ}
      {u : ℝ → ℂ} {e f μ B : ℝ}, Admissible e I p Z → Band.SmoothWave e φ (α-1) f μ u →
      (∀ y, |p y| ≤ B) → ∀ l : ℝ,
      |β₁ α (harmonic l p u) - β₁ α (harmonic f p u)| ≤ C * (B*4*|l-f|) := by
  obtain ⟨C,hC,hc⟩ := β₁_lipschitz ha
  refine ⟨C,hC,?_⟩
  intro I p φ Z u e f μ B A h hp l
  have hw := harmonic_at A h hp
  refine hc (hw l).toUniform (hw f).toUniform
    (mul_nonneg (hw l).nonneg (abs_nonneg _)) (fun z => ?_)
  rw [harmonic_mode_eq,harmonic_mode_eq]
  exact mode_diff (weighted_size A h hp) l f z

end GsqgSingular.OldField
end
