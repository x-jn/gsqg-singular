/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeObservable

@[expose] public section

/-!
# One free input after summation in the path norms

A seminorm of the free slot is supplied by a continuous linear map.
Only the remaining factors are charged their full total-order norm.
The conclusion includes the individual convolution majorants and
absolute summability of the observed output.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 800000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    (L : Jet E m →L[ℂ] Y)

def observedWeight (u : Space G K W E m) (j : ℤ) :=
  ⨆ t, (atFreq W K (G.freq j)).factor (G.freq j) t * ‖L (coeff u j t)‖

theorem observed_nonneg (u : Space G K W E m) (j : ℤ) :
    0 ≤ observedWeight L u j :=
  Real.iSup_nonneg fun _ => mul_nonneg ((atFreq _ _ _).factor_pos _ _).le (norm_nonneg _)

theorem observed_le (u : Space G K W E m) (j : ℤ) (t : T) :
    (atFreq W K (G.freq j)).factor (G.freq j) t * ‖L (coeff u j t)‖ ≤
      ‖L‖ * weight W K (G.freq j) (coeff u j) := by
  let V := atFreq W K (G.freq j)
  have he := (L.le_opNorm (coeff u j t)).trans
    (mul_le_mul_of_nonneg_left (norm_le_A (W.ω_pos t).le (G.freq j) _) (norm_nonneg L))
  refine (mul_le_mul_of_nonneg_left he (V.factor_pos (G.freq j) t).le).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (V.le_envelope _ _ _) (norm_nonneg L)

theorem observed_at (u : Space G K W E m) (j : ℤ) (t : T) :
    (atFreq W K (G.freq j)).factor (G.freq j) t * ‖L (coeff u j t)‖ ≤ observedWeight L u j :=
  le_ciSup ⟨‖L‖ * weight W K (G.freq j) (coeff u j), by
    rintro _ ⟨s,rfl⟩
    exact observed_le L u j s⟩ t

theorem observed_summable (u : Space G K W E m) : Summable (observedWeight L u) :=
  Summable.of_nonneg_of_le (observed_nonneg L u)
    (fun j => Real.iSup_le (observed_le L u j)
      (mul_nonneg (norm_nonneg L) (weight_nonneg _ _ _ _)))
    ((hasSum_weight u).summable.mul_left ‖L‖)

variable [DecidableEq ι]

def freeMajor (u : ∀ l, Space G K (U l) E m) (i l : ι) (j : ℤ) :=
  if l = i then observedWeight L (u l) j else weight (U l) K (G.freq j) (coeff (u l) j)

theorem free_sum (u : ∀ l, Space G K (U l) E m) (i : ι) :
    (∏ l, ∑' j, freeMajor L u i l j) =
      (∑' j, observedWeight L (u i) j) * ∏ l ∈ Finset.univ.erase i, ‖u l‖ := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  refine congrArg₂ (· * ·) (by simp [freeMajor]) (Finset.prod_congr rfl ?_)
  intro l hl
  simp only [freeMajor, ite_eq_right (Finset.mem_erase.mp hl).1]
  exact (hasSum_weight (u l)).tsum_eq

namespace Family
variable (F : Family G U W E m) (u : ∀ l, Space G K (U l) E m) (i : ι)

/-- The free estimate with the individual output bounds and the sum
of the time suprema. The cost has no dependence on N or K. -/
def Free (B : ℝ) : Prop :=
  Majorized (fun j t => (atFreq W K (G.freq j)).factor (G.freq j) t *
      ‖L (coeff (F.operator K u) j t)‖)
    (convolutionMajor B (freeMajor L u i))
    (B * ((∑' j, observedWeight L (u i) j) * ∏ l ∈ Finset.univ.erase i, ‖u l‖))

theorem free [CompleteSpace Y] {B : ℝ}
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hB : 0 ≤ B)
    (h : ∀ k t, ‖L (F.symbol k (paths u k) t)‖ ≤
      B * (‖L (coeff (u i) (k i) t)‖ * ∏ l ∈ Finset.univ.erase i,
        A (W.ω t) (G.freq (k l)) (coeff (u l) (k l) t))) :
    F.Free L u i B := by
  let g := freeMajor L u i
  let p := fun l j t => if l = i then ‖L (coeff (u l) j t)‖ else
    A (W.ω t) (G.freq j) (coeff (u l) j t)
  have h₀ (l j) : 0 ≤ g l j := by
    unfold g freeMajor
    split
    · exact observed_nonneg L _ _
    · exact weight_nonneg _ _ _ _
  have hg (l) : Summable (g l) := by
    by_cases hl : l = i
    · have he : g l = observedWeight L (u l) := funext fun _ => ite_eq_left hl
      rw [he]
      exact observed_summable L (u l)
    · have he : g l = fun j => weight (U l) K (G.freq j) (coeff (u l) j) :=
        funext fun _ => ite_eq_right hl
      rw [he]
      exact (hasSum_weight (u l)).summable
  have hp (l j t) : 0 ≤ p l j t := by
    unfold p
    split
    · exact norm_nonneg _
    · exact A_nonneg (W.ω_pos t).le _ _
  have hi (l j t) : (atFreq (U l) K (G.freq j)).factor (G.freq j) t * p l j t ≤ g l j := by
    by_cases hl : l = i
    · simpa only [p,g,freeMajor,ite_eq_left hl] using observed_at L (u l) j t
    · simp only [p,g,freeMajor,ite_eq_right hl]
      refine le_trans ?_ ((atFreq (U l) K (G.freq j)).le_envelope _ _ t)
      exact mul_le_mul_of_nonneg_left (A_mono (W.ω_pos _).le (hω t l) _ _)
        ((atFreq (U l) K (G.freq j)).factor_pos _ _).le
  have hx (k : ι → ℤ) (t : T) :
      (1 : ℝ) * ‖L (F.symbol k (paths u k) t)‖ ≤ B * ∏ l, p l (k l) t := by
    rw [one_mul, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    refine (h k t).trans_eq (congrArg (B * ·) (congrArg₂ (· * ·)
      (by simp [p]) (Finset.prod_congr rfl ?_)))
    intro l hl
    exact (ite_eq_right (Finset.mem_erase.mp hl).1).symm
  have hf := F.observed_product u L (fun _ => 1) (fun _ => zero_le_one) hg h₀ hB p hp hi hx
  simp only [mul_one, g, free_sum] at hf
  exact hf

end Family
end GsqgSingular.Horizontal.Capped
