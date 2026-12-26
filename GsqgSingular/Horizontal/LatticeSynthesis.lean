/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeLift

@[expose] public section

/-!
# Inversion on every horizontal lattice

Synthesis at a horizontal point is a continuous linear map into the jet
space, so it commutes with all absolutely convergent sums of modes and
with all the vertical projections. The complete tuple expansion is
retained after evaluation.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ}

theorem unweight (W : Weights T) (K : ℝ≥0∞) (k : ℝ) (v : C(T, Jet E m)) (t : T) :
    A (W.ω t) k (v t) ≤ W.w t * weight W K k v := by
  have h := (atFreq W K k).le_envelope k v t
  rw [factor_eq, div_mul_eq_mul_div, div_le_iff₀ (W.w_pos t), mul_comm _ (W.w t)] at h
  exact (le_mul_of_one_le_left (A_nonneg (W.ω_pos t).le _ _)
    (Real.one_le_exp (mul_nonneg (W.ρ_nonneg _) (height_nonneg _ _)))).trans h

theorem norm_coeff (u : Space G K W E m) (j : ℤ) (t : T) :
    ‖coeff u j t‖ ≤ W.w t * weight W K (G.freq j) (coeff u j) :=
  (norm_le_A (W.ω_pos t).le _ _).trans (unweight _ _ _ _ _)

def phase (G : Grid) (j : ℤ) (x : ℝ) : ℂ := Complex.exp (↑(G.freq j * x) * Complex.I)

@[simp] theorem phase_norm (G : Grid) (j : ℤ) (x : ℝ) : ‖phase G j x‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem phase_sum (G : Grid) (k : ι → ℤ) (x : ℝ) :
    phase G (∑ i, k i) x = ∏ i, phase G (k i) x := by
  simp only [phase, Grid.freq_sum, Finset.sum_mul, Complex.ofReal_sum, Complex.exp_sum]

def wave (u : Space G K W E m) (x : ℝ) (t : T) (j : ℤ) :=
  phase G j x • coeff u j t

theorem wave_le (u : Space G K W E m) (x : ℝ) (t : T) (j : ℤ) :
    ‖wave u x t j‖ ≤ W.w t * weight W K (G.freq j) (coeff u j) := by
  rw [wave, norm_smul, phase_norm, one_mul]
  exact norm_coeff u j t

theorem wave_absolute (u : Space G K W E m) (x : ℝ) (t : T) :
    Summable (fun j => ‖wave u x t j‖) :=
  Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (wave_le u x t)
    ((hasSum_weight u).summable.mul_left (W.w t))

theorem wave_sum_bound (u : Space G K W E m) (x : ℝ) (t : T) :
    ‖∑' j, wave u x t j‖ ≤ W.w t * ‖u‖ :=
  (norm_tsum_le_tsum_norm (wave_absolute u x t)).trans
    (hasSum_le (wave_le u x t) (wave_absolute u x t).hasSum
      ((hasSum_weight u).mul_left (W.w t)))

def synth (G : Grid) (K : ℝ≥0∞) (W : Weights T) (E : Set ℝ) [CompactSpace E]
    (m : ℕ) (x : ℝ) (t : T) : Space G K W E m →L[ℂ] Jet E m :=
  LinearMap.mkContinuous
    { toFun := fun u => ∑' j, wave u x t j
      map_add' := by
        intro u v
        rw [← (wave_absolute u x t).of_norm.tsum_add (wave_absolute v x t).of_norm]
        exact tsum_congr fun j => by simp only [wave, coeff, map_add, add_apply, smul_add]
      map_smul' := by
        intro c u
        rw [RingHom.id_apply, ← (wave_absolute u x t).of_norm.tsum_const_smul c]
        exact tsum_congr fun j => by
          simp only [wave, coeff, map_smul, smul_apply]
          exact smul_comm _ _ _ }
    (W.w t) (fun u => wave_sum_bound u x t)

theorem synth_hasSum (u : Space G K W E m) (x : ℝ) (t : T) :
    HasSum (wave u x t) (synth G K W E m x t u) :=
  (wave_absolute u x t).of_norm.hasSum

theorem synth_place (G : Grid) (K : ℝ≥0∞) (W : Weights T)
    (j : ℤ) (v : C(T, Jet E m)) (x : ℝ) (t : T) :
    synth G K W E m x t (place G K W j v) = phase G j x • v t := by
  rw [← (synth_hasSum _ _ _).tsum_eq, tsum_eq_single j]
  · simp [wave, coeff_place]
  · intro i hi
    simp [wave, coeff_place, hi]

/-- Convergence of the whole sum over frequency tuples in the vertical jet. -/
theorem Family.synthesis (F : Family G U W E m) (u : ∀ i, Space G K (U i) E m)
    (x : ℝ) (t : T) :
    HasSum (fun k : ι → ℤ => phase G (∑ i, k i) x • F.symbol k (paths u k) t)
      (synth G K W E m x t (F.operator K u)) := by
  have h := (synth G K W E m x t).hasSum (F.hasSum u)
  simp only [Family.term, synth_place] at h
  exact h

theorem Family.synthesis_tail (F : Family G U W E m)
    (u : ∀ i, Space G K (U i) E m) (x : ℝ) (t : T) (s : Finset (ι → ℤ)) :
    ‖synth G K W E m x t (F.operator K u) -
      ∑ k ∈ s, phase G (∑ i, k i) x • F.symbol k (paths u k) t‖ ≤
      W.w t * (F.cost * ((∏ i, ‖u i‖) - ∑ k ∈ s, major u k)) := by
  have h : ‖synth G K W E m x t (F.operator K u - ∑ k ∈ s, F.term u k)‖ ≤
      W.w t * (F.cost * ((∏ i, ‖u i‖) - ∑ k ∈ s, major u k)) :=
    (wave_sum_bound _ x t).trans (mul_le_mul_of_nonneg_left (F.tail u s) (W.w_pos _).le)
  simp only [map_sub, map_sum, Family.term, synth_place] at h
  exact h

end GsqgSingular.Horizontal.Capped
