/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetModal

@[expose] public section

/-!
# Cutoff extraction for the physical graph integral

The grid coefficient represents the difference between inserting
the masks at the inputs and applying their full product to the
unmasked output. The identity includes the spatially constant mode.
No uniqueness of a Fourier expansion is required.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet MeasureTheory
open GraphKernel (Tuple strip)

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {S : Type*} [Nonempty S] {m a : ℕ} {K ρ B d Δ Ω R : ℝ}
    {G : Grid} {C : ℤ → ℂ}

def physicalOutput (T : Tuple ι m) (G : Grid) (C : ℤ → ℂ) (p : ℤ) (j : ι → ℕ)
    (x : ℝ) (n : ℤ) :=
  GraphKernel.phase (G.freq n*x) • pushValue (totalShift p) (tupleDifference T G C j) n

theorem physical_extract (T : Tuple ι m)
    (hm : m ≤ a) (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hc : Summable (windowCost G a K ρ C))
    (p : ℤ) (hp : ∑ i, T.k i = G.freq p) (j : ι → ℕ) (x : ℝ) (y : domain T.ε)
    (hs : Summable fun v => ‖tupleDifference T G C j v‖) :
    let D := maskedDensity T (expansion G C) j x y
    let F := physicalOutput T G C p j x
    let L := coordCLM (domain T.ε) m 0 y
    Integrable D strip ∧ Summable F ∧
    L (∑' n, F n) = (∫ z, D z ∂strip) -
      (GraphKernel.phase (G.freq p*x) * expansion G C x ^ (∑ i, j i)) * L T.output := by
  intro D F L
  obtain ⟨hi,hphys⟩ := masked_integral_series T hm hK hρ hc j x y
  obtain ⟨hf,hgrid⟩ := extracted_series T hK hρ hc p j x hs
  refine ⟨hi,hf,eq_sub_iff_add_eq.mpr ?_⟩
  have he (v : ι → ℤ) :
      G.freq (totalShift p v) = ∑ i, (T.k + jointShift G v) i := by
    simp only [totalShift,G.freq_add,G.freq_sum,Pi.add_apply,Finset.sum_add_distrib,hp,
      jointShift]
  have hL (v : ι → ℤ) : L ((T.shift (jointShift G v)).output) =
      GraphKernel.mode T.α T.c T.χ T.q T.ω (T.k + jointShift G v)
        (fun i => value 0 (T.u i)) y :=
    (T.shift (jointShift G v)).output_apply y
  have h := L.hasSum hgrid
  rw [map_add,map_smul,smul_eq_mul] at h
  refine (h.congr_fun ?_).unique hphys
  intro v
  simp only [map_smul,smul_eq_mul,hL,he,modalDensity,
    GraphKernel.mode,integral_const_mul]

theorem grid_commutator (T : S → Tuple ι m) (hΩ : 1 ≤ Ω) (h : ∀ t, (T t).ω ≤ Ω)
    (hK : 0 ≤ K) (hρ : 0 ≤ ρ) (hΔ : 0 < Δ) (hd : 1 ≤ d)
    (hχ : ∀ t r, (T t).χ r ≠ 0 → |r| ≤ d)
    (hc : Summable (windowCost G (a+m+1) K ρ C))
    (hb : ∑' k, windowCost G (a+m+1) K ρ C k ≤ B)
    (hc' : Summable (windowCost G (a+m+1) K ρ (freqWindow G C)))
    (hb' : ∑' k, windowCost G (a+m+1) K ρ (freqWindow G C) k ≤ B/Δ)
    (hR : ∀ t, tupleScale (T t) a K ρ Ω d ≤ R)
    (p : ℤ) (hp : ∀ t, ∑ i, (T t).k i = G.freq p) (j : ι → ℕ) :
    let X := fun t => tupleDifference (T t) G C j
    let F := jetPeak G a K ρ (fun t => (T t).ω) (totalShift p) X
    let J := ∑ i, j i
    (∀ t, Summable fun v => ‖X t v‖) ∧
    (∀ n, BddAbove (Set.range fun t =>
      A (T t).ω (G.freq n) (pushValue (totalShift p) (X t) n))) ∧
    Summable F ∧ ∑' n, F n ≤ R / Δ * (2*B)^J ∧
    ∀ t x (y : domain (T t).ε),
      let D := maskedDensity (T t) (expansion G C) j x y
      let U := physicalOutput (T t) G C p j x
      let L := coordCLM (domain (T t).ε) m 0 y
      Integrable D strip ∧ Summable U ∧
      L (∑' n, U n) = (∫ z, D z ∂strip) -
        (GraphKernel.phase (G.freq p*x) * expansion G C x ^ J) * L (T t).output := by
  intro X F J
  have hh := tuple_peak T (fun _ => 1) hΩ h hK hρ hΔ hd hχ hc hb hc' hb'
    (R := R) (by simpa only [norm_one,one_mul] using hR) p hp j
  simp only [one_smul] at hh
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := hh
  refine ⟨h₁,h₂,h₃,h₄.trans ?_,fun t x y =>
    physical_extract (T t) (by omega) hK hρ hc p (hp t) j x y (h₁ t)⟩
  have hB : 0 ≤ B := (tsum_nonneg (windowCost_nonneg _ _ _ _ _)).trans hb
  have hJ : (J:ℝ) ≤ 2^J := by exact_mod_cast J.lt_two_pow_self.le
  have h₀ : 0 ≤ R := by
    obtain ⟨t⟩ := ‹Nonempty S›
    exact (tupleScale_nonneg (T t) a K ρ hΩ hd).trans (hR t)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hJ (inv_pos.mpr hΔ).le) (pow_nonneg hB _)) h₀).trans_eq ?_
  rw [mul_pow,div_eq_mul_inv]
  ring

end GsqgSingular.PacketBudget
