/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepWaveLine
public import GsqgSingular.WeightedStepConj
public import GsqgSingular.Horizontal.GraphContinuous
public import GsqgSingular.Horizontal.Capped

@[expose] public section

/-!
# The pair of principal frequencies and its horizontal primitive

Both fields lift at once. The sum of the four coefficient norms is
exactly four times the norm of the positive mode. This identification
is independent of the lattice denominator.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Horizontal.VerticalJet
open Horizontal (value value_smul)
open Horizontal.Capped (Grid)

variable {ε : ℝ} {n M : ℕ} (G : Grid) (z : Jet (domain ε) n)

def pairCoeff (j : ℤ) : Jet (domain ε) n :=
  if j = (G.N:ℤ) then z else if j = -(G.N:ℤ) then barJet z else 0

theorem pair_pos : pairCoeff G z (G.N:ℤ) = z := ite_eq_left rfl

theorem pair_ne : (G.N:ℤ) ≠ -(G.N:ℤ) := by
  have hp := G.positive
  omega

theorem pair_neg : pairCoeff G z (-(G.N:ℤ)) = barJet z := by
  rw [pairCoeff,ite_eq_right (pair_ne G).symm,ite_eq_left rfl]

theorem pair_zero {j : ℤ} (hj : j ≠ (G.N:ℤ)) (hj' : j ≠ -(G.N:ℤ)) :
    pairCoeff G z j = 0 := by
  rw [pairCoeff,ite_eq_right hj,ite_eq_right hj']

theorem pair_unit : G.freq (G.N:ℤ) = 1 := by
  simpa using G.harmonic 1

theorem pair_support {j : ℤ} (hj : |G.freq j| ≠ 1) : pairCoeff G z j = 0 := by
  apply pair_zero
  · intro h
    apply hj
    rw [h,pair_unit,abs_one]
  · intro h
    apply hj
    rw [h,Grid.freq_neg,abs_neg,pair_unit,abs_one]

theorem pair_value {z : Jet (domain ε) n} {u : Jet (domain ε) M}
    (he : value 0 z = value 0 u) (j : ℤ) :
    value 0 (pairCoeff G z j) = value 0 (pairCoeff G u j) := by
  by_cases hp : j = (G.N:ℤ)
  · rw [hp,pair_pos,pair_pos,he]
  by_cases hn : j = -(G.N:ℤ)
  · rw [hn,pair_neg,pair_neg]
    funext y
    rw [value_bar,value_bar,he]
  rw [pair_zero _ _ hp hn,pair_zero _ _ hp hn]
  simp only [value,map_zero]

theorem pair_both {z : Jet (domain ε) n} {u : Jet (domain ε) M}
    (he : value 0 z = value 0 u) (j : ℤ) :
    value 0 (pairCoeff G z j) = value 0 (pairCoeff G u j) ∧
    value 0 (pairCoeff G ((-Complex.I) • z) j) =
      value 0 (pairCoeff G ((-Complex.I) • u) j) :=
  ⟨pair_value G he j, pair_value G (z := (-Complex.I) • z) (u := (-Complex.I) • u)
    (by rw [value_smul,value_smul,he]) j⟩

theorem pair_sum :
    Summable (fun j => ‖pairCoeff G z j‖ + ‖pairCoeff G ((-Complex.I) • z) j‖) ∧
    (∑' j, (‖pairCoeff G z j‖ + ‖pairCoeff G ((-Complex.I) • z) j‖)) = 4*‖z‖ := by
  let B : Finset ℤ := {(G.N:ℤ),-(G.N:ℤ)}
  have hz (j : ℤ) (hj : j ∉ B) :
      ‖pairCoeff G z j‖ + ‖pairCoeff G ((-Complex.I) • z) j‖ = 0 := by
    simp only [B,Finset.mem_insert,Finset.mem_singleton,not_or] at hj
    simp only [pair_zero G _ hj.1 hj.2,norm_zero,zero_add]
  refine ⟨summable_of_ne_finset_zero (s := B) hz,?_⟩
  rw [tsum_eq_sum (s := B) hz]
  unfold B
  rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using pair_ne G),
    Finset.sum_singleton]
  simp only [pair_pos,pair_neg,bar_norm,norm_smul,norm_neg,Complex.norm_I,one_mul]
  ring

end GsqgSingular.WeightedStep

