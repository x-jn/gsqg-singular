/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeEquiv
public import GsqgSingular.Horizontal.Derivatives

@[expose] public section

/-!
# Mixed differential operators on capped lattice paths

The cap is never used to pay a polynomial derivative. A horizontal
derivative has its actual multiplier iωk. The same bound works in the
capped and uncapped spaces, including at zero analytic radius.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 720000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m n j h : ℕ}

def diff (G : Grid) (K : ℝ≥0∞) (W : Weights T) (E : Set ℝ) [CompactSpace E]
    (ht : j+n+h ≤ m) : Transform G K K W W E m n where
  symbol i := W.diffSymbol E (by omega : j+n ≤ m) h (G.freq i)
  cost := 1
  nonneg := zero_le_one
  bound i v := by
    rw [one_mul]
    exact ((atFreq W K (G.freq i)).diff E ht).bound (G.freq i) v

theorem diff_contract (ht : j+n+h ≤ m) (u : Space G K W E m) :
    ‖(diff G K W E ht).map u‖ ≤ ‖u‖ :=
  ((diff G K W E ht).bound_apply u).trans_eq (one_mul _)

theorem diff_coeff (ht : j+n+h ≤ m) (u : Space G K W E m) (i : ℤ) (t : T) :
    coeff ((diff G K W E ht).map u) i t =
      (↑(G.freq i * W.ω t) * Complex.I)^h • derivativeCLM E m
        (by omega : j+n ≤ m) (coeff u i t) := by
  rw [Transform.coefficient]
  rfl

def plain (G : Grid) (K : ℝ≥0∞) (W : Weights T) (E : Set ℝ) [CompactSpace E] (m : ℕ) :
    Space G K W E m →L[ℂ] (removeRadius W).Space G.measure E m :=
  toFirst G (fun k v => removeRadius_le W K k v)

theorem plain_coeff (u : Space G K W E m) (i : ℤ) :
    Weights.coeff (plain G K W E m u) (G.freq i) = coeff u i :=
  extension_coeff (fun k v => removeRadius_le W K k v) u i

theorem synth_plain (u : Space G K W E m) (x : ℝ) (t : T) :
    StarProduct.synth G.measure (Weights.coeff (plain G K W E m u)) x t =
      synth G K W E m x t u :=
  synth_first (fun k v => removeRadius_le W K k v) u x t

theorem plain_diff (ht : j+n+h ≤ m) (u : Space G K W E m) :
    plain G K W E n ((diff G K W E ht).map u) =
      ((removeRadius W).diff E ht).map G.measure (plain G K W E m u) := by
  apply Weights.eq_of_coeff_ae
  apply atoms_eq.mpr
  intro i
  have he := (ae_iff.mp (Weights.diff_coeff ht (plain G K W E m u))) i
  refine ContinuousMap.ext fun t => ?_
  rw [plain_coeff, diff_coeff, he, plain_coeff]
  rfl

theorem synth_diff (ht : j+n+1 ≤ m) (u : Space G K W E m) (t : T) (x r : ℝ) :
    HasDerivAt (fun s => component E m j (synth G K W E m (x + W.ω t*s) t u))
      (coord E n 0 (synth G K W E n (x + W.ω t*r) t ((diff G K W E ht).map u))) r := by
  have h := Weights.synth_diff ht (plain G K W E m u) t x r
  simp only [← plain_diff, synth_plain] at h
  exact h

end GsqgSingular.Horizontal.Capped
