/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeFreePeriod
public import GsqgSingular.Horizontal.LatticePeriodic

@[expose] public section

/-!
# One free input in the true periodic expansion

The two estimates on every fiber add before the supremum in time.
The resulting operator is the Taylor form of the same periodic
potential whose physical realization is given in LatticePeriodic.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
open scoped ENNReal
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {K : ℝ≥0∞} {W : Weights T} {U : ι → Weights T}
    {E : Set ℝ} [CompactSpace E] {m : ℕ} {ε B C : ℝ}
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℂ Y]
    {L : Jet E m →L[ℂ] Y}
    {u : ∀ l, Space G K (U l) E m} {i : ι}
    {F H : Family G U W E m}

theorem Family.Free.plus (hF : F.Free L u i B) (hH : H.Free L u i C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) : (F.plus H).Free L u i (B+C) := by
  unfold Family.Free at hF hH ⊢
  let p := fun j t => (atFreq W K (G.freq j)).factor (G.freq j) t
  let v := fun j t => p j t * ‖L (coeff ((F.plus H).operator K u) j t)‖
  let g := fun b => convolutionMajor b (freeMajor L u i)
  have he (k) : g (B+C) k = g B k + g C k := add_mul _ _ _
  have hn (k) : 0 ≤ g (B+C) k := by
    refine mul_nonneg (add_nonneg hB hC) (Finset.prod_nonneg fun l _ => ?_)
    unfold freeMajor
    split
    · exact observed_nonneg L _ _
    · exact weight_nonneg _ _ _ _
  have hs := hF.terms.add hH.terms
  have ha : HasSum (g (B+C)) ((B+C) * ((∑' j, observedWeight L (u i) j) *
      ∏ l ∈ Finset.univ.erase i, ‖u l‖)) := by
    rw [add_mul]
    exact hs.congr_fun he
  have hf (j) : Summable (fun k : Tuples ι j => g (B+C) k) :=
    ha.summable.subtype (fun k => j = ∑ l, k l)
  have hb (j t) : v j t ≤ fiberSum (g (B+C)) j := by
    have hg : fiberSum (g (B+C)) j = fiberSum (g B) j + fiberSum (g C) j := by
      unfold fiberSum
      simp only [he]
      exact (hF.fibers j).tsum_add (hH.fibers j)
    rw [hg]
    unfold v
    rw [Family.plus_apply,coeff_add,add_apply,map_add]
    refine (mul_le_mul_of_nonneg_left (norm_add_le _ _)
      ((atFreq W K (G.freq j)).factor_pos _ _).le).trans ?_
    rw [mul_add]
    exact add_le_add (hF.pointwise j t) (hH.pointwise j t)
  have ht := fiberSum_hasSum ha
  have hsup (j) : (⨆ t, v j t) ≤ fiberSum (g (B+C)) j :=
    Real.iSup_le (hb j) (tsum_nonneg fun _ => hn _)
  have hv := Summable.of_nonneg_of_le
    (fun j => Real.iSup_nonneg fun _ => mul_nonneg ((atFreq W K _).factor_pos _ _).le
      (norm_nonneg _)) hsup ht.summable
  exact ⟨ha,hf,hb,hv,hasSum_le hsup hv.hasSum ht⟩

variable [FirstCountableTopology T] [Nonempty ι]
    (D : GraphLevel.ErrorMode.Family ε m)
    (x : ∀ l, Space G K (U l) (domain ε) m) (r : ι)
    (hω : ∀ t i, W.ω t ≤ (U i).ω t) (hρ : ∀ t i, W.ρ t ≤ (U i).ρ t)
    (hw : ∀ t, (∏ i, (U i).w t) ≤ W.w t)

theorem periodic_free :
    ((graphFamily G W D.toKernelData.full hω hρ hw).plus
      (errorFamily G W D hω hρ hw)).Pair D.toKernelData x r
      (Strong.kernelCost D.toKernelData.full (Fintype.card ι) +
        periodFreeCost D (Fintype.card ι)) := by
  have h := graph_free D.toKernelData.full x r hω hρ hw
  have h' := correction_free D x r hω hρ hw
  have hB := Strong.kernelCost_nonneg D.toKernelData.full (Fintype.card ι)
  have hC := periodFreeCost_nonneg D (Fintype.card ι)
  exact ⟨h.1.plus h'.1 hB hC, h.2.plus h'.2 hB hC⟩

end GsqgSingular.Horizontal.Capped
