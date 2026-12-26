/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowTrails
public import GsqgSingular.OldFlowTube

@[expose] public section

/-!
# Uniform backward stability of perturbed path pairs

The charge on a common suffix has the scale of the width at the
point where the forcing or jump is applied. The past is needed
only for membership in the tube. No smallness of the separation
of the two paths at earlier times enters the hypotheses.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory MovingFrame
set_option maxRecDepth 4096

variable {U V W : Velocity} {k g η : ℝ → ℝ} {D : ℝ → Set Mat} {P : ℝ → Set Point}
    {a b c m n S T₀ K J l v p w A B : ℝ} {x y z r u q : Point}
    {M : ℝ → Mat} {F : Frame T₀ M}

theorem Supports.occupies (h : Supports F v l a S W k B) (hv : 0 < v)
    (hs : S ≤ T₀) (hm : Margins K J l p) (hl : 1 < l) (hb : b ≤ S)
    (hB : normE x/k 0 + m ≤ B) :
    Occupies W k (narrow F v l (l^6)) 0 x b m := by
  intro t y n hr ht hn
  have ht' := ht.trans hb
  have hi := h hr ht' ((add_le_add le_rfl hn).trans hB)
  obtain ⟨hx,hy⟩ := hi.rectangle hm hl
  have hj := inv_nonneg.mpr (zero_le_one.trans hl.le)
  have hv' := pow_le_pow_of_le_one hj (inv_le_one_of_one_le₀ hl.le) (by decide : 30 ≤ 37)
  exact (narrow_mem hv ⟨hr.time,ht'.trans hs⟩).mpr ⟨hx.le,hy.le.trans hv'⟩

theorem Paired.backward (h : Paired D S (fun t => w/g t) a x b y m)
    (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) (hw : 0 < w)
    (hg : ∀ t ∈ Icc 0 S, 0 < g t)
    (ht : ∀ t ∈ Icc 0 S, ∀ M ∈ D t, traceless M)
    (hp : ∀ A : ℝ → Mat, AEStronglyMeasurable A (volume.restrict (Icc 0 S)) →
      Selected D 0 S A → ∃ Φ, Fundamental A 0 S Φ ∧ TwoWay Φ S K g) :
    normE x / (w/g a) ≤ K * (normE y / (w/g b) + m) := by
  obtain ⟨A,hA,hsel,hr⟩ := h
  obtain ⟨Φ,hΦ,hb'⟩ := hp A hA hsel
  have ht' : ∀ᵐ r, r ∈ Icc 0 S → traceless (A r) := by
    filter_upwards [hsel] with r h' hmem
    exact hull_traceless (h' hmem) (ht _ hmem)
  exact (hr.backward hΦ hb' ha hb ht' hg hw).2

/-- The two pasts may have different costs and different partitions. -/
theorem suffix_backward
    (hP : ChordDomain U V P S)
    (hη : Measurable η) (hη' : ∀ᵐ t, t ∈ Icc 0 S → η t ∈ Icc 0 1)
    (ha : a ∈ Icc 0 S) (hb : b ∈ Icc 0 S) (hw : 0 < w)
    (hg : ∀ t ∈ Icc 0 S, 0 < g t)
    (ht : ∀ t ∈ Icc 0 S, ∀ M ∈ samples U V P t, traceless M)
    (hp : ∀ A : ℝ → Mat, AEStronglyMeasurable A (volume.restrict (Icc 0 S)) →
      Selected (samples U V P) 0 S A → ∃ Φ, Fundamental A 0 S Φ ∧ TwoWay Φ S K g) :
    let k := fun t => w/g t
    let W := blend U V η
    Occupies W k P 0 x b (A+m) → Occupies W k P 0 y b (B+n) →
    Reach W k 0 x a z A → Reach W k 0 y a r B →
    Reach W k a z b u m → Reach W k a r b q n →
    normE (z-r) / k a ≤ K * (normE (u-q) / k b + (m+n)) := by
  intro k W hx hy hx' hy' hu hq
  have he := hu.paired hq hP (Icc_subset_Icc ha.1 hb.2) hη hη'
    (hx.right hx') (hy.right hy')
  exact he.backward ha hb hw hg ht hp

end GsqgSingular.OldFlow
end
