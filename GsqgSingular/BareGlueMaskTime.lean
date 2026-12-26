/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueMaskTransport
public import GsqgSingular.BareGlueFluxTime

@[expose] public section

/-!
# A transported cutoff family on a closed interval
-/

noncomputable section
open Set Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.BareGlue

variable {D d t B b G s χ W H : ℝ} {n i : ℕ} {x y v : Point}

open EarlyEnergy (Joint area Test)
open EarlyProfile (CompactSlab)

variable {S : ℝ} {r a : ℝ → ℝ} {u v₀ : Path}

def layerMask (D : ℝ) (n : ℕ) (r : ℝ → ℝ) (i : ℕ) : Path :=
  fun t => mask D n i t (r t)

def layerRate (D : ℝ) (n : ℕ) (r a : ℝ → ℝ) (i : ℕ) : Path :=
  fun t => maskRate D n i t (r t) (a t)

def localized (D : ℝ) (n : ℕ) (r : ℝ → ℝ) (u : Path) (i : ℕ) (t : ℝ) :=
  area (layerMask D n r i t * u t)

theorem mask_joint (hr : ContinuousOn r (Icc 0 S)) (ha : ContinuousOn a (Icc 0 S))
    (hp : ∀ t ∈ Icc 0 S, 1 ≤ r t) (D : ℝ) (n i : ℕ) :
    Joint S (layerMask D n r i) ∧ Joint S (layerRate D n r a i) := by
  let L := Icc 0 S ×ˢ (univ : Set Point)
  have hx : ContinuousOn (fun p : ℝ × Point => p.2.1) L :=
    continuous_snd.fst.continuousOn
  have hy : ContinuousOn (fun p : ℝ × Point => p.2.2) L :=
    continuous_snd.snd.continuousOn
  have hr' : ContinuousOn (fun p : ℝ × Point => r p.1) L :=
    hr.comp continuous_fst.continuousOn (fun _ h => h.1)
  have ha' : ContinuousOn (fun p : ℝ × Point => a p.1) L :=
    ha.comp continuous_fst.continuousOn (fun _ h => h.1)
  have hne : ∀ p ∈ L, r p.1 ≠ 0 := fun _ h => (zero_lt_one.trans_le (hp _ h.1)).ne'

  have hq : ContinuousOn (fun p : ℝ × Point => quadratic p.1 (r p.1) p.2) L :=
    ((hx.div hr' hne).pow 2).add
      ((continuousOn_const.add continuous_fst.continuousOn).mul (hy.pow 2))
  have hl : ContinuousOn (fun p : ℝ × Point => level D n i p.1 (r p.1) p.2) L :=
    (continuousOn_const.mul (hq.sub continuousOn_const)).add continuousOn_const
  have hb : ContinuousOn (fun p : ℝ × Point => timeRate (r p.1) (a p.1) p.2) L :=
    ((continuousOn_const.mul ((hx.div hr' hne).pow 2)).mul (ha'.div hr' hne)).neg.add (hy.pow 2)
  have hc := (show ContDiff ℝ 1 smoothTransition from smoothTransition.contDiff).continuous_deriv
    le_rfl
  exact ⟨continuousOn_const.sub (smoothTransition.continuous.comp_continuousOn hl),
    (hc.comp_continuousOn hl).neg.mul (continuousOn_const.mul hb)⟩

theorem mask_slab (hD : 0 < D) (hn : 1 ≤ n) (hp : ∀ t ∈ Icc 0 S, 1 ≤ r t)
    (hW : ∀ t ∈ Icc 0 S, r t ≤ W) (i : ℕ) : CompactSlab S (layerMask D n r i) :=
  ⟨Metric.closedBall 0 (11*D*W),isCompact_closedBall _ _,
    fun _ ht _ hx => mem_closedBall_zero_iff.mpr
      (mask_support hD hn ht.1 (hp _ ht) (hW _ ht) hx)⟩


theorem localized_time (hD : 0 < D) (hn : 1 ≤ n)
    (hr : ContinuousOn r (Icc 0 S)) (ha : ContinuousOn a (Icc 0 S))
    (he : ∀ t ∈ Ioo 0 S, HasDerivAt r (a t) t)
    (hp : ∀ t ∈ Icc 0 S, 1 ≤ r t) (hW : ∀ t ∈ Icc 0 S, r t ≤ W)
    (hu : Track S 0 u v₀) (i : ℕ) :
    ContinuousOn (localized D n r u i) (Icc 0 S) ∧
    ∀ t ∈ Ioo 0 S, HasDerivAt (localized D n r u i)
      (2 * EarlyEnergy.pair (layerMask D n r i t * u t)
        (weightedRate (layerMask D n r i t) (layerRate D n r a i t) (u t) (v₀ t))) t := by
  obtain ⟨h₁,h₂⟩ := mask_joint hr ha hp D n i
  exact weighted_area hu h₁ h₂ (mask_slab hD hn hp hW i) fun t ht x =>
    mask_time (he t ht) (zero_lt_one.trans_le (hp t (Ioo_subset_Icc_self ht))) D n i x

end GsqgSingular.BareGlue
