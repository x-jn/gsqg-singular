/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileSlab
public import GsqgSingular.BareGlueClock
public import GsqgSingular.BareGlueFrame
public import GsqgSingular.BareGlueInteraction

@[expose] public section

/-!
# Late-slab interfaces for pasting the bare profile
-/

noncomputable section
open Set Filter
namespace GsqgSingular.LateProfile.Plane
open GraphLevel GraphLevel.Estimates
open BareGlue (Track Confined PlaneBound JetBound spatial_mono)
open UniformDecay (time)
open EarlyProfile (Spatial)

variable {e B S P r L R : ℝ} {m : ℕ} {φ lam χ : ℝ → ℝ}
    {Z b : Event → ℝ}

theorem track (h : Band.Bump e φ)
    (A : Admissible e (Icc 0 S) (signedDensity φ) Z)
    (Ab : Admissible e (Icc 0 S) (signedDensity φ) b)
    (ho : Overlap e (Icc 0 S) r P Z b) (hr : r < P)
    (hS : 0 < S) (hl : ContDiffOn ℝ 1 lam (Icc 0 S))
    (hc : ContinuousOn χ (Icc 0 S))
    (hl' : ∀ t ∈ Icc 0 S, HasDerivWithinAt lam (-2*χ t*lam t) (Icc 0 S) t)
    (hB : 0 ≤ B)
    (hf : ∀ t ∈ Icc 0 S, Bounded (domain e) (m+3) B (rescale Z t (lam t)))
    (hb : ∀ t ∈ Icc 0 S, Bounded (domain e) (m+3) B (rescale b t (lam t)))
    {D : ℝ} (hD : 0 ≤ D)
    (hft : ∀ t ∈ Icc 0 S, Bounded (domain e) (m+1) D (graphDot e (Icc 0 S) Z t (lam t)))
    (hbt : ∀ t ∈ Icc 0 S, Bounded (domain e) (m+1) D (graphDot e (Icc 0 S) b t (lam t))) :
    let W := scalarPath (signedDensity φ) lam (copy P Z b)
    let Wb := scalarPath (signedDensity φ) lam b
    Spatial S (m+2) W ∧ Spatial S (m+2) Wb ∧
      Track S m W (time S W) ∧ Track S m Wb (time S Wb) ∧
      Track S m (W-Wb) (time S (W-Wb)) := by
  intro W Wb
  obtain ⟨⟨hW,hW'⟩,⟨hWb,hWb'⟩⟩ := slab h A Ab ho hr hS hl hc hl' hB hf hb hD hft hbt
  have hw : Track S m W (time S W) := ⟨spatial_mono hW (Nat.le_succ _),hW'⟩
  have hg : Track S m Wb (time S Wb) := ⟨spatial_mono hWb (Nat.le_succ _),hWb'⟩
  exact ⟨hW,hWb,hw,hg,(hw.sub hg).with_time hS⟩

theorem packet_bound {α K : ℝ}
    (ha : 1 < α) (hK : 1 ≤ K) (h : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (hB : 0 ≤ B) :
    ∀ᶠ l : ℝ in atTop,
      ∀ {I : Set ℝ} {Z b : Event → ℝ} {lam : ℝ → ℝ} {t P r L : ℝ},
        Admissible e I (signedDensity φ) Z → Admissible e I (signedDensity φ) b →
        Overlap e I r P Z b → r < P → t ∈ I →
        0 < L → L ≤ lam t → r < L*PacketBudget.radius α 40 l →
        2 ≤ PacketBudget.radius α 40 l → Thin e Z t → Thin e b t →
        Bounded (domain e) 8 B (rescale Z t (lam t)) →
        Bounded (domain e) 8 B (rescale b t (lam t)) →
        let W := scalarPath (signedDensity φ) lam (copy P Z b)
        let Wb := scalarPath (signedDensity φ) lam b
        let v := W t - Wb t
        Confined (StripTimes.width α l) v ∧
          ContDiff ℝ (8:ℕ) v ∧ PlaneBound 8 v (StripTimes.q l ^ K) := by
  obtain ⟨C,_,hc⟩ := difference_estimate h he he' 7 hB
  filter_upwards [StripTimes.tendsto_q.eventually_ge_atTop C] with l hq
  intro I Z b lam t P r L A Ab ho hr ht hL hl hR hR' hZ hb hf hg W Wb v
  obtain ⟨hs,hj⟩ := hc (lam := lam) A Ab ho hr ht hf hg
  have hw : 1 ≤ StripTimes.width α l := Real.one_le_exp_iff.mpr
    (mul_nonneg (div_nonneg (by linarith) (by norm_num)) (Real.sqrt_nonneg _))
  have hrw : PacketBudget.radius α 40 l ≤ StripTimes.width α l :=
    (Real.rpow_le_rpow_of_exponent_le hw
      (by linarith : 1-(α-1)/40 ≤ 1)).trans_eq (Real.rpow_one _)
  have hC := hq.trans (Real.self_le_rpow_of_one_le (StripTimes.q_ge_one l) hK)
  exact ⟨fun z hz => (confined A Ab (normalized h he') ho hr hL hl hR hR'
    hZ hb ht z hz).trans hrw,hs,fun i hi z => (hj i hi z).trans hC⟩

theorem material_bound {α d ν t M : ℝ} {O : Point → Point} {W : Path}
    (hm : 6 ≤ m) (hM : 0 ≤ M)
    (h : GlobalEnergy.SupBound 1 m
      (defect (Icc 0 S) ν O (EarlyKernel.Kd α d (W t)) W t) (Real.exp (-2000*M))) :
    JetBound R 6 (BareGlue.material α d ν O (W t) (time S W t)) (Real.exp (-240*M)) :=
  fun w hw x _ => (h w (hw.trans hm) x).trans (Real.exp_le_exp.mpr (by linarith))

end GsqgSingular.LateProfile.Plane
