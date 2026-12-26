/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszCountPhysical
public import GsqgSingular.RieszZeta

@[expose] public section

/-!
# The physical scalar mode count at the continuous periodic threshold

All nonzero horizontal blocks are classified by one threshold. The
root is defined at fixed period on a continuous frequency interval.
Its expansion is measured in the vertical period L, independently of
the spacing 2π/L of the actual Fourier blocks.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump Space density kc)

variable {α L δ ε b c d D a R e : ℝ} {φ : ℝ → ℝ}

theorem signedBlocks.relabel (h : signedBlocks φ α L δ b e d D)
    (hδ : 0 < δ) (he : ∀ n : ℕ, 0 < n → (δ*n < e ↔ δ*n < c)) :
    signedBlocks φ α L δ b c d D := by
  intro n hn
  obtain ⟨S,hs,hb⟩ := h n hn
  have ht := he _ (Int.natAbs_pos.mpr hn)
  have ha : δ*(n.natAbs:ℝ) = |δ*n| := by
    rw [← Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,abs_mul,abs_of_pos hδ]
  rw [ha] at ht
  exact ⟨S,hs,hb.1,fun hh => hb.2.1 (le_of_not_gt fun h => hh.not_gt (ht.mp h)),
    fun hh => hb.2.2 (ht.mpr hh)⟩

theorem strict_shift (α : ℝ) {C t : ℝ} (ht : 0 < t) :
    ∀ᶠ L : ℝ in atTop, ∀ b c : ℝ, |c-(b+t*L^(-(α+1)))| ≤ C*L^(-(α+3)) → b < c := by
  have hh := (tendsto_rpow_neg_atTop (show (0:ℝ) < 2 by norm_num)).const_mul C
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds ht),eventually_gt_atTop 0] with L h hL
  intro b c hc
  have he := mul_lt_mul_of_pos_right h (rpow_pos_of_pos hL (-(α+1)))
  rw [mul_assoc,← rpow_add hL,show -(2:ℝ)+ -(α+1) = -(α+3) by ring] at he
  linarith only [he,(abs_le.mp hc).1]

theorem physical_count_expansion (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let ν := density φ
    let b := kc ν (α-1) 0
    0 < b ∧ ∃ v : Space ν, OriginVector ν (α-1) b v ∧
    0 < deriv (fun k => Band.m ν (α-1) k 0) b ∧ 0 < leadingShift ν (α-1) b v ∧
    ∃ (C d D : ℝ), 0 < C ∧ 0 < d ∧ 0 < D ∧
      ∀ᶠ L : ℝ in atTop,
      let δ := 2*π/L
      let f := steadyScalar φ α L δ
      let u := steadyVelocity φ α L δ
      0 < δ ∧ δ*L = 2*π ∧ mean f = 0 ∧ Function.Even f ∧
      (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
      0 < (fderiv ℝ u 0 (0,1)).1 ∧
      ∃ c > b, Edge ν α (b/2) R L c ∧
        |c-(b+leadingShift ν (α-1) b v*L^(-(α+1)))| ≤ C*L^(-(α+3)) ∧
        signedBlocks φ α L δ b c d D ∧
        Module.Finite ℝ (fieldSpan α f u) ∧
        Module.finrank ℝ (fieldSpan α f u) = 2*latticeCount c δ := by
  intro ν b
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  obtain ⟨v,hv⟩ := origin_exists s p.profile
  have ht := hv.leading_pos s p.profile
  have hd' := hv.slope s p.profile
  obtain ⟨_,d,D,_,hd,hD,h⟩ := scalar_lattice ha hu s p
  let C := expansionPrice ν α (b/2) R v
  refine ⟨hb,v,hv,hd'.2.deriv.symm ▸ hd'.1,ht,C,d,D,hv.price_pos s p.profile _,hd,hD,?_⟩
  have ha' := half_pos hb
  have hb' := half_lt_self hb
  filter_upwards [h,eventually_gt_atTop (10*π),positive_shear ha hu s p,
    period_shift ha hu s p ha' hb' hv,strict_shift (C:=C) α ht,
    edge_lattice ha hu s p ha' hb'] with L hl hL hβ he hstr hlat
  intro δ f u
  have hL' : 10 < L := by linarith [two_le_pi]
  have hδ : 0 < δ := div_pos two_pi_pos (by linarith)
  have hper : δ*L = 2*π := div_mul_cancel₀ _ (by linarith)
  obtain ⟨c,hc,hw⟩ := he
  have hcb : b < c := hstr b c hw
  obtain ⟨e,_,_,het,hes⟩ := hl δ hδ hper
  have hgt := hlat δ hδ hper c hc
  have hs := signedBlocks.relabel hes hδ (fun n hn => (het n hn).symm.trans (hgt n hn))
  obtain ⟨S,hS,_⟩ := signedBlocks.positive hs hδ
  refine ⟨hδ,hper,steady_mean hL' hδ hper s.thin p,steady_even _ _ _ _,
    fun T hT => steady_solves ha hu hL' hδ hper s.thin p hT,?_,c,hcb,hc,hw,hs,
    fieldSpan_dimension ha hu hL hδ hper s p (hb.trans hcb) (fun n hn => (hgt n hn).mpr) hS⟩
  unfold u
  rw [steady_matrix ha hu hL hδ hper s p]
  simp only [mul_one]
  exact (half_pos (Band.beta_pos s p.profile)).trans hβ

end GsqgSingular.Riesz
