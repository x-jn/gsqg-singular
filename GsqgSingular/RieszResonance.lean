/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszFullCount

@[expose] public section

/-!
# A neutral line frequency becomes unstable at every large resonance

Fix the plane threshold b exactly and set the physical strip width to
b/n. The real unstable dimension is 2n. The last two directions arise
from the strict upward correction of the periodic threshold.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc)

variable {α L δ ε b c R : ℝ} {φ : ℝ → ℝ} {n : ℕ}

theorem resonance_count (hn : 0 < n) (hδ : 0 < δ) (hper : δ*n = b)
    (hc : b < c) (hw : c < b+δ) : latticeCount c δ = n := by
  have h₁ := (latticeCount_iff hδ hn).mp (hper.trans_lt hc)
  have h₂ : ¬ n+1 ≤ latticeCount c δ := by
    rw [← latticeCount_iff hδ (Nat.succ_pos n),Nat.cast_succ,mul_add,mul_one,hper]
    exact hw.not_gt
  omega

theorem strict_width (ha : 1 < α) (W : ℝ) :
    ∀ᶠ L : ℝ in atTop, W*L^(-(α+1)) < 2*π/L := by
  have hh := (tendsto_rpow_neg_atTop (show 0 < α by linarith)).const_mul W
  rw [mul_zero] at hh
  filter_upwards [hh.eventually (gt_mem_nhds two_pi_pos),eventually_gt_atTop 0] with L h hL
  have he : L^(-(α+1))*L = L^(-α) := by
    conv_lhs => rhs; rw [← Real.rpow_one L]
    rw [← Real.rpow_add hL,show -(α+1)+1 = -α by ring]
  rw [lt_div_iff₀ hL,mul_assoc,he]
  exact h

theorem resonant_lattice (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let ν := density φ
    let b := kc ν (α-1) 0
    ∀ᶠ n : ℕ in atTop,
      let L := movingLength n b
      let δ := b/n
      let f := steadyScalar φ α L δ
      let u := steadyVelocity φ α L δ
      0 < n ∧ 0 < δ ∧ δ*L = 2*π ∧ mean f = 0 ∧ Function.Even f ∧
      (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
      0 < (fderiv ℝ u 0 (0,1)).1 ∧
      Growing ν (periodicWeak ν α L b) ∧
      Module.Finite ℝ (fieldSpan α f u) ∧
      Module.finrank ℝ (fieldSpan α f u) = 2*n := by
  intro ν b
  obtain ⟨hb,_,_,_,_,_,_,_,_,_,_,h⟩ := physical_count_expansion ha hu s p
  have ha' := half_pos hb
  have hb' := half_lt_self hb
  have hl := (h.and (fixed_images ha hu ha' s.Rpos)).and
    ((strict_width ha (widthPrice α R)).and (edge_lattice ha hu s p ha' hb'))
  have ht : Tendsto (fun n : ℕ => movingLength n b) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop two_pi_pos).atTop_div_const hb
  filter_upwards [ht.eventually hl,
    (tendsto_natCast_atTop_atTop (R:=ℝ)).eventually (eventually_gt_atTop (5*b))]
    with n h₀ hn
  intro L δ f u
  obtain ⟨hn',hδ,_,hL,hper,he⟩ := movingLength_facts hb hn
  rw [Int.cast_natCast] at he
  have hL' : 0 < L := by exact (by positivity : 0 < 10*π).trans hL
  have hδ' : 2*π/L = δ := ((eq_div_iff hL'.ne').mpr hper).symm
  obtain ⟨⟨h,H⟩,hw,hedge⟩ := h₀
  dsimp only at h
  unfold L at hδ'
  rw [hδ'] at h
  obtain ⟨_,_,hm,hev,hsol,hβ,c,hc,hc',_,_,hfin,hd⟩ := h
  have hi := (abs_le.mp (hc'.width H ha hu s p hL ha')).2.trans_lt hw
  rw [hδ'] at hi
  have hcount := resonance_count hn' hδ he hc (by linarith only [hi])
  rw [hcount] at hd
  refine ⟨hn',hδ,hper,hm,hev,hsol,hβ,?_,hfin,hd⟩
  have hh := hedge δ hδ hper c hc' n hn'
  rw [he] at hh
  exact hh.mpr hc

end GsqgSingular.Riesz
