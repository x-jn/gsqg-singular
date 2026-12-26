/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszWeak
public import GsqgSingular.RieszMoving

@[expose] public section

/-!
# Row inequalities for the actual even and odd operators

The odd kernel is positive, and its deficit relative to the shear is
uniformly positive away from zero frequency. For the even kernel the
same holds after subtracting one constant kernel of rank one.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile Bump density floorK d)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {α q R ε a k b v L : ℝ} {w : ℝ × ℝ}

def rankCost (q : ℝ) := 5*d q/2
def rowCeiling (q R : ℝ) := 3*d q + Band.L q R 0
theorem rankCost_pos (hq : q ∈ Ioo (0:ℝ) 1) : 0 < rankCost q := by
  have hd := Band.d_pos hq
  unfold rankCost
  positivity
theorem rowCeiling_pos (hq : q ∈ Ioo (0:ℝ) 1) (R : ℝ) : 0 < rowCeiling q R :=
  add_pos_of_pos_of_nonneg (mul_pos (by norm_num) (Band.d_pos hq)) (Band.L_nonneg hq _ _)

theorem line_row_bounds (s : Scales q R ε) (ha : 0 < a) (hk : k ∈ Icc a R)
    (hw : w.1 ∈ Band.I ε ∧ w.2 ∈ Band.I ε) (hd : w.1 ≠ w.2) :
    3*d q ≤ Band.kernel q k 0 w ∧ 3*d q ≤ Band.kernel q k 2 w ∧
    floorK q R a ≤ pair q w.2 w.1 - Band.kernel q k 0 w ∧
    pair q w.2 w.1 - Band.kernel q k 2 w ∈ Icc (-2*d q) (Band.L q R 0) := by
  obtain ⟨hε,h₁,h₂,h₃⟩ := s.geom hw
  have hp : 0 < Band.a w := abs_pos.mpr (sub_ne_zero.mpr hd)
  have hr : 0 < Band.r w := zero_lt_one.trans_le h₂
  have hk' := ha.trans_le hk.1
  have hi := s.gap_large.trans (s.close ⟨hk'.le,hk.2⟩ hp hε h₂)
  have hg := Band.G_nonneg s.exponent k hr
  have hb := (Band.G_le_base s.exponent k hr).trans (Band.base_upper s.exponent h₂)
  have hl := Band.odd_lower s.exponent s.Rpos le_rfl hk'.le hk.2 hp.le h₁ h₂
  rw [Band.oddDiff,Band.L_zero,Band.L_zero,sub_zero,sub_zero,zero_pow (by decide : 2 ≠ 0),
    sub_zero] at hl
  have hv : floorK q R a ≤ Band.L q k (Band.a w)-Band.L q k (Band.r w) :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.le hk.1 2)
      (Band.oddLow_pos s.exponent s.Rpos).le).trans hl
  have hj := (Band.L_anti s.exponent k le_rfl hp.le).trans
    (Band.L_mono s.exponent hk'.le hk.2 0)
  have he : pair q w.2 w.1 - Band.kernel q k 0 w =
      Band.L q k (Band.a w)-Band.L q k (Band.r w) := by
    have hh : |w.1+w.2| = Band.r w := abs_of_pos hr
    rw [pair,hh,Band.kernel,Band.G,ite_eq_right hp.ne',Band.G,ite_eq_right hr.ne']
    unfold Band.a
    ring
  unfold Band.kernel at he ⊢
  exact ⟨by linarith only [hi],by linarith only [hi,hg],hv.trans_eq he.symm,
    by linarith only [he,hb,hv,Band.floorK_pos s ha],
    by linarith only [he,hg,hj,Band.L_nonneg s.exponent k (Band.r w)]⟩

def RowGap (ν : Measure ℝ) (α L k η c r C : ℝ) : Prop :=
  ∀ᵐ t ∂ν, ∀ᵐ z ∂ν,
    c ≤ periodicPair α L k η (t,z) ∧
    pair (α-1) z t + shearError ν α L t - (periodicPair α L k η (t,z)-c) ∈ Icc r C

theorem periodic_rows (s : Scales (α-1) R ε) (p : Profile ε ν) (ha : 0 < a)
    (hk : k ∈ Icc a R)
    (h₀ : Small ν (shearError ν α L) (imageKernel α L k 0) b)
    (h₂ : Small ν (shearError ν α L) (imageKernel α L k 2) b)
    (hd : 8*b ≤ d (α-1)) (hK : 4*b ≤ floorK (α-1) R a) :
    RowGap ν α L k 0 0 (floorK (α-1) R a/2) (rowCeiling (α-1) R) ∧
    RowGap ν α L k 2 (rankCost (α-1)) (d (α-1)/4) (rowCeiling (α-1) R) := by
  have h := Band.d_pos s.exponent
  have hv : ∀ᵐ t ∂ν, ∀ᵐ z ∂ν,
      (0 ≤ periodicPair α L k 0 (t,z) ∧
      pair (α-1) z t + shearError ν α L t - (periodicPair α L k 0 (t,z)-0) ∈
        Icc (floorK (α-1) R a/2) (rowCeiling (α-1) R)) ∧
      (rankCost (α-1) ≤ periodicPair α L k 2 (t,z) ∧
      pair (α-1) z t + shearError ν α L t - (periodicPair α L k 2 (t,z)-rankCost (α-1)) ∈
        Icc (d (α-1)/4) (rowCeiling (α-1) R)) := by
    filter_upwards [h₀.diag_le,Measure.ae_ae_of_ae_prod p.pairs,
      Measure.ae_ae_of_ae_prod p.separated,Measure.ae_ae_of_ae_prod h₀.ker_le,
      Measure.ae_ae_of_ae_prod h₂.ker_le] with t ht hp hs h₁ h₃
    filter_upwards [hp,hs,h₁,h₃] with z hw hz h₁' h₃'
    have hr : 0 < Band.r (t,z) := zero_lt_one.trans_le (s.geom hw).2.2.1
    have hk' := ha.trans_le hk.1
    obtain ⟨hl,hl',hj,hj₁,hj₂⟩ := line_row_bounds s ha hk (w:=(t,z)) hw hz
    have ho : pair (α-1) z t - Band.kernel (α-1) k 0 (t,z) ≤ Band.L (α-1) R 0 := by
      have hm := Band.L_nonneg s.exponent k (Band.r (t,z))
      have hh := (Band.L_anti s.exponent k le_rfl (Band.a_nonneg (t,z))).trans
        (Band.L_mono s.exponent hk'.le hk.2 0)
      have he : 0 < Band.a (t,z) := abs_pos.mpr (sub_ne_zero.mpr hz)
      rw [pair,show |t+z| = Band.r (t,z) by exact abs_of_pos hr,
        Band.kernel,Band.G,ite_eq_right he.ne',Band.G,ite_eq_right hr.ne']
      change Band.base (α-1) (Band.a (t,z)) - _ - _ ≤ _
      linarith only [hm,hh]
    simp only [Real.norm_eq_abs,abs_le] at ht h₁' h₃'
    rw [periodicPair_eq hk' _ _ _ _ hr.le,periodicPair_eq hk' _ _ _ _ hr.le]
    simp only [rankCost,rowCeiling,mem_Icc]
    exact ⟨⟨by linarith only [hl,hd,h,h₁'.1],by linarith only [hj,hK,ht.1,h₁'.2],
        by linarith only [ho,ht.2,h₁'.1,hd,h]⟩,
      by linarith only [hl',hd,h,h₃'.1],by linarith only [hj₁,hd,ht.1,h₃'.2],
        by linarith only [hj₂,hd,ht.2,h₃'.1,h]⟩
  exact ⟨hv.mono fun _ ht => ht.mono fun _ hz => hz.1,
    hv.mono fun _ ht => ht.mono fun _ hz => hz.2⟩

end GsqgSingular.Riesz
