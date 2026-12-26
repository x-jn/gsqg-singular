/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandAction

@[expose] public section

/-!
# The original shear and direct/reflected interaction

Here U is the convolution of the odd profile derivative with the
zero-frequency kernel. On the positive strip the full action is
(U + By) f minus the direct/reflected interaction. The two terms
are separately integrable on almost every row.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {q R ε k B η : ℝ} {ν : Measure ℝ} {f : ℝ → ℝ}

def U (ν : Measure ℝ) (q y : ℝ) :=
  ∫ z, base q |y-z| - base q |y+z| ∂ν

def T (ν : Measure ℝ) (q k η : ℝ) (f : ℝ → ℝ) (y : ℝ) :=
  ∫ z, kernel q k η (y,z) * f z ∂ν

theorem U_odd (ν : Measure ℝ) (q y : ℝ) : U ν q (-y) = -U ν q y := by
  rw [U,U,← integral_neg]
  exact integral_congr_ae (Eventually.of_forall fun z => by
    dsimp only
    rw [show -y-z = -(y+z) by ring,show -y+z = -(y-z) by ring,abs_neg,abs_neg,neg_sub])

variable [IsProbabilityMeasure ν]

theorem shear_strip (s : Scales q R ε) (p : Profile ε ν) {y : ℝ} (hy : y ∈ I ε) :
    Integrable (fun z => base q |y-z| - base q (y+z)) ν ∧
    U ν q y = ∫ z, base q |y-z| - base q (y+z) ∂ν := by
  obtain ⟨M,hM⟩ := row_bound s p
  have hr : ∀ᵐ z ∂ν, 1 ≤ y+z := p.strip.mono fun z hz =>
    (s.geom (w := (y,z)) ⟨hy,hz⟩).2.2.1
  have hi : Integrable (fun z => base q (y+z)) ν := by
    have hm : AEStronglyMeasurable (fun z => base q (y+z)) ν :=
      ((base_measurable q).comp (measurable_const.add measurable_id)).aestronglyMeasurable
    refine (integrable_const (d q)).mono' hm ?_
    filter_upwards [hr] with z hz
    rw [Real.norm_of_nonneg (base_nonneg s.exponent (zero_le_one.trans hz))]
    exact base_upper s.exponent hz
  refine ⟨(hM y hy).1.sub hi,integral_congr_ae ?_⟩
  filter_upwards [hr] with z hz
  rw [abs_of_nonneg (zero_le_one.trans hz)]

theorem shear_gap (s : Scales q R ε) (p : Profile ε ν) {y : ℝ} (hy : y ∈ I ε) :
    gap q R ≤ U ν q y := by
  obtain ⟨hi,he⟩ := shear_strip s p hy
  have hd : ∀ᵐ z ∂ν, y ≠ z := by
    rw [ae_iff]
    change ν {z : ℝ | ¬ y ≠ z} = 0
    rw [show {z : ℝ | ¬ y ≠ z} = {y} by ext z; simp [eq_comm]]
    exact p.null_singleton _
  have h := integral_mono_ae (integrable_const (gap q R)) hi (by
    filter_upwards [hd,p.strip] with z hz hz'
    obtain ⟨ha,_,hr,_⟩ := s.geom (w := (y,z)) ⟨hy,hz'⟩
    have hp := abs_pos.mpr (sub_ne_zero.mpr hz)
    have hr' : 0 < y+z := zero_lt_one.trans_le hr
    have hh := s.close ⟨le_rfl,s.Rpos.le⟩ hp ha (show 1 ≤ y+z from hr)
    rwa [G,G,ite_eq_right hp.ne',ite_eq_right hr'.ne',L_zero,L_zero,sub_zero,sub_zero] at hh)
  simpa only [he,integral_const,probReal_univ,one_smul] using h

theorem weight_integral (s : Scales q R ε) (p : Profile ε ν) (B : ℝ)
    {y : ℝ} (hy : y ∈ I ε) :
    Integrable (fun z => weight q B (y,z)) ν ∧
    (∫ z, weight q B (y,z) ∂ν) = U ν q y + B*y := by
  obtain ⟨hi,he⟩ := shear_strip s p hy
  have hw : (fun z => weight q B (y,z)) =
      fun z => (base q |y-z| - base q (y+z)) + B*y := by
    funext z
    dsimp only [weight,a,r]
    ring
  rw [hw,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul,he]
  exact ⟨hi.add (integrable_const _),rfl⟩

theorem action_split (s : Scales q R ε) (p : Profile ε ν) (hf : MemLp f 2 ν) (k B η : ℝ) :
    ∀ᵐ y ∂ν, Integrable (fun z => kernel q k η (y,z) * f z) ν ∧
    action ν q k B η f y = (U ν q y + B*y) * f y - T ν q k η f y := by
  filter_upwards [p.strip,(action_rows s p hf k B η).prod_right_ae] with y hy hi
  obtain ⟨hw,he⟩ := weight_integral s p B hy
  have hk : Integrable (fun z => kernel q k η (y,z) * f z) ν := by
    refine ((hw.mul_const (f y)).sub hi).congr (Eventually.of_forall fun z => ?_)
    simp only [Pi.sub_apply,row,sub_sub_cancel]
  refine ⟨hk,?_⟩
  dsimp only [action,row,T]
  rw [integral_sub (hw.mul_const _) hk,integral_mul_const,he]

theorem action_memLp (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ) (x : Space ν) :
    MemLp (action ν q k B η x) 2 ν := by
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B η
  let z := InnerProductSpace.continuousLinearMapOfBilin (𝕜 := ℝ) A x
  have h (y) : weak ν q k B η x y = 1 * ⟪z,y⟫_ℝ := by
    unfold z
    rw [one_mul,weak_eq hs hA,InnerProductSpace.continuousLinearMapOfBilin_apply]
  have he := action_of_weak s p h
  simp only [one_mul] at he
  exact MemLp.ae_eq he.symm (Lp.memLp z)

end GsqgSingular.Band
