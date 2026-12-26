/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszShiftLeading
public import GsqgSingular.BandSharp

@[expose] public section

/-!
# Line slope in the L² normalization used for the periodic shift
-/

noncomputable section
open Set MeasureTheory Real
open scoped RealInnerProductSpace Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Profile kc D Response Level edgeSlope tauSq)

variable {q R ε b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {v z : Space ν}

theorem lineSlope_scale (s : Scales q R ε) (p : Profile ε ν)
    (hb : 0 < b) (v : Space ν) (t : ℝ) :
    lineSlope ν q b (t • v) = t^2 * lineSlope ν q b v := by
  have he : (fun k => D ν q k 0 (t • v : Space ν)) = fun k => t^2 * D ν q k 0 v := by
    funext k
    rw [D,D,← Band.formOp_self s p,← Band.formOp_self s p,map_smul,real_inner_smul_left,
      real_inner_smul_right,sq,mul_assoc]
  have ht := lineSlope_derivative s p hb (t • v)
  rw [he] at ht
  exact ht.unique ((lineSlope_derivative s p hb v).const_mul (t^2))

theorem OriginVector.mean_ne (h : OriginVector ν q (kc ν q 0) v)
    (s : Scales q R ε) (p : Profile ε ν) : ⟪Band.e ν,v⟫ ≠ 0 := by
  intro hn
  have ht := Band.D_gap s p (Lp.memLp v)
    ⟨Band.kc_nonneg ν q 0,(Band.kc_lt s p le_rfl).le⟩ (le_refl 0)
  rw [Band.variance,Band.mean_space,Band.mass_space,h.D_zero s p,h.1,hn] at ht
  linarith only [ht,s.gap_large,Band.d_pos s.exponent]

theorem OriginVector.reduced_slope (h : OriginVector ν q (kc ν q 0) v)
    (s : Scales q R ε) (p : Profile ε ν) (hz : Response ν q (kc ν q 0) 0 v z) :
    let b := kc ν q 0
    0 < ⟪v,z⟫ ∧ 0 < edgeSlope ν q b v z ∧
    HasDerivWithinAt (fun k => tauSq ν q k 0) (-(edgeSlope ν q b v z)) (Iic b) b := by
  intro b
  have hb := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  have hne : v ≠ 0 := fun hv => by simpa only [hv,norm_zero,zero_ne_one] using h.1
  have hp := hz.positive s p hb le_rfl hne
  let t := ⟪Band.e ν,v⟫⁻¹
  have ht : t ≠ 0 := inv_ne_zero (h.mean_ne s p)
  have he : Level ν q b 0 0 (t • v) (t • z) := by
    refine ⟨le_rfl,?_,fun x => ?_,fun x => ?_⟩
    · rw [real_inner_smul_right,show t = ⟪Band.e ν,v⟫⁻¹ from rfl,
        inv_mul_cancel₀ (h.mean_ne s p)]
    · rw [← Band.formOp_inner s p,map_smul,real_inner_smul_left,Band.formOp_inner,hz x,
        real_inner_smul_left]
    rw [← Band.formOp_inner s p,map_smul,real_inner_smul_left,Band.formOp_inner,h.2.2 x,
      neg_zero,zero_mul,mul_zero]
  have hs : edgeSlope ν q b (t • v) (t • z) = edgeSlope ν q b v z := by
    change lineSlope ν q b (t • v)/⟪t • v,t • z⟫ = lineSlope ν q b v / ⟪v,z⟫
    rw [lineSlope_scale s p hb,real_inner_smul_left,real_inner_smul_right,← mul_assoc,
      ← sq,mul_div_mul_left _ _ (pow_ne_zero 2 ht)]
  have hd := Band.tauSq_left_derivative s p le_rfl (Band.Bstar_pos s p) he
  rw [hs] at hd
  exact ⟨hp,hd⟩

end GsqgSingular.Riesz
