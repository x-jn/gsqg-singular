/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandAnalytic
public import GsqgSingular.BandVariation

@[expose] public section

/-!
# Joint continuity of the phase rate and the inverse odd operator

At a fixed shear the squared phase rate extends continuously by zero
beyond the cutoff. The global shear estimate then gives joint
continuity. Inside the closed band at positive frequency, invertibility
of the odd operator gives analytic dependence of its inverse.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

variable {q R ε k h B b : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {z w : ℝ × ℝ}

def activeBand (ν : Measure ℝ) (q : ℝ) :=
  {z : ℝ × ℝ | 0 < z.1 ∧ 0 ≤ z.2 ∧ z.1 ≤ kc ν q z.2}

theorem activeBand_lt (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ activeBand ν q) :
    z.1 < R := hz.2.2.trans_lt (kc_lt s p hz.2.1)

theorem tauSq_shear_abs (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hb : 0 ≤ b) (hB : 0 ≤ B) :
    |tauSq ν q k b - tauSq ν q k B| ≤ shearBound q R * |b-B| := by
  rcases le_total b B with hl|hl
  · rw [abs_sub_comm,abs_sub_comm b B,abs_of_nonneg (sub_nonneg.mpr hl)]
    exact tauSq_shear s p hk hb hl
  rw [abs_of_nonneg (sub_nonneg.mpr hl)]
  exact tauSq_shear s p hk hB hl

private theorem tauSq_at_frequency (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hc : k ≤ kc ν q B) :
    ContinuousAt (fun u => tauSq ν q u B) k := by
  let g (u : ℝ) := min u (kc ν q B)
  have hg : Continuous g := continuous_id.min continuous_const
  have he : g k = k := min_eq_left hc
  have hlim : Tendsto g (𝓝 k) (𝓝[Icc (k/2) (kc ν q B)] k) := by
    have h₀ := hg.tendsto k
    rw [he] at h₀
    refine tendsto_nhdsWithin_iff.mpr ⟨h₀,?_⟩
    filter_upwards [Ioi_mem_nhds (half_lt_self hk)] with h hh
    exact ⟨le_min (mem_Ioi.mp hh).le ((half_lt_self hk).le.trans hc),min_le_right _ _⟩
  have ht := (tauSq_continuous s p (half_pos hk) hB k ⟨(half_lt_self hk).le,hc⟩).tendsto
  refine (ht.comp hlim).congr' ?_
  filter_upwards [Ioi_mem_nhds hk] with h hh
  change tauSq ν q (min h (kc ν q B)) B = tauSq ν q h B
  rcases le_total h (kc ν q B) with hl|hl
  · rw [min_eq_left hl]
  rw [min_eq_right hl,tauSq_stable s p (hk.trans_le hc) hB le_rfl,
    tauSq_stable s p (mem_Ioi.mp hh) hB hl]

theorem tauSq_joint_continuousOn (s : Scales q R ε) (p : Profile ε ν) :
    ContinuousOn (fun z : ℝ × ℝ => tauSq ν q z.1 z.2) (activeBand ν q) := by
  intro z hz
  let F (w : ℝ × ℝ) := tauSq ν q w.1 w.2
  let G (w : ℝ × ℝ) := tauSq ν q w.1 z.2
  let l := 𝓝[activeBand ν q] z
  have hg : Tendsto G l (𝓝 (F z)) :=
    (tauSq_at_frequency s p hz.1 hz.2.1 hz.2.2).tendsto.comp
      continuous_fst.continuousWithinAt.tendsto
  have hu : Tendsto (fun w : ℝ × ℝ => shearBound q R * |w.2-z.2|) l (𝓝 0) := by
    have hc : Continuous (fun w : ℝ × ℝ => shearBound q R * |w.2-z.2|) := by fun_prop
    simpa only [sub_self,abs_zero,mul_zero] using
      (hc.continuousWithinAt (s := activeBand ν q) (x := z)).tendsto
  have hd : Tendsto (fun w => F w - G w) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hu
    filter_upwards [self_mem_nhdsWithin] with w hw
    rw [Real.norm_eq_abs]
    exact tauSq_shear_abs s p hw.1 hw.2.1 hz.2.1
  change Tendsto F l (𝓝 (F z))
  simpa only [sub_add_cancel,zero_add] using hd.add hg

/-- This inverse is used only after proving the odd block is a unit. -/
def oddInverse (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) : Space ν →L[ℝ] Space ν :=
  Ring.inverse (formOp s p z.1 z.2 0)

theorem odd_isUnit (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) : IsUnit (formOp s p k B 0) := by
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro x y h
    by_contra hn
    have he := weak_K_pos s p hk hB (sub_ne_zero.mpr hn)
    rw [← formOp_inner s p,map_sub,h,sub_self,inner_zero_left] at he
    exact (lt_irrefl _) he
  · intro x
    obtain ⟨y,hy⟩ := response_exists s p hk hr hB x
    exact ⟨y,ext_inner_right ℝ fun w => by rw [formOp_inner,hy w]⟩

theorem oddInverse_analyticAt (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) : AnalyticAt ℝ (oddInverse s p) z := by
  have hu := odd_isUnit s p hz.1 (activeBand_lt s p hz).le hz.2.1
  have hi : AnalyticAt ℝ Ring.inverse (formOp s p z.1 z.2 0) :=
    analyticAt_inverse hu.unit
  exact hi.comp (f := fun w : ℝ × ℝ => formOp s p w.1 w.2 0) (x := z)
    (formOp_joint_analyticAt s p ⟨le_rfl,by norm_num⟩ hz.1)

theorem oddInverse_response (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) (x : Space ν) :
    Response ν q z.1 z.2 x (oddInverse s p z x) := by
  have hu := odd_isUnit s p hz.1 (activeBand_lt s p hz).le hz.2.1
  have he : formOp s p z.1 z.2 0 (oddInverse s p z x) = x :=
    congrArg (fun T : Space ν →L[ℝ] Space ν => T x) (Ring.mul_inverse_cancel _ hu)
  intro y
  rw [← formOp_inner s p,he]

theorem Response.eq_inverse {x y : Space ν} (hy : Response ν q z.1 z.2 x y)
    (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ activeBand ν q) :
    y = oddInverse s p z x := by
  have hu := odd_isUnit s p hz.1 (activeBand_lt s p hz).le hz.2.1
  apply (ContinuousLinearMap.isUnit_iff_bijective.mp hu).1
  apply ext_inner_right ℝ
  intro v
  rw [formOp_inner,formOp_inner,hy v,oddInverse_response s p hz x v]

theorem oddInverse_symm (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) (x y : Space ν) :
    ⟪oddInverse s p z x,y⟫_ℝ = ⟪x,oddInverse s p z y⟫_ℝ := by
  rw [real_inner_comm,← oddInverse_response s p hz y,← oddInverse_response s p hz x,
    weak_symm]

theorem oddInverse_nonneg (s : Scales q R ε) (p : Profile ε ν)
    (hz : z ∈ activeBand ν q) (x : Space ν) : 0 ≤ ⟪x,oddInverse s p z x⟫_ℝ := by
  by_cases hx : x = 0
  · simp [hx]
  exact ((oddInverse_response s p hz x).positive s p hz.1 hz.2.1 hx).le

end GsqgSingular.Band
