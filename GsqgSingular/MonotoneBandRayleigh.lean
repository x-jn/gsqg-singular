/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandEigen

@[expose] public section

/-!
# Rayleigh derivative on the simple ground branch

The secant identity eliminates derivatives of the eigenvectors. Its
limit applies at the sides of the parameter rectangle as well.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {U : Set ℝ} {t : ℝ} {A : ℝ → E →L[ℝ] E} {D : E →L[ℝ] E} {V : ℝ → E}

theorem inner_slope_tendsto (hA : HasDerivAt A D t) (hV : ContinuousWithinAt V U t)
    (w : E) :
    Tendsto (fun b => ⟪_root_.slope A t b (V b),w⟫_ℝ)
      (𝓝[U \ {t}] t) (𝓝 ⟪D (V t),w⟫_ℝ) := by
  have hd := hA.tendsto_slope.mono_left
    (nhdsWithin_mono t (show U \ {t} ⊆ {t}ᶜ from fun _ hb => hb.2))
  have hc : Continuous (fun z : (E →L[ℝ] E) × E => ⟪z.1 z.2,w⟫_ℝ) :=
    (continuous_fst.clm_apply continuous_snd).inner continuous_const
  exact (hc.tendsto (D,V t)).comp (hd.prodMk_nhds (hV.mono sdiff_subset).tendsto)

theorem eigenvalue_hasDerivWithinAt {M : ℝ → ℝ}
    (hA : HasDerivAt A D t) (hV : ContinuousWithinAt V U t) (hv : V t ≠ 0)
    (hr : ∀ b ∈ U, A b (V b) = M b • V b)
    (hl : ∀ v, ⟪A t v,V t⟫_ℝ = M t * ⟪v,V t⟫_ℝ) :
    HasDerivWithinAt M (⟪V t,D (V t)⟫_ℝ / ‖V t‖ ^ 2) U t := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hd : Tendsto (fun b => ⟪V b,V t⟫_ℝ) (𝓝[U \ {t}] t) (𝓝 (‖V t‖ ^ 2)) := by
    have hc : Continuous (fun w => ⟪w,V t⟫_ℝ) := continuous_id.inner continuous_const
    rw [← real_inner_self_eq_norm_sq]
    exact (hc.tendsto _).comp (hV.mono sdiff_subset).tendsto
  rw [hasDerivWithinAt_iff_tendsto_slope,real_inner_comm]
  refine ((inner_slope_tendsto hA hV (V t)).div hd hp.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin,hd.eventually (Ioi_mem_nhds hp)] with b hb hb'
  rw [Pi.div_apply,div_eq_iff (mem_Ioi.mp hb').ne',slope_def_module,smul_apply,sub_apply,
    real_inner_smul_left,inner_sub_left,hr b hb.1,real_inner_smul_left,hl,slope_def_field]
  ring

end Hilbert

variable {q R ε k B : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν]

def rayleighDerivative (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ)
    (T : Space ν →L[ℝ] Space ν) :=
  ⟪groundVector s p z,T (groundVector s p z)⟫_ℝ / ‖groundVector s p z‖ ^ 2

theorem m_hasDerivWithinAt_path (s : Scales q R ε) (p : Profile ε ν)
    {z : ℝ → ℝ × ℝ} {U : Set ℝ} {t : ℝ} {T : Space ν →L[ℝ] Space ν}
    (ht : t ∈ U) (hz : MapsTo z U (rectangle q R)) (hc : ContinuousWithinAt z U t)
    (hA : HasDerivAt (fun b => formOp s p (z b).1 (z b).2 2) T t) :
    HasDerivWithinAt (fun b => m ν q (z b).1 (z b).2) (rayleighDerivative s p (z t) T)
      U t := by
  refine eigenvalue_hasDerivWithinAt (V := fun b => groundVector s p (z b)) hA
    ((groundVector_continuousOn s p _ (hz ht)).comp hc hz) (groundVector_ne s p (hz ht))
    (fun _ hb => groundVector_eigen s p (hz hb)) ?_
  intro v
  rw [real_inner_comm,groundVector_inner s p (hz ht),real_inner_comm]

theorem m_frequency_hasDerivWithinAt (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Ioc 0 R) (hB : B ∈ Icc 0 (4 * d q)) :
    HasDerivWithinAt (fun h => m ν q h B)
      (rayleighDerivative s p (k,B) (deriv (fun h => formOp s p h B 2) k)) (Icc 0 R) k :=
  m_hasDerivWithinAt_path s p (z := fun h => (h,B)) ⟨hk.1.le,hk.2⟩
    (fun _ hh => ⟨hh,hB⟩) (continuousWithinAt_id.prodMk continuousWithinAt_const)
    (formOp_differentiableAt s p ⟨by norm_num,le_rfl⟩ hk.1 B).hasDerivAt

theorem m_shear_hasDerivWithinAt (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : B ∈ Icc 0 (4 * d q)) :
    HasDerivWithinAt (fun b => m ν q k b)
      (Y ν (groundVector s p (k,B)) / ‖groundVector s p (k,B)‖ ^ 2) (Icc 0 (4 * d q)) B := by
  rw [← shearOp_self s p]
  exact m_hasDerivWithinAt_path s p (z := fun b => (k,b)) hB (fun _ hb => ⟨hk,hb⟩)
    (continuousWithinAt_const.prodMk continuousWithinAt_id)
    (formOp_hasDerivAt_shear s p k B 2)

theorem m_shear_deriv_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : B ∈ Icc 0 (4 * d q)) :
    Y ν (groundVector s p (k,B)) / ‖groundVector s p (k,B)‖ ^ 2 ∈ Icc (3/4:ℝ) (5/4) := by
  have hp := sq_pos_of_pos (norm_pos_iff.mpr (groundVector_ne s p (z := (k,B)) ⟨hk,hB⟩))
  have h := Y_bounds s p (Lp.memLp (groundVector s p (k,B)))
  rw [mass_space] at h
  exact ⟨(le_div_iff₀ hp).mpr h.1,(div_le_iff₀ hp).mpr h.2⟩

theorem m_frequency_deriv_bounds (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Ioc 0 R) (hB : B ∈ Icc 0 (4 * d q)) :
    rayleighDerivative s p (k,B) (deriv (fun h => formOp s p h B 2) k) ∈
      Icc (slope q R * (q * k ^ (q-1))) (2 * L q 1 0 * (q * k ^ (q-1))) := by
  have hn : Icc 0 R \ {k} ∈ 𝓝[<] k := by
    filter_upwards [Ico_mem_nhdsLT hk.1] with h hh
    exact ⟨⟨hh.1,hh.2.le.trans hk.2⟩,hh.2.ne⟩
  have hl := (hasDerivWithinAt_iff_tendsto_slope.mp
    (m_frequency_hasDerivWithinAt s p hk hB)).mono_left (nhdsWithin_le_of_mem hn)
  have hg : HasDerivAt (fun x : ℝ => x ^ q) (q * k ^ (q-1)) k :=
    hasDerivAt_rpow_const (Or.inl hk.1.ne')
  have hu := hg.tendsto_slope.mono_left (nhdsLT_le_nhdsNE k)
  let f (h : ℝ) := m ν q h B
  let g (h : ℝ) := h ^ q
  have hi : ∀ᶠ h in 𝓝[<] k, slope q R * _root_.slope g k h ≤ _root_.slope f k h ∧
      _root_.slope f k h ≤ 2 * L q 1 0 * _root_.slope g k h := by
    filter_upwards [Ico_mem_nhdsLT hk.1] with h hh
    have hd := (sub_pos.mpr hh.2).le
    rw [slope_comm g,slope_comm f,slope_def_field,slope_def_field,
      mul_div_assoc',mul_div_assoc' (2 * L q 1 0)]
    have he := m_frequency s p hB hh.1 hh.2.le hk.2
    exact ⟨div_le_div_of_nonneg_right he.1 hd,div_le_div_of_nonneg_right he.2 hd⟩
  exact ⟨le_of_tendsto_of_tendsto (hu.const_mul _) hl (hi.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hl (hu.const_mul _) (hi.mono fun _ h => h.2)⟩

end GsqgSingular.Band
