/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandRigidity

@[expose] public section

/-!
# Normalized growing and critical vectors

The two vectors ξ and η solve Kη = ξ and Dξ = -tη with
⟪ξ,η⟫ = 1, including t = 0 at a positive cutoff.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε k B t u : ℝ} {x y v w : Space ν}

structure Normalized (ν : Measure ℝ) [IsProbabilityMeasure ν] (q k B t : ℝ)
    (x y : Space ν) : Prop where
  nonneg : 0 ≤ t
  mean_pos : 0 < ⟪e ν,x⟫_ℝ
  pair : ⟪x,y⟫_ℝ = 1
  response : Response ν q k B x y
  eqn : ∀ z, weak ν q k B 2 x z = -t * ⟪y,z⟫_ℝ

theorem Level.pair_unique (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (hl' : Level ν q k B u v w) :
    t = u ∧ x = v ∧ y = w := by
  have he := hl.unique s p hk hB hl'
  subst u
  have h₁ : mean ν (x-v : Space ν) = 0 := by
    rw [mean_space,inner_sub_right,hl.mean_one,hl'.mean_one,sub_self]
  have hd := D_mean_zero s p (Lp.memLp (x-v)) hk.le hB h₁
  have hK := K_nonneg s p (Lp.memLp (y-w)) hk.le hB
  have h₂ : D ν q k B (x-v : Space ν) = -t * ⟪y-w,x-v⟫_ℝ := by
    obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
    rw [← D_self s p,weak_eq hs hA,Hilbert.sub_left,← weak_eq hs hA,
      ← weak_eq hs hA,hl.eqn,hl'.eqn,inner_sub_left,mul_sub]
  have h₃ : K ν q k B (y-w : Space ν) = ⟪y-w,x-v⟫_ℝ := by
    obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 0
    rw [← K_self s p,weak_eq hs hA,Hilbert.sub_left,← weak_eq hs hA,
      ← weak_eq hs hA,hl.response _,hl'.response _,real_inner_comm (x-v) (y-w),inner_sub_left]
  rw [h₃] at hK
  rw [h₂,mass_space] at hd
  have hd' : 0 < 3/4 * B + d q := by have := d_pos s.exponent; positivity
  have hx : x = v := by
    by_contra hn
    have hh := mul_pos hd' (sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn)))
    linarith only [hd,hh,mul_nonneg hl.nonneg hK]
  refine ⟨rfl,hx,?_⟩
  by_contra hn
  have hh := weak_K_pos s p hk hB (sub_ne_zero.mpr hn)
  rw [K_self s p,h₃,hx,sub_self,inner_zero_right] at hh
  exact (lt_irrefl _) hh

theorem Level.normalize (hl : Level ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) :
    Normalized ν q k B t ((√⟪x,y⟫_ℝ)⁻¹ • x) ((√⟪x,y⟫_ℝ)⁻¹ • y) := by
  have hp := hl.response.positive s p hk hB hl.nonzero
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
  obtain ⟨T,hs',hT⟩ := form_bilinear s p k B 0
  refine ⟨hl.nonneg,?_,?_,fun z => ?_,fun z => ?_⟩
  · rw [real_inner_smul_right,hl.mean_one,mul_one]
    positivity
  · rw [real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,inv_pow,
      sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']
  · rw [weak_eq hs' hT,Hilbert.smul_left,← weak_eq hs' hT,hl.response _,real_inner_smul_left]
  rw [weak_eq hs hA,Hilbert.smul_left,← weak_eq hs hA,hl.eqn,real_inner_smul_left,mul_left_comm]

theorem Normalized.mean_level (hn : Normalized ν q k B t x y)
    (s : Scales q R ε) (p : Profile ε ν) :
    Level ν q k B t ((⟪e ν,x⟫_ℝ)⁻¹ • x) ((⟪e ν,x⟫_ℝ)⁻¹ • y) := by
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
  obtain ⟨T,hs',hT⟩ := form_bilinear s p k B 0
  refine ⟨hn.nonneg,?_,fun z => ?_,fun z => ?_⟩
  · rw [real_inner_smul_right,inv_mul_cancel₀ hn.mean_pos.ne']
  · rw [weak_eq hs' hT,Hilbert.smul_left,← weak_eq hs' hT,hn.response _,real_inner_smul_left]
  rw [weak_eq hs hA,Hilbert.smul_left,← weak_eq hs hA,hn.eqn,real_inner_smul_left,mul_left_comm]

theorem Normalized.unique (hn : Normalized ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (hn' : Normalized ν q k B u v w) :
    t = u ∧ x = v ∧ y = w := by
  obtain ⟨ht,hx,hy⟩ := (hn.mean_level s p).pair_unique s p hk hB (hn'.mean_level s p)
  have he := congrArg₂ (fun a b : Space ν => ⟪a,b⟫_ℝ) hx hy
  rw [real_inner_smul_left,real_inner_smul_right,hn.pair,mul_one,← sq,
    real_inner_smul_left,real_inner_smul_right,hn'.pair,mul_one,← sq] at he
  have hi := congrArg Real.sqrt he
  rw [sqrt_sq (inv_pos.mpr hn.mean_pos).le,sqrt_sq (inv_pos.mpr hn'.mean_pos).le] at hi
  rw [← hi] at hx hy
  exact ⟨ht,smul_right_injective _ (inv_ne_zero hn.mean_pos.ne') hx,
    smul_right_injective _ (inv_ne_zero hn.mean_pos.ne') hy⟩

theorem normalized_unique (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hb : k ≤ kc ν q B) :
    ∃ x y : Space ν, Normalized ν q k B (tauSq ν q k B) x y ∧
      ∀ (u : ℝ) (v w : Space ν), Normalized ν q k B u v w →
        tauSq ν q k B = u ∧ x = v ∧ y = w := by
  obtain ⟨x,y,hl⟩ := (tauSq_closed s p hk hB hb).2.2.2
  have hn := hl.normalize s p hk hB
  exact ⟨_,_,hn,fun _ _ _ => hn.unique s p hk hB⟩

theorem Normalized.bounds (hn : Normalized ν q k B t x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) :
    Klo q R k B ≤ ‖x‖ ^ 2 ∧ ‖x‖ ^ 2 ≤ 2 * Khi q k B ∧
    1 ≤ 2 * Khi q k B * ‖y‖ ^ 2 ∧ Klo q R k B * ‖y‖ ^ 2 ≤ 1 := by
  have h₁ := K_coercive s p (Lp.memLp y) ⟨hk.le,hr⟩ hB
  rw [hn.response.self s p,hn.pair,mass_space] at h₁
  have h₂ := real_inner_le_norm x y
  rw [hn.pair] at h₂
  have h₃ := pow_le_pow_left₀ zero_le_one h₂ 2
  rw [one_pow,mul_pow] at h₃
  have hl := hn.mean_level s p
  have h₄ := (hl.variance s p hk hr hB).2.1
  have h₅ := hl.response.lower s p hk hB hl.mean_one
  have hp := hn.mean_pos
  rw [norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,mul_pow,inv_pow] at h₄
  rw [real_inner_smul_left,real_inner_smul_right,hn.pair,mul_one,← sq,inv_pow] at h₅
  field_simp at h₄ h₅
  have h₆ : ‖x‖ ^ 2 ≤ 2 * Khi q k B := by linarith only [h₄,h₅]
  refine ⟨?_,h₆,h₃.trans (mul_le_mul_of_nonneg_right h₆ (sq_nonneg _)),h₁⟩
  linarith only [mul_le_mul_of_nonneg_left h₃ (Klo_pos s hk hB).le,
    mul_le_mul_of_nonneg_left h₁ (sq_nonneg ‖x‖)]

/-- Exact finite variation identity, with the parameter change in both blocks. -/
theorem Normalized.secant {k' B' : ℝ} (hn : Normalized ν q k B t x y)
    (hn' : Normalized ν q k' B' u v w) :
    (u-t) * ⟪v,y⟫_ℝ =
      u * (weak ν q k' B' 0 w y - weak ν q k B 0 w y) -
      (weak ν q k' B' 2 v x - weak ν q k B 2 v x) := by
  rw [hn'.response y,weak_symm _ k B 0 w y,hn.response w,
    hn'.eqn x,weak_symm _ k B 2 v x,hn.eqn v,real_inner_comm x w,real_inner_comm v y]
  ring

end GsqgSingular.Band
