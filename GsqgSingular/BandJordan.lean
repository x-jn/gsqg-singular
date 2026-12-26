/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandLevel
public import GsqgSingular.BandEvolution

@[expose] public section

/-!
# The positive threshold

For the divided real generator (x,y) ↦ (K y, -D x) we identify
the complete kernel, find its preimage, and rule out a length-three
chain. The full generator has a linearly growing trajectory.
-/

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε k B : ℝ} {x y : Space ν}

theorem Level.jordan (hl : Level ν q k B 0 x y) (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) :
    (∀ z, weak ν q k B 2 x z = 0) ∧ (∀ z, weak ν q k B 0 y z = ⟪x,z⟫_ℝ) ∧
    ¬ ∃ u, ∀ z, weak ν q k B 2 u z = -⟪y,z⟫_ℝ := by
  have hz (z) : weak ν q k B 2 x z = 0 := by rw [hl.eqn, neg_zero, zero_mul]
  refine ⟨hz, hl.response, ?_⟩
  rintro ⟨u,hu⟩
  have he := weak_symm q k B 2 u x
  rw [hu,hz,real_inner_comm x y] at he
  linarith only [he,hl.response.positive s p hk hB hl.nonzero]

theorem Level.drift (hl : Level ν q k B 0 x y) (s : Scales q R ε) (p : Profile ε ν) :
    Frozen ν q k B (fun t => (k*t) • x) (fun _ => y) := by
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
  intro t
  refine ⟨k • x, 0, ?_, hasDerivAt_const _ _, fun z => ?_, fun z => ?_⟩
  · simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul k).smul_const x)
  · rw [real_inner_smul_left, hl.response z]
  · rw [inner_zero_left, weak_eq hs hA, Hilbert.smul_left, ← weak_eq hs hA, hl.eqn]
    ring

theorem critical_drift (s : Scales q R ε) (p : Profile ε ν)
    (hB : 0 ≤ B) (hb : B < Bstar ν q) :
    let k := kc ν q B
    ∃ x y : Space ν, ⟪e ν,x⟫_ℝ = 1 ∧ 0 < ⟪x,y⟫_ℝ ∧
      (∀ z, weak ν q k B 2 x z = 0) ∧
      (∀ z, weak ν q k B 0 y z = ⟪x,z⟫_ℝ) ∧
      (∀ u v : Space ν, block ν q k B u v = 0 ↔ u = ⟪e ν,u⟫_ℝ • x ∧ v = 0) ∧
      (¬ ∃ u, ∀ z, weak ν q k B 2 u z = -⟪y,z⟫_ℝ) ∧
      Frozen ν q k B (fun t => (k*t) • x) (fun _ => y) ∧
      Filter.Tendsto (fun t => ‖(k*t) • x‖) Filter.atTop Filter.atTop := by
  intro k
  obtain ⟨x,hx,hz,hu⟩ := threshold_nullspace s p hB hb
  have hk : 0 < k := kc_pos s p hB hb
  obtain ⟨y,hy⟩ := response_exists s p hk (kc_lt s p hB).le hB x
  have hl : Level ν q k B 0 x y :=
    ⟨le_rfl,hx,hy,fun z => by rw [hz,neg_zero,zero_mul]⟩
  refine ⟨x,y,hx,hy.positive s p hk hB hl.nonzero,hz,hy,hu,
    (hl.jordan s p hk hB).2.2,hl.drift s p,?_⟩
  have ht := (Filter.tendsto_id.const_mul_atTop hk).atTop_mul_const
    (norm_pos_iff.mpr hl.nonzero)
  refine ht.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (0:ℝ)] with t ht'
  rw [norm_smul,Real.norm_of_nonneg (mul_nonneg hk.le ht')]
  rfl

end GsqgSingular.Band
