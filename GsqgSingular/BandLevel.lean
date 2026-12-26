/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandProjection

@[expose] public section

/-!
# The squared rate and its comparison principle

We keep the first component at mean one, write the second component
as τ times the K-resolvent of the first, and allow τ = 0. This gives
one comparison principle up to the upper edge of the band.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} {q R ε k h B a t u : ℝ} {x y z w : Space ν}

def Response (ν : Measure ℝ) (q k B : ℝ) (x y : Space ν) : Prop :=
  ∀ z, weak ν q k B 0 y z = ⟪x,z⟫_ℝ

variable [IsProbabilityMeasure ν]

structure Level (ν : Measure ℝ) [IsProbabilityMeasure ν] (q k B t : ℝ)
    (x y : Space ν) : Prop where
  nonneg : 0 ≤ t
  mean_one : ⟪e ν,x⟫_ℝ = 1
  response : Response ν q k B x y
  eqn : ∀ z, weak ν q k B 2 x z = -t * ⟪y,z⟫_ℝ

/-- Square of the phase growth rate, defined to be zero if no level exists. -/
def tauSq (ν : Measure ℝ) [IsProbabilityMeasure ν] (q k B : ℝ) : ℝ := by
  classical
  exact if h : ∃ t, ∃ x y, Level ν q k B t x y then h.choose else 0

theorem response_exists (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hr : k ≤ R) (hB : 0 ≤ B) (x : Space ν) :
    ∃ y, Response ν q k B x y := by
  obtain ⟨T,hs,hT⟩ := form_bilinear s p k B 0
  have hc : IsCoercive T := by
    refine ⟨Klo q R k B, Klo_pos s hk hB, fun z => ?_⟩
    rw [mul_assoc, ← sq, ← mass_space,hT]
    exact K_coercive s p (Lp.memLp z) ⟨hk.le,hr⟩ hB
  exact ⟨Hilbert.invVec hc x, fun z => by rw [weak_eq hs hT, Hilbert.invVec_spec]⟩

theorem Response.self (hy : Response ν q k B x y) (s : Scales q R ε) (p : Profile ε ν) :
    K ν q k B y = ⟪x,y⟫_ℝ := by rw [← K_self s p, hy y]

theorem Response.positive (hy : Response ν q k B x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (hx : x ≠ 0) :
    0 < ⟪x,y⟫_ℝ := by
  have hn : y ≠ 0 := by
    intro he
    have h := hy x
    rw [he, weak_zero s p, real_inner_self_eq_norm_sq] at h
    exact (sq_pos_of_pos (norm_pos_iff.mpr hx)).ne h
  rw [← hy y]
  exact weak_K_pos s p hk hB hn

theorem Response.lower (hy : Response ν q k B x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B) (hx : ⟪e ν,x⟫_ℝ = 1) :
    1 ≤ Khi q k B * ⟪x,y⟫_ℝ := by
  have hx' : x ≠ 0 := by intro h; simp [h] at hx
  have hpos := hy.positive s p hk hB hx'
  obtain ⟨T,hs,hT⟩ := form_bilinear s p k B 0
  have he : T (e ν) (e ν) ≤ Khi q k B := by
    rw [hT,form_congr _ _ _ _ (e_ae ν)]
    exact K_constant_upper s p hk.le hB
  have h := K_nonneg s p (Lp.memLp (e ν - (⟪x,y⟫_ℝ)⁻¹ • y)) hk.le hB
  rw [K, ← hT, Hilbert.sub_sq _ hs, ← weak_eq hs hT y, ← weak_eq hs hT y,
    hy, hy, real_inner_comm (e ν) x, hx] at h
  field_simp at h
  linarith only [h, mul_le_mul_of_nonneg_right he hpos.le]

theorem Response.comparison (hy : Response ν q k B x y) (s : Scales q R ε)
    (p : Profile ε ν) (hk : 0 ≤ k) (hB : 0 ≤ B) (z : Space ν) :
    2 * ⟪x,z⟫_ℝ - K ν q k B z ≤ ⟪x,y⟫_ℝ := by
  obtain ⟨T,hs,hT⟩ := form_bilinear s p k B 0
  have h := K_nonneg s p (Lp.memLp (z - (1:ℝ) • y)) hk hB
  rw [K, ← hT, Hilbert.sub_sq _ hs, ← weak_eq hs hT y, ← weak_eq hs hT y, hy, hy, hT] at h
  unfold K
  linarith only [h]

theorem Level.nonzero (hl : Level ν q k B t x y) : x ≠ 0 := by
  intro he
  have h := hl.mean_one
  simp [he] at h

theorem Level.diag (hl : Level ν q k B t x y) (s : Scales q R ε) (p : Profile ε ν) :
    D ν q k B x = -t * ⟪x,y⟫_ℝ := by
  rw [← D_self s p, hl.eqn, real_inner_comm]

theorem Level.mode (hl : Level ν q k B t x y) (s : Scales q R ε) (p : Profile ε ν)
    (ha : a ^ 2 = t) : Mode ν q k B a x (a • y) := by
  obtain ⟨T,hs,hT⟩ := form_bilinear s p k B 0
  constructor <;> intro z
  · rw [weak_eq hs hT, Hilbert.smul_left, ← weak_eq hs hT, hl.response z]
  · rw [hl.eqn, real_inner_smul_left, ← ha]
    ring

theorem Mode.level (hm : Mode ν q k B a x y) (s : Scales q R ε) (p : Profile ε ν)
    (ha : 0 < a) (hx : ⟪e ν,x⟫_ℝ = 1) : Level ν q k B (a ^ 2) x (a⁻¹ • y) := by
  obtain ⟨T,hs,hT⟩ := form_bilinear s p k B 0
  refine ⟨sq_nonneg _, hx, fun z => ?_, fun z => ?_⟩
  · rw [weak_eq hs hT, Hilbert.smul_left, ← weak_eq hs hT, hm.1, inv_mul_cancel_left₀ ha.ne']
  · rw [hm.2, real_inner_smul_left]
    field_simp

theorem Level.test (hl : Level ν q k B t x y) (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hw : Response ν q k B z w) :
    0 ≤ D ν q k B z + t * ⟪z,w⟫_ℝ := by
  let c := ⟪e ν,z⟫_ℝ
  have h₁ : mean ν (z - c • x : Space ν) = 0 := by
    rw [mean_space, inner_sub_right, real_inner_smul_right, hl.mean_one, mul_one, sub_self]
  have hd := D_mean_zero s p (Lp.memLp _) hk hB h₁
  have hq := d_pos s.exponent
  have hd' : 0 ≤ D ν q k B (z - c • x : Space ν) :=
    le_trans (mul_nonneg (by positivity) (mass_nonneg _ _)) hd
  have hK := K_nonneg s p (Lp.memLp (w - c • y)) hk hB
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
  obtain ⟨T,hs',hT⟩ := form_bilinear s p k B 0
  rw [D, ← hA, Hilbert.sub_sq _ hs, ← weak_eq hs hA x, ← weak_eq hs hA x,
    hl.eqn, hl.eqn,hA] at hd'
  rw [K, ← hT, Hilbert.sub_sq _ hs', ← weak_eq hs' hT y, ← weak_eq hs' hT y,
    ← weak_eq hs' hT w, weak_symm _ _ _ _ y w, hw, hw, hl.response y,
    real_inner_comm y z, real_inner_comm y x] at hK
  unfold D
  linarith only [hd', mul_nonneg hl.nonneg hK]

theorem Level.unique (hl : Level ν q k B t x y) (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hl' : Level ν q k B u z w) : t = u := by
  have h₁ := hl.test s p hk.le hB hl'.response
  have h₂ := hl'.test s p hk.le hB hl.response
  rw [hl'.diag s p] at h₁
  rw [hl.diag s p] at h₂
  exact le_antisymm
    (le_of_mul_le_mul_right (by linarith only [h₂]) (hl.response.positive s p hk hB hl.nonzero))
    (le_of_mul_le_mul_right (by linarith only [h₁]) (hl'.response.positive s p hk hB hl'.nonzero))

theorem Level.eq_tauSq (hl : Level ν q k B t x y) (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) : t = tauSq ν q k B := by
  have h : ∃ r, ∃ u v, Level ν q k B r u v := ⟨t,x,y,hl⟩
  rw [tauSq, dite_eq_left h]
  obtain ⟨u,v,he⟩ := h.choose_spec
  exact hl.unique s p hk hB he

theorem tauSq_band (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hB : 0 ≤ B) (hb : k < kc ν q B) :
    0 < tauSq ν q k B ∧
    -m ν q k B * Klo q R k B ≤ tauSq ν q k B ∧
    tauSq ν q k B ≤ 2 * (-m ν q k B) * Khi q k B ∧
    ∃ x y, Level ν q k B (tauSq ν q k B) x y := by
  obtain ⟨a,v,w,ha,hv,hg,h₁,h₂,_⟩ := growing_mode s p hk hB hb
  have hl := hg.level s p ha hv
  rw [← hl.eq_tauSq s p hk hB]
  exact ⟨sq_pos_of_pos ha,h₁,h₂,v,_,hl⟩

theorem tauSq_edge (s : Scales q R ε) (p : Profile ε ν) (hB : 0 ≤ B) (hb : B < Bstar ν q) :
    tauSq ν q (kc ν q B) B = 0 ∧ ∃ x y, Level ν q (kc ν q B) B 0 x y := by
  obtain ⟨v,hv,hz,_⟩ := threshold_nullspace s p hB hb
  have hk := kc_pos s p hB hb
  obtain ⟨w,hw⟩ := response_exists s p hk (kc_lt s p hB).le hB v
  have hl : Level ν q (kc ν q B) B 0 v w :=
    ⟨le_rfl,hv,hw,fun z => by rw [hz,neg_zero,zero_mul]⟩
  exact ⟨(hl.eq_tauSq s p hk hB).symm,v,w,hl⟩

theorem tauSq_closed (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hB : 0 ≤ B) (hb : k ≤ kc ν q B) :
    0 ≤ tauSq ν q k B ∧
    -m ν q k B * Klo q R k B ≤ tauSq ν q k B ∧
    tauSq ν q k B ≤ 2 * (-m ν q k B) * Khi q k B ∧
    ∃ x y, Level ν q k B (tauSq ν q k B) x y := by
  obtain he | hl := hb.eq_or_lt
  · subst k
    have h : B < Bstar ν q := lt_of_not_ge fun h => hk.ne' (kc_zero s p h)
    obtain ⟨hz,w⟩ := tauSq_edge s p hB h
    rw [hz,kc_root s p ⟨hB,h.le⟩,neg_zero,mul_zero,zero_mul,zero_mul]
    exact ⟨le_rfl,le_rfl,le_rfl,w⟩
  obtain ⟨hp,w⟩ := tauSq_band s p hk hB hl
  exact ⟨hp.le,w⟩

end GsqgSingular.Band
