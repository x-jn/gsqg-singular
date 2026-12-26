/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandPencil
public import GsqgSingular.BandMinimum
public import GsqgSingular.BandOdd

@[expose] public section

/-!
# Simple growing modes of the frozen strip

We write a mode of the complex block as (P,iQ), with P,Q real.
Its eigenvalue is kλ. The equations below are required against every
real L² test on the strip, so the whole linearized block is tested.
-/

noncomputable section
open Set MeasureTheory Real
open scoped InnerProductSpace
namespace GsqgSingular.Band

namespace Hilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {A H K : Bilin E} {e₀ x y : E} {g γ t a : ℝ}

private theorem shifted_nonneg {v : E} (hs : Symm A) (hh : Symm H)
    (hc : IsCoercive H) (hγ : 0 < γ)
    (hgap : ∀ z, γ * ‖z‖ ^ 2 ≤ A z z + g * ⟪e₀,z⟫_ℝ ^ 2)
    (ht : 0 ≤ t) (hv : v ≠ 0) (hz : ∀ z, shift A H t v z = 0) :
    ∀ z, 0 ≤ shift A H t z z := by
  have hl (z : E) : γ * ‖z‖ ^ 2 ≤ shift A H t z z + g * ⟪e₀,z⟫_ℝ ^ 2 := by
    rw [shift_apply]
    exact (hgap z).trans (add_le_add (le_add_of_nonneg_right
      (mul_nonneg ht (coercive_nonneg hc z))) le_rfl)
  have he : ⟪e₀,v⟫_ℝ ≠ 0 := by
    intro h
    have h₁ := hl v
    rw [hz, h] at h₁
    linarith [mul_pos hγ (sq_pos_of_pos (norm_pos_iff.mpr hv))]
  intro z
  have h := hl (z - (⟪e₀,z⟫_ℝ / ⟪e₀,v⟫_ℝ) • v)
  have h' := (mul_nonneg hγ.le (sq_nonneg _)).trans h
  rw [sub_sq _ (shift_symm hs hh _), hz, hz, inner_sub_right,
    real_inner_smul_right, div_mul_cancel₀ _ he, sub_self] at h'
  linarith only [h']

theorem pencil_unique {v : E} {s : ℝ} (hs : Symm A) (hh : Symm H)
    (hc : IsCoercive H) (hγ : 0 < γ)
    (hgap : ∀ z, γ * ‖z‖ ^ 2 ≤ A z z + g * ⟪e₀,z⟫_ℝ ^ 2)
    (hv : v ≠ 0) (hz : ∀ z, shift A H t v z = 0)
    (hn : ∀ z, 0 ≤ shift A H t z z)
    (hs' : 0 ≤ s) (hx : x ≠ 0) (hx' : ∀ z, shift A H s x z = 0) : s = t := by
  have hn' := shifted_nonneg hs hh hc hγ hgap hs' hx hx' v
  have ht := hn x
  have hv' := hz v
  have hx'' := hx' x
  rw [shift_apply] at hn' ht hv' hx''
  exact le_antisymm (le_of_mul_le_mul_right (by linarith only [ht,hx'']) (coercive_pos hc hx))
    (le_of_mul_le_mul_right (by linarith only [hn',hv']) (coercive_pos hc hv))

variable [CompleteSpace E]

theorem eigen_iff (hK : IsCoercive K) :
    ((∀ z, K y z = a * ⟪x,z⟫_ℝ) ∧ (∀ z, A x z = -a * ⟪y,z⟫_ℝ)) ↔
    y = a • invVec hK x ∧ ∀ z, shift A (invForm hK) (a ^ 2) x z = 0 := by
  constructor
  · rintro ⟨hy,hx⟩
    have he := hK.unique_continuousLinearEquivOfBilin (v := y) (f := a • x)
      (fun z => by rw [real_inner_smul_left, hy])
    have he' : y = a • invVec hK x := by
      apply hK.continuousLinearEquivOfBilin.injective
      rw [← he, map_smul, invVec, ContinuousLinearEquiv.apply_symm_apply]
    refine ⟨he', fun z => ?_⟩
    rw [shift_apply, hx, he', real_inner_smul_left, invForm_apply]
    ring
  · rintro ⟨rfl,h⟩
    refine ⟨fun z => by rw [smul_left, invVec_spec], fun z => ?_⟩
    have he := h z
    rw [shift_apply, invForm_apply] at he
    rw [real_inner_smul_left]
    linarith only [he]

end Hilbert

variable {q R ε k B a : ℝ} {ν : Measure ℝ} {x y : Space ν}

/-- The real quadrature form of the complex eigenvalue equations. -/
def Mode (ν : Measure ℝ) (q k B a : ℝ) (x y : Space ν) : Prop :=
  (∀ z, weak ν q k B 0 y z = a * ⟪x,z⟫_ℝ) ∧
  (∀ z, weak ν q k B 2 x z = -a * ⟪y,z⟫_ℝ)

theorem mode_iff {A K₀ : Hilbert.Bilin (Space ν)}
    (ha : Hilbert.Symm A) (hA : ∀ x : Space ν, A x x = form ν q k B 2 x)
    (hs : Hilbert.Symm K₀) (hK : ∀ x : Space ν, K₀ x x = form ν q k B 0 x)
    (hc : IsCoercive K₀) :
    Mode ν q k B a x y ↔ y = a • Hilbert.invVec hc x ∧
      ∀ z, Hilbert.shift A (Hilbert.invForm hc) (a ^ 2) x z = 0 := by
  unfold Mode
  simp_rw [weak_eq ha hA, weak_eq hs hK]
  exact Hilbert.eigen_iff hc

variable [IsProbabilityMeasure ν]

theorem mode_in_band (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hB : 0 ≤ B) (ha : 0 < a) (hx : x ≠ 0) (hm : Mode ν q k B a x y) :
    k < kc ν q B := by
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
  obtain ⟨K₀,hs',hK⟩ := form_bilinear s p k B 0
  have hy : y ≠ 0 := by
    intro hy
    have h := hm.1 x
    rw [weak_eq hs' hK, hy, map_zero, zero_apply, real_inner_self_eq_norm_sq] at h
    exact (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hx))).ne h
  have hd := hm.2 x
  have he := hm.1 y
  rw [weak_eq hs hA, hA, real_inner_comm x y] at hd
  rw [weak_eq hs' hK, hK] at he
  have hp := K_pos s p (Lp.memLp y) hk hB
    (by rw [mass_space]; exact sq_pos_of_pos (norm_pos_iff.mpr hy))
  unfold K at hp
  apply (block_negative_iff s p hk.le hB).mp
  refine ⟨x, fun _ => 0, Lp.memLp x, memLp_const _, ?_⟩
  rw [block_right_zero, D]
  linarith only [hp,hd,he]

private theorem D_trial_space (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 ≤ k) (hB : 0 ≤ B) (hn : m ν q k B < 0) :
    ∃ x : Space ν, D ν q k B x < 0 := by
  obtain ⟨f,hf,_,h⟩ := (m_negative_iff s p hk hB).mp hn
  refine ⟨hf.toLp f, ?_⟩
  rw [D, form_congr _ _ _ _ hf.coeFn_toLp]
  exact h

private theorem D_orthogonal_gap (s : Scales q R ε) (p : Profile ε ν)
    (hk : k ∈ Icc 0 R) (hB : 0 ≤ B) (x : Space ν) :
    d q * ‖x‖ ^ 2 ≤ D ν q k B x + gap q R * ⟪e ν,x⟫_ℝ ^ 2 := by
  have h := D_gap s p (Lp.memLp x) hk hB
  rw [variance, mean_space, mass_space] at h
  linarith only [h, mul_le_mul_of_nonneg_right s.gap_large (sq_nonneg ‖x‖),
    mul_nonneg hB (sq_nonneg ‖x‖)]

private theorem mode_bounds {A K₀ : Hilbert.Bilin (Space ν)}
    (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (hkR : k ≤ R)
    (hB : B ∈ Icc 0 (4 * d q)) (hm : m ν q k B < 0)
    (hA : ∀ x : Space ν, A x x = form ν q k B 2 x)
    (hs : Hilbert.Symm K₀) (hK : ∀ x : Space ν, K₀ x x = form ν q k B 0 x)
    (hc : IsCoercive K₀) {t : ℝ} (ht : 0 < t) {v : Space ν} (hv : ⟪e ν,v⟫_ℝ = 1)
    (hn : ∀ x, 0 ≤ Hilbert.shift A (Hilbert.invForm hc) t x x)
    (hz : ∀ y, Hilbert.shift A (Hilbert.invForm hc) t v y = 0) :
    -m ν q k B * Klo q R k B ≤ t ∧ t ≤ 2 * (-m ν q k B) * Khi q k B := by
  have he : v ≠ 0 := fun h => by simp [h] at hv
  have hkr : k ∈ Icc 0 R := ⟨hk.le,hkR⟩
  have h₀ := Klo_pos s hk hB.1
  have h₁ (x : Space ν) : Klo q R k B * ‖x‖ ^ 2 ≤ K₀ x x := by
    rw [hK, ← mass_space]
    exact K_coercive s p (Lp.memLp x) hkr hB.1
  constructor
  · obtain ⟨u,hu,_,hmin⟩ := minimum s p hkr hB
    have hu' : u ≠ 0 := fun h => by simp [h] at hu
    have h₂ := (hmin u).mpr (by rw [hu,one_smul])
    have h₃ := hn u
    rw [Hilbert.shift_apply, hA, ← D, h₂] at h₃
    have h₄ := Hilbert.invForm_upper hc h₀ h₁ u
    apply le_of_mul_le_mul_right _ (sq_pos_of_pos (norm_pos_iff.mpr hu'))
    linarith only [mul_le_mul_of_nonneg_left h₄ ht.le, mul_nonneg h₀.le h₃]
  · have h₂ := hz v
    rw [Hilbert.shift_apply, hA, ← D] at h₂
    have h₃ := Hilbert.coercive_pos (Hilbert.invForm_coercive hc) he
    have h₄ : ‖v‖ ^ 2 ≤ 2 := by
      have hb := D_gap s p (Lp.memLp v) hkr hB.1
      rw [variance, mean_space, mass_space,hv] at hb
      apply le_of_mul_le_mul_left _ (d_pos s.exponent)
      by_cases hv' : ‖v‖ ^ 2 ≤ 1
      · linarith [mul_le_mul_of_nonneg_left hv' (d_pos s.exponent).le, d_pos s.exponent]
      have htall : 4 * d q ≤ gap q R := by
        linarith [s.tall, d_pos s.exponent, L_nonneg s.exponent R 0]
      linarith only [mul_le_mul_of_nonneg_right htall (sub_nonneg.mpr (lt_of_not_ge hv').le),
        mul_pos ht h₃, h₂, hb, mul_nonneg hB.1 (sq_nonneg ‖v‖)]
    have h₅ := m_test s p hk.le hB.1 (Lp.memLp v)
    rw [mass_space] at h₅
    have h₆ : t * Hilbert.invForm hc v v ≤ 2 * (-m ν q k B) := by
      linarith only [h₅,h₂,mul_le_mul_of_nonpos_left h₄ hm.le]
    have h₇ : K₀ (e ν) (e ν) ≤ Khi q k B := by
      rw [hK, form_congr _ _ _ _ (e_ae ν)]
      exact K_constant_upper s p hk.le hB.1
    have h₈ := (Hilbert.invForm_lower hs hc v (e ν)).trans
      (mul_le_mul_of_nonneg_right h₇ h₃.le)
    rw [hv,one_pow] at h₈
    have h₉ : 0 ≤ Khi q k B := (Hilbert.coercive_nonneg hc _).trans h₇
    linarith only [mul_le_mul_of_nonneg_left h₈ ht.le, mul_le_mul_of_nonneg_right h₆ h₉]

/-- The only positive growth exponent is k times this simple positive
root. Both constants in its estimate are explicit heat integrals. -/
theorem growing_mode (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hB : 0 ≤ B) (hb : k < kc ν q B) :
    ∃ (a : ℝ) (v w : Space ν), 0 < a ∧ ⟪e ν,v⟫_ℝ = 1 ∧ Mode ν q k B a v w ∧
      -m ν q k B * Klo q R k B ≤ a ^ 2 ∧ a ^ 2 ≤ 2 * (-m ν q k B) * Khi q k B ∧
      ∀ (b : ℝ) (x y : Space ν), 0 < b → x ≠ 0 → Mode ν q k B b x y →
        b = a ∧ x = ⟪e ν,x⟫_ℝ • v ∧ y = ⟪e ν,x⟫_ℝ • w := by
  have hr := (hb.trans (kc_lt s p hB)).le
  have hbr : B ≤ Bstar ν q := le_of_not_gt fun h => by
    rw [kc_zero s p h.le] at hb
    exact hk.asymm hb
  have hb' := shear_range s p (show B ∈ Icc 0 (Bstar ν q) from ⟨hB,hbr⟩)
  have hm := m_below s p hB hk.le hb
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B 2
  obtain ⟨K₀,hs',hK⟩ := form_bilinear s p k B 0
  have hc : IsCoercive K₀ := by
    refine ⟨Klo q R k B, Klo_pos s hk hB, fun x => ?_⟩
    rw [mul_assoc, ← sq, ← mass_space, hK]
    exact K_coercive s p (Lp.memLp x) ⟨hk.le,hr⟩ hB
  have hgap (x : Space ν) : d q * ‖x‖ ^ 2 ≤ A x x + gap q R * ⟪e ν,x⟫_ℝ ^ 2 := by
    rw [hA]
    exact D_orthogonal_gap s p ⟨hk.le,hr⟩ hB x
  have hneg : ∃ x, A x x < 0 := by
    obtain ⟨u,hu⟩ := D_trial_space s p hk.le hB hm
    exact ⟨u, by rw [hA]; exact hu⟩
  have hi := Hilbert.invForm_coercive hc
  have his := Hilbert.invForm_symm hs' hc
  obtain ⟨t,v,ht,hv,hn,hz,hu⟩ := Hilbert.pencil_minimum hs his hi hneg s.gap_pos
    (d_pos s.exponent) hgap
  have he : v ≠ 0 := fun h => by simp [h] at hv
  obtain ⟨hl,hr'⟩ := mode_bounds s p hk hr hb' hm hA hs' hK hc ht hv hn hz
  have hm' : Mode ν q k B (√t) v ((√t) • Hilbert.invVec hc v) := by
    rw [mode_iff hs hA hs' hK hc, sq_sqrt ht.le]
    exact ⟨rfl,hz⟩
  refine ⟨√t,v,(√t) • Hilbert.invVec hc v, sqrt_pos.mpr ht,hv,hm',
    by rwa [sq_sqrt ht.le], by rwa [sq_sqrt ht.le], ?_⟩
  intro b x y h₁ h₂ h₃
  obtain ⟨hy,hx⟩ := (mode_iff hs hA hs' hK hc).mp h₃
  have ht' := Hilbert.pencil_unique hs his hi (d_pos s.exponent) hgap he hz hn
    (sq_nonneg b) h₂ hx
  have hb'' : b = √t := by rw [← ht', sqrt_sq h₁.le]
  rw [ht'] at hx
  have hxe := (hu x).mp (hx x)
  refine ⟨hb'',hxe,?_⟩
  rw [hy, hb'']
  conv_lhs => rw [hxe]
  unfold Hilbert.invVec
  rw [map_smul, smul_comm]

theorem mode_exists_iff (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hB : 0 ≤ B) :
    (∃ (a : ℝ) (x y : Space ν), 0 < a ∧ x ≠ 0 ∧ Mode ν q k B a x y) ↔ k < kc ν q B := by
  constructor
  · rintro ⟨a,x,y,ha,hx,hm⟩
    exact mode_in_band s p hk hB ha hx hm
  · intro hb
    obtain ⟨a,x,y,ha,hx,hm,_⟩ := growing_mode s p hk hB hb
    exact ⟨a,x,y,ha,fun h => by simp [h] at hx,hm⟩

end GsqgSingular.Band
