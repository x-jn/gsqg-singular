/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandMode

@[expose] public section

/-!
# Right half-plane modes and Jordan chains

We split the complex eigenvalue a + i b and its two quadrature
components x + i x' and y + i y' into real parts. A positive real
part forces b = 0. No nonzero growing mode can be extended to a
generalized eigenvector.
-/

noncomputable section
open Set MeasureTheory
open scoped InnerProductSpace
namespace GsqgSingular.Band

variable {ν : Measure ℝ} {q R ε k B a b₀ : ℝ} {x y x' y' : Space ν}

/-- The equations of the complexified quadrature block, with the
common positive horizontal frequency divided out. -/
def ComplexMode (ν : Measure ℝ) (q k B a b₀ : ℝ) (x x' y y' : Space ν) : Prop :=
  (∀ z, weak ν q k B 0 y z = a * ⟪x,z⟫_ℝ - b₀ * ⟪x',z⟫_ℝ) ∧
  (∀ z, weak ν q k B 0 y' z = a * ⟪x',z⟫_ℝ + b₀ * ⟪x,z⟫_ℝ) ∧
  (∀ z, weak ν q k B 2 x z = -a * ⟪y,z⟫_ℝ + b₀ * ⟪y',z⟫_ℝ) ∧
  (∀ z, weak ν q k B 2 x' z = -a * ⟪y',z⟫_ℝ - b₀ * ⟪y,z⟫_ℝ)

theorem weak_symm (q k B η : ℝ) (x y : Space ν) :
    weak ν q k B η x y = weak ν q k B η y x :=
  Hilbert.polar_symm _ _ _

variable [IsProbabilityMeasure ν]

theorem weak_K_nonneg (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B)
    (x : Space ν) : 0 ≤ weak ν q k B 0 x x := by
  rw [weak, (form_poly s p k B 0).polar_self]
  exact K_nonneg s p (Lp.memLp x) hk.le hB

theorem weak_K_pos (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B)
    {x : Space ν} (hx : x ≠ 0) : 0 < weak ν q k B 0 x x := by
  rw [weak, (form_poly s p k B 0).polar_self]
  exact K_pos s p (Lp.memLp x) hk hB (by
    rw [mass_space]
    exact sq_pos_of_pos (norm_pos_iff.mpr hx))

theorem weak_zero (s : Scales q R ε) (p : Profile ε ν) (k B η : ℝ)
    (x : Space ν) : weak ν q k B η 0 x = 0 := by
  obtain ⟨A,hs,hA⟩ := form_bilinear s p k B η
  rw [weak_eq hs hA, map_zero, zero_apply]

theorem Mode.y_ne_zero (h : Mode ν q k B a x y) (s : Scales q R ε) (p : Profile ε ν)
    (ha : 0 < a) (hx : x ≠ 0) : y ≠ 0 := by
  intro he
  have h' := h.1 x
  rw [he, weak_zero s p, real_inner_self_eq_norm_sq] at h'
  exact (mul_pos ha (sq_pos_of_pos (norm_pos_iff.mpr hx))).ne h'

theorem Mode.y_eq_zero (h : Mode ν q k B a x y) (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (hx : x = 0) : y = 0 := by
  by_contra hy
  have h' := h.1 y
  rw [hx, inner_zero_left, mul_zero] at h'
  exact (weak_K_pos s p hk hB hy).ne' h'

theorem ComplexMode.real (h : ComplexMode ν q k B a b₀ x x' y y')
    (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k) (hB : 0 ≤ B)
    (ha : 0 < a) (hx : x ≠ 0 ∨ x' ≠ 0) : b₀ = 0 := by
  have hy : y ≠ 0 ∨ y' ≠ 0 := by
    by_contra! he
    have h₁ := h.1 x
    have h₂ := h.2.1 x'
    rw [he.1, weak_zero s p, real_inner_self_eq_norm_sq, real_inner_comm x x'] at h₁
    rw [he.2, weak_zero s p, real_inner_self_eq_norm_sq] at h₂
    have h₃ : 0 < ‖x‖ ^ 2 + ‖x'‖ ^ 2 := by
      rcases hx with h' | h'
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h')) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h'))
    linarith only [h₁,h₂,mul_pos ha h₃]
  have hk' := weak_symm q k B 0 y y'
  rw [h.1, h.2.1] at hk'
  have hd := weak_symm q k B 2 x x'
  rw [h.2.2.1, h.2.2.2, real_inner_comm x' y, real_inner_comm x' y',
    real_inner_comm x y, real_inner_comm x y'] at hd
  have hz : ⟪x,y'⟫_ℝ = ⟪x',y⟫_ℝ := by
    apply mul_left_cancel₀ ha.ne'
    linarith only [hk',hd]
  have hw : 0 < weak ν q k B 0 y y + weak ν q k B 0 y' y' := by
    rcases hy with h' | h'
    · exact add_pos_of_pos_of_nonneg (weak_K_pos s p hk hB h') (weak_K_nonneg s p hk hB _)
    · exact add_pos_of_nonneg_of_pos (weak_K_nonneg s p hk hB _) (weak_K_pos s p hk hB h')
  rw [h.1,h.2.1,hz] at hw
  have ht : 0 < ⟪x,y⟫_ℝ + ⟪x',y'⟫_ℝ := by
    apply pos_of_mul_pos_right _ ha.le
    linarith only [hw]
  apply mul_right_cancel₀ ht.ne'
  linarith only [hk',hd]

omit [IsProbabilityMeasure ν] in
theorem ComplexMode.parts (h : ComplexMode ν q k B a 0 x x' y y') :
    Mode ν q k B a x y ∧ Mode ν q k B a x' y' := by
  rcases h with ⟨h₁,h₂,h₃,h₄⟩
  simp only [zero_mul, sub_zero, add_zero] at h₁ h₂ h₃ h₄
  exact ⟨⟨h₁,h₃⟩,h₂,h₄⟩

/-- No length-two Jordan chain for a nonzero real mode. After reality
of the eigenvalue this applies to either nonzero part of a complex mode. -/
theorem Mode.no_chain (h : Mode ν q k B a x y) (s : Scales q R ε) (p : Profile ε ν)
    (hk : 0 < k) (hB : 0 ≤ B) (ha : 0 < a) (hx : x ≠ 0) :
    ¬ ∃ u v : Space ν, (∀ z, weak ν q k B 0 v z = a * ⟪u,z⟫_ℝ + ⟪x,z⟫_ℝ) ∧
      (∀ z, weak ν q k B 2 u z = -a * ⟪v,z⟫_ℝ - ⟪y,z⟫_ℝ) := by
  rintro ⟨u,v,hv,hu⟩
  have hy := weak_K_pos s p hk hB (h.y_ne_zero s p ha hx)
  rw [h.1] at hy
  have hc : 0 < ⟪x,y⟫_ℝ := pos_of_mul_pos_right hy ha.le
  have h₁ := weak_symm q k B 0 v y
  have h₂ := weak_symm q k B 2 u x
  rw [hv, h.1] at h₁
  rw [hu, h.2, real_inner_comm x v, real_inner_comm u y, real_inner_comm x y] at h₂
  linarith only [h₁,h₂,hc]

theorem complex_simple (s : Scales q R ε) (p : Profile ε ν) (hk : 0 < k)
    (hB : 0 ≤ B) (hb : k < kc ν q B) :
    ∃ (a : ℝ) (u v : Space ν), 0 < a ∧ ⟪e ν,u⟫_ℝ = 1 ∧ Mode ν q k B a u v ∧
      ∀ (b c : ℝ) (x x' y y' : Space ν), 0 < b → (x ≠ 0 ∨ x' ≠ 0) →
        ComplexMode ν q k B b c x x' y y' →
        b = a ∧ c = 0 ∧ ∃ r t : ℝ, x = r • u ∧ y = r • v ∧ x' = t • u ∧ y' = t • v := by
  obtain ⟨a,u,v,ha,hu,hm,_,_,hun⟩ := growing_mode s p hk hB hb
  refine ⟨a,u,v,ha,hu,hm,?_⟩
  intro b c x x' y y' hb' hx hc
  have hc' := hc.real s p hk hB hb' hx
  subst c
  obtain ⟨hr,hi⟩ := hc.parts
  have h₁ : b = a := hx.elim (fun h => (hun b x y hb' h hr).1)
    (fun h => (hun b x' y' hb' h hi).1)
  have h₂ (z w : Space ν) (h : Mode ν q k B b z w) :
      ∃ r : ℝ, z = r • u ∧ w = r • v := by
    by_cases hz : z = 0
    · exact ⟨0,by rw [hz,zero_smul],by rw [h.y_eq_zero s p hk hB hz,zero_smul]⟩
    exact ⟨_,(hun _ _ _ hb' hz h).2⟩
  obtain ⟨r,h₃,h₄⟩ := h₂ _ _ hr
  obtain ⟨t,h₅,h₆⟩ := h₂ _ _ hi
  exact ⟨h₁,rfl,r,t,h₃,h₄,h₅,h₆⟩

end GsqgSingular.Band
