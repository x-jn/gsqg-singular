module

public import GsqgSingular.HyperplaneResolventLift
public import GsqgSingular.HyperplaneShiftScale

@[expose] public section

/-!
# Resolvents and the homological equation for the carrier

The graph resolvent acts on arbitrary complex L² data. Both signs of
the harmonic index j are allowed. The final estimate absorbs the
horizontal derivative into the inverse and is independent of n and j.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set
open scoped RealInnerProductSpace
open Band (Scales Profile Space)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε : ℝ}

theorem resolventWeight_pos {l μ n : ℝ} (hl : 0 < l) (hμ : 0 < μ) (hn : 0 < n)
    (j : ℝ) : 0 < resolventWeight l μ n j := by
  unfold resolventWeight
  split <;> positivity

/-- The realified energy-space inverse, including negative shifts.
It is useful to leave the frequency nonnegative until the graph step. -/
theorem real_resolvent (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l n j ζ : ℝ} {x y : Space ν}, Tuned ν q R μ l →
      ⟪Band.e ν,x⟫ = 1 → Band.Mode ν q l 0 μ x y → 2 ≤ n → |j| = 1 ∨ 2 ≤ |j| →
      |ζ| = n*(l*μ) → ShiftBound (atFrequency s p (l*|j|) 0) ζ (C * resolventWeight l μ n j) := by
  obtain ⟨C,hC,h⟩ := wave_shift s p
  refine ⟨C,hC,?_⟩
  intro μ l n j ζ x y v hx hm hn hj hz
  have hk := resolventWeight_pos (v.pos s p) v.small.1 (by linarith only [hn] : 0 < n) j
  have hH : Symmetric (diagonal s p (l*|j|) 0) :=
    block_symmetric (Band.formOp_symmetric s p _ _ _) (Band.formOp_symmetric s p _ _ _)
  exact shift_inverse (J := pairRotation _) (κ := l*|j|) (ζ := ζ) hH
    (mul_pos hC hk).le (h v hx hm hn hj hz) (h v hx hm hn hj ((abs_neg ζ).trans hz))

theorem signed_resolvent (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l n j ζ : ℝ} {x y : Space ν}, Tuned ν q R μ l →
      ⟪Band.e ν,x⟫ = 1 → Band.Mode ν q l 0 μ x y → 2 ≤ n → |j| = 1 ∨ 2 ≤ |j| →
      |ζ| = n*(l*μ) → ShiftBound (graphOperator s p (l*j) 0) ζ (C * resolventWeight l μ n j) := by
  obtain ⟨C,hC,h⟩ := real_resolvent s p
  refine ⟨C,hC,?_⟩
  intro μ l n j ζ x y v hx hm hn hj hz
  have hc := (mul_pos hC
    (resolventWeight_pos (v.pos s p) v.small.1 (by linarith only [hn] : 0 < n) j)).le
  rcases le_total 0 j with hj' | hj'
  · have he := (h v hx hm hn hj hz).graph s p hc
    rwa [abs_of_nonneg hj'] at he
  · have he := ((h v hx hm hn hj ((abs_neg ζ).trans hz)).graph s p hc).neg
    rwa [← graphOperator_neg,abs_of_nonpos hj',mul_neg,neg_neg,neg_neg] at he

/-- The estimate in the graph energy space in fs:res-wave. A graph is
determined as a weighted L² equivalence class by the integral equation.
The forcing in this version does not include a prescribed multiplier. -/
theorem graph_resolvent (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l n j : ℝ} {x y : Space ν}, Tuned ν q R μ l →
      ⟪Band.e ν,x⟫ = 1 → Band.Mode ν q l 0 μ x y → 2 ≤ n → |j| = 1 ∨ 2 ≤ |j| →
      ∀ g : FullGraph ν, ∃ f : FullGraph ν, ResolventEquation ν q (l*j) (n*(l*μ)) g f ∧
        ‖f‖ ≤ C * (if |j| = 1 then (n*μ^2)⁻¹ else (n*(l*μ)+|j|)⁻¹) * ‖g‖ ∧
        ∀ w : FullGraph ν, ResolventEquation ν q (l*j) (n*(l*μ)) g w → w = f := by
  obtain ⟨C,hC,h⟩ := signed_resolvent s p
  refine ⟨C,hC,?_⟩
  intro μ l n j x y v hx hm hn hj g
  have hz : 0 ≤ n * (l * μ) :=
    mul_nonneg (by linarith only [hn]) (mul_pos (v.pos s p) v.small.1).le
  obtain ⟨f,hf,hb,hu⟩ := h v hx hm hn hj (abs_of_nonneg hz) g
  exact ⟨f,(graph_shift_iff s p _ _ _ _).mpr hf,hb,
    fun w hw => hu w ((graph_shift_iff s p _ _ _ _).mp hw)⟩

def harmonicWeight (μ j : ℝ) := if |j| = 1 then (μ^2)⁻¹ else 1

theorem resolvent_absorb {l μ n j K : ℝ} (hl : 0 < l) (hl' : l ≤ K) (hμ : 0 < μ)
    (hn : 2 ≤ n) (hj : |j| = 1 ∨ 2 ≤ |j|) :
    resolventWeight l μ n j * |l*j| ≤ K * harmonicWeight μ j := by
  have hn' : 0 < n := by linarith only [hn]
  have hK := hl.trans_le hl'
  rw [resolventWeight,harmonicWeight,abs_mul,abs_of_pos hl]
  rcases hj with hj | hj
  · rw [ite_eq_left hj,ite_eq_left hj,hj,mul_one,mul_comm _ l,← div_eq_mul_inv,
      ← div_eq_mul_inv,div_le_div_iff₀ (by positivity) (by positivity)]
    rw [← mul_assoc K n]
    exact mul_le_mul_of_nonneg_right
      (hl'.trans (le_mul_of_one_le_right hK.le (by linarith only [hn]))) (sq_nonneg _)
  · have hj' : |j| ≠ 1 := by linarith only [hj]
    rw [ite_eq_right hj',ite_eq_right hj',mul_one,inv_mul_eq_div,div_le_iff₀ (by positivity)]
    exact mul_le_mul hl' (le_add_of_nonneg_left (by positivity)) (abs_nonneg _) hK.le

def HarmonicEquation (ν : Measure ℝ) (q l μ n j : ℝ) (F f : ℝ → ℂ) : Prop :=
  ResolventEquation ν q (l*j) (n*(l*μ)) (fun z => Complex.I * ((l*j : ℝ):ℂ) * F z) f

/-- The full homological inverse iκ(nh−Lκ)⁻¹, with a gain of two
powers of μ off the fundamental harmonic. -/
theorem graph_harmonic (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ {μ l n j : ℝ} {x y : Space ν}, Tuned ν q R μ l →
      ⟪Band.e ν,x⟫ = 1 → Band.Mode ν q l 0 μ x y → 2 ≤ n → |j| = 1 ∨ 2 ≤ |j| →
      ∀ F : FullGraph ν, ∃ f : FullGraph ν, HarmonicEquation ν q l μ n j F f ∧
        ‖f‖ ≤ C * harmonicWeight μ j * ‖F‖ ∧
        ∀ w : FullGraph ν, HarmonicEquation ν q l μ n j F w → w = f := by
  obtain ⟨C,hC,h⟩ := graph_resolvent s p
  have hK := Band.kc_pos s p le_rfl (Band.Bstar_pos s p)
  refine ⟨C * Band.kc ν q 0,mul_pos hC hK,?_⟩
  intro μ l n j x y v hx hm hn hj F
  let g := (Complex.I * ((l*j : ℝ):ℂ)) • F
  have he : (g : ℝ → ℂ) =ᵐ[Band.both ν] fun z => Complex.I * ((l*j : ℝ):ℂ) * F z :=
    Lp.coeFn_smul _ F
  obtain ⟨f,hf,hb,hu⟩ := h v hx hm hn hj g
  refine ⟨f,hf.congr he.symm .rfl,hb.trans ?_,fun w hw => hu w
    (ResolventEquation.congr hw he .rfl)⟩
  have hg : ‖g‖ = |l*j| * ‖F‖ := by
    unfold g
    rw [norm_smul,norm_mul,Complex.norm_I,one_mul,
      Complex.norm_real,Real.norm_eq_abs]
  rw [hg]
  have hc := resolvent_absorb (v.pos s p) v.upper v.small.1 hn hj
  exact le_trans (le_of_eq (by
    change C * resolventWeight l μ n j * (|l*j| * ‖F‖) =
      C * (resolventWeight l μ n j * |l*j|) * ‖F‖
    ring)) ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hC.le)
      (norm_nonneg _)).trans_eq (by ring))

/-- Integral-equation uniqueness for arbitrary representatives, without
choosing special point values at the endpoints of the strips. -/
theorem graph_resolvent_unique (s : Scales q R ε) (p : Profile ε ν)
    {μ l n j : ℝ} {x y : Space ν} (v : Tuned ν q R μ l)
    (hx : ⟪Band.e ν,x⟫ = 1) (hm : Band.Mode ν q l 0 μ x y)
    (hn : 2 ≤ n) (hj : |j| = 1 ∨ 2 ≤ |j|)
    {g f u : ℝ → ℂ} (hg : MemLp g 2 (Band.both ν)) (hf : MemLp f 2 (Band.both ν))
    (hu : MemLp u 2 (Band.both ν)) (h₁ : ResolventEquation ν q (l*j) (n*(l*μ)) g f)
    (h₂ : ResolventEquation ν q (l*j) (n*(l*μ)) g u) : f =ᵐ[Band.both ν] u := by
  obtain ⟨_,_,h⟩ := graph_resolvent s p
  obtain ⟨_,_,_,huniq⟩ := h v hx hm hn hj (hg.toLp g)
  have he : hf.toLp f = hu.toLp u :=
    (huniq _ (h₁.congr hg.coeFn_toLp hf.coeFn_toLp)).trans
      (huniq _ (h₂.congr hg.coeFn_toLp hu.coeFn_toLp)).symm
  refine hf.coeFn_toLp.symm.trans ?_
  rw [he]
  exact hu.coeFn_toLp

end GsqgSingular.Hyperplane
