/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipal
public import GsqgSingular.LateGraphWork

@[expose] public section

/-!
# Two-mode estimates in the actual Fourier norm

The constants depend on the radius and the jet order, uniformly in the
period and the cap. On either time slice the supremum is taken before
the sum over the two lattice indices.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
namespace GsqgSingular.Carrier.Principal
open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open scoped ComplexConjugate ENNReal

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {m : ℕ} {ε R M : ℝ}

theorem atom {k ρ w : ℝ} (K : ℝ≥0∞) (hk : |k| = 1)
    (hρ : 0 ≤ ρ) (he : ρ ≤ R) (hw : 0 < w) {u : Jet (domain ε) m}
    (hu : ‖u‖ ≤ M * w) :
    Real.exp (ρ * height K k) / w * A 1 k u ≤ Real.exp R * 2^m * M := by
  have h₁ : Real.exp (ρ * height K k) ≤ Real.exp R := by
    apply Real.exp_monotone
    rw [← mul_one ρ] at he
    exact (mul_le_mul_of_nonneg_left ((height_le K k).trans_eq hk) hρ).trans he
  have h₂ : A 1 k u ≤ (2:ℝ)^m * (M * w) := by
    refine (A_le zero_le_one k u).trans ?_
    rw [P, hk, one_mul, one_add_one_eq_two]
    exact mul_le_mul_of_nonneg_left hu (by positivity)

  refine (mul_le_mul (div_le_div_of_nonneg_right h₁ hw.le) h₂
    (A_nonneg zero_le_one _ _) (by positivity)).trans_eq ?_
  field_simp

variable (h₀ : 0 < ε) (hε : ε ≤ 1/10) (G : Grid) (K : ℝ≥0∞) (W : Weights T)
    (U : C(T, Jet (domain ε) m))

theorem mode_bound {j : ℤ} (hj : |G.freq j| = 1)
    (hω : ∀ t, W.ω t = 1) (hρ : ∀ t, W.ρ t ≤ R) (hM : 0 ≤ M)
    (hu : ∀ t, ‖U t‖ ≤ M * W.w t) :
    ‖place G K W j U‖ ≤ Real.exp R * 2^m * M := by
  rw [norm_place]
  refine Weights.envelope_le _ _ _ (by positivity) fun t => ?_
  rw [factor_eq]
  change _ * A (W.ω t) _ _ ≤ _
  rw [hω]
  exact atom K hj (W.ρ_nonneg t) (hρ t) (W.w_pos t) (hu t)

theorem ell_bound (hω : ∀ t, W.ω t = 1) (hρ : ∀ t, W.ρ t ≤ R)
    (hM : 0 ≤ M) (hu : ∀ t, ‖U t‖ ≤ M * W.w t) :
    ‖ell G K W h₀ hε U‖ ≤ 2 * Real.exp R * 2^m * M := by
  unfold ell
  refine (norm_add_le _ _).trans ((add_le_add
    (mode_bound G K W U (by rw [freq_one,abs_one]) hω hρ hM hu)
    (mode_bound G K W _ (by rw [Grid.freq_neg, freq_one, abs_neg, abs_one])
      hω hρ hM ?_)).trans_eq (by ring))
  intro t
  rw [dual_apply, mirror_norm]
  exact hu t


theorem primitive_bound (hω : ∀ t, W.ω t = 1) (hρ : ∀ t, W.ρ t ≤ R)
    (hM : 0 ≤ M) (hu : ∀ t, ‖U t‖ ≤ M * W.w t) :
    ‖primitive G K W h₀ hε U‖ ≤ 2 * Real.exp R * 2^m * M := by
  refine ell_bound h₀ hε G K W _ hω hρ hM ?_
  intro t
  simpa only [smul_apply, norm_smul, norm_neg, Complex.norm_I,
    one_mul] using hu t

theorem pair_bound (hω : ∀ t, W.ω t = 1) (hρ : ∀ t, W.ρ t ≤ R)
    (hM : 0 ≤ M) (hu : ∀ t, ‖U t‖ ≤ M * W.w t) :
    ‖ell G K W h₀ hε U‖ + ‖primitive G K W h₀ hε U‖ ≤ 4 * Real.exp R * 2^m * M :=
  (add_le_add (ell_bound h₀ hε G K W U hω hρ hM hu)
    (primitive_bound h₀ hε G K W U hω hρ hM hu)).trans_eq (by ring)

theorem plain_pair {V : Weights T} {K' : ℝ≥0∞}
    {u v : Space G K' V (domain ε) m}
    (hw : ∀ t, V.w t = 1) (hω : ∀ t, V.ω t = 1) (hρ : ∀ t, V.ρ t ≤ R)
    (hM : 0 ≤ M) (hu : ∀ t, ‖U t‖ ≤ M)
    (he : ∀ j, coeff u j = coeff (ell G K W h₀ hε U) j)
    (hv : ∀ j, coeff v j = coeff (primitive G K W h₀ hε U) j) :
    ‖u‖ + ‖v‖ ≤ 4 * Real.exp R * 2^m * M := by

  have hu' : u = ell G K' V h₀ hε U := by
    apply Capped.ext
    intro j
    rw [he, coeff_ell, coeff_ell]
  have hv' : v = primitive G K' V h₀ hε U := by
    apply Capped.ext
    intro j
    rw [hv, primitive, primitive, coeff_ell, coeff_ell]
  rw [hu', hv']
  exact pair_bound h₀ hε G K' V U hω hρ hM (fun t => by
    rw [hw t, mul_one]
    exact hu t)

section slices

variable (P : LateGraph.Moving) {κ : ℝ} {S : Set ℝ}
    (Y : C(P.Time, Jet (domain ε) m))

theorem mode_slice {k : ℝ} (hk : |k| = 1)
    (hf : P.f ≤ R) (hM : 0 ≤ M)
    (hu : ∀ t : P.Time, (t:ℝ) ∈ S → ‖Y t‖ ≤ M * P.allowance t) :
    P.slice S κ k Y ≤ Real.exp R * 2^m * M := by
  apply P.slice_le (by positivity)
  intro t ht
  have hρ : P.radius t ≤ R := (P.radius_bounds t).2.trans
    (show P.base ≤ R by unfold LateGraph.Moving.base; linarith only [hf, P.fpos])
  exact atom (ENNReal.ofReal κ) hk (P.W.ρ_nonneg t) hρ (P.allowance_pos _) (hu t ht)

theorem slice_zero (S : Set ℝ) (κ k : ℝ) :
    P.slice S κ k (0 : C(P.Time, Jet (domain ε) m)) = 0 := by
  apply le_antisymm _ (P.slice_bounds ..).1
  apply P.slice_le le_rfl
  intro t _
  simp [LateGraph.Moving.work, A]


theorem slice_ell :
    P.sliceMass S (ell G (ENNReal.ofReal κ) P.W h₀ hε Y) =
      P.slice S κ 1 Y + P.slice S κ (-1) (dual h₀ hε Y) := by
  unfold LateGraph.Moving.sliceMass
  rw [tsum_eq_sum (s := {(G.N:ℤ),-(G.N:ℤ)})]
  · rw [Finset.sum_insert (by simpa only [Finset.mem_singleton] using freq_distinct G),
      Finset.sum_singleton, coeff_positive, coeff_negative,
      Grid.freq_neg, freq_one]
  · intro i hi
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    rw [coeff_else h₀ hε G _ _ Y hi.1 hi.2, slice_zero]

theorem slice_bound (hf : P.f ≤ R) (hM : 0 ≤ M)
    (hu : ∀ t : P.Time, (t:ℝ) ∈ S → ‖Y t‖ ≤ M * P.allowance t) :
    P.sliceMass S (ell G (ENNReal.ofReal κ) P.W h₀ hε Y) ≤
      2 * Real.exp R * 2^m * M := by
  rw [slice_ell]
  refine (add_le_add (mode_slice P Y abs_one hf hM hu)
    (mode_slice P _ (by rw [abs_neg, abs_one]) hf hM ?_)).trans_eq (by ring)
  intro t ht
  rw [dual_apply, mirror_norm]
  exact hu t ht

theorem slice_primitive (hf : P.f ≤ R) (hM : 0 ≤ M)
    (hu : ∀ t : P.Time, (t:ℝ) ∈ S → ‖Y t‖ ≤ M * P.allowance t) :
    P.sliceMass S (primitive G (ENNReal.ofReal κ) P.W h₀ hε Y) ≤
      2 * Real.exp R * 2^m * M := by
  unfold primitive
  refine slice_bound h₀ hε G P ((-Complex.I) • Y) hf hM ?_
  intro t ht
  rw [smul_apply, norm_smul, norm_neg, Complex.norm_I, one_mul]
  exact hu t ht


theorem slice_difference (V : C(P.Time, Jet (domain ε) m))
    (hf : P.f ≤ R) (hM : 0 ≤ M)
    (hu : ∀ t : P.Time, (t:ℝ) ∈ S → ‖Y t - V t‖ ≤ M * P.allowance t) :
    P.sliceMass S (ell G (ENNReal.ofReal κ) P.W h₀ hε Y -
      ell G (ENNReal.ofReal κ) P.W h₀ hε V) ≤ 2 * Real.exp R * 2^m * M := by
  rw [← ell_sub]
  exact slice_bound h₀ hε G P _ hf hM hu

end slices

end GsqgSingular.Carrier.Principal
