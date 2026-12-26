module

public import GsqgSingular.PropagatorNormalContinuity

@[expose] public section

/-! # Uniform dependence of single-mode jets on the common horizon

The left endpoints may vary and the supplied sources can be the zero
extensions of the active sources. Their values before the active
interval do not enter the solution. The norm of the source difference
is integrated before multiplication by λ k.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal.VerticalJet
open Band (Scales density)
open Hyperplane (Schedule FullGraph Graph Choice graphMap graphFlat)
open scoped Topology

variable {ε α R a b s d k : ℝ} {φ : ℝ → ℝ} {M : ℕ}
    (w : StripProfile α ε φ) (S : Schedule s b d)
    {N X : ℝ → Jet (domain ε) M} {x : Jet (domain ε) M}

theorem rotated_integrable (hN : IntervalIntegrable N volume a b) :
    IntervalIntegrable (fun r => Complex.I • N r) volume a b :=
  hN.continuousOn_smul continuousOn_const

theorem jetMoving_eqOn (hs : s ∈ Icc a b) (hk : 0 ≤ k)
    (hN : IntervalIntegrable N volume a b)
    (hX : Solves (w.jetField S M k) (jetForcing S k N) s b s x X) :
    EqOn (moving (w.extendedField_cont S M hs hk)
      ((extendSchedule S hs hk).source_integrable (hs.1.trans hs.2) (rotated_integrable hN))
      hs s x) (extendLeft s X) (Icc a b) := by
  have ha := (w.extendedField_cont S M hs hk).mono (Icc_subset_Icc_left hs.1)
  have hf := restrict_integrable hs ((extendSchedule S hs hk).source_integrable
    (hs.1.trans hs.2) (rotated_integrable hN))
  have hx : Solves (w.extendedField S M hs hk)
      ((extendSchedule S hs hk).source (fun r => Complex.I • N r)) s b s x X := by
    refine ⟨hX.1,hX.2.1,?_⟩
    filter_upwards [hX.2.2] with r hr ht
    have he : (extendSchedule S hs hk).source (fun r => Complex.I • N r) r =
        jetForcing S k N r := by
      change (S.lam (max s r) * k) • Complex.I • N r = _
      rw [max_eq_right ht.1,← smul_assoc,Complex.real_smul,mul_comm _ Complex.I]
      rfl
    rw [w.extendedField_eq S M hs hk ht,he]
    exact hr ht
  have hs₀ := left_mem_Icc.mpr hs.2
  have hu := solves_unique ha hf hs₀ (solveInt_solves ha hf hs₀ x) hx
  exact fun t ht => hu (show max s t ∈ Icc s b from ⟨le_max_left _ _,max_le hs.2 ht.2⟩)

variable {I : Type*} {l : Filter I} {s' d' k' : I → ℝ} (S' : ∀ i, Schedule (s' i) b (d' i))
    {N' X' : I → ℝ → Jet (domain ε) M} {x' : I → Jet (domain ε) M}

theorem jet_tendstoUniformlyOn
    (hs : s ∈ Icc a b) (hs' : ∀ i, s' i ∈ Icc a b)
    (hk : 0 ≤ k) (hk' : ∀ i, 0 ≤ k' i)
    (hlam : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).lam)
      (extendLeft s S.lam) l (Icc a b))
    (hshear : TendstoUniformlyOn (fun i => extendLeft (s' i) (S' i).shear)
      (extendLeft s S.shear) l (Icc a b))
    (hf : Tendsto k' l (𝓝 k)) (hu : Tendsto s' l (𝓝 s))
    (hN : IntervalIntegrable N volume a b) (hN' : ∀ i, IntervalIntegrable (N' i) volume a b)
    (hg : Tendsto (fun i => ∫ r in a..b, ‖N r - N' i r‖) l (𝓝 0))
    (hX : Solves (w.jetField S M k) (jetForcing S k N) s b s x X)
    (hX' : ∀ i, Solves (w.jetField (S' i) M (k' i))
      (jetForcing (S' i) (k' i) (N' i)) (s' i) b (s' i) (x' i) (X' i))
    (hx : Tendsto x' l (𝓝 x)) :
    TendstoUniformlyOn (fun i => extendLeft (s' i) (X' i)) (extendLeft s X) l (Icc a b) := by
  have he := extendSchedule_converges S S' hs hs' hk hk' hlam hshear hf
  have hg' : Tendsto (fun i => ∫ r in a..b, ‖Complex.I • N r - Complex.I • N' i r‖)
      l (𝓝 0) := by
    simpa only [← smul_sub,norm_smul,Complex.norm_I,one_mul] using hg
  have h := he.initial_value (w.continuous_graphMatrix M).continuousOn
    (rotated_integrable hN) (fun i => rotated_integrable (hN' i)) hs hs' hg' hu hx
  exact (h.congr_right (w.jetMoving_eqOn S hs hk hN hX)).congr
    (.of_forall fun i => w.jetMoving_eqOn (S' i) (hs' i) (hk' i) (hN' i) (hX' i))

end GsqgSingular.Propagator.StripProfile
