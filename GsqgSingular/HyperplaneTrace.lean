module

public import GsqgSingular.HyperplaneTiny

@[expose] public section

/-!
# Initial data and backward normal estimates

The homogeneous normal on the prescribed time interval is the input to
the backward graph estimate in `ev:trace`. At very small frequencies
the energy of the initial graph also contains the horizontal derivative
factor of the early source.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Filter Set GsqgSingular.Propagator
open Band (Scales Profile)

variable {a e t u b N M : ℝ}

namespace Evolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
variable {S : Evolution E a t b} {F : ℝ → E} {y : E}

/-- The initial datum is the rotation of a multiple of a homogeneous
solution whose scale is controlled on its full interval. -/
theorem pathTo_line (hB : S.Bounds N) (hu : u ∈ Icc a t) (hy : y ≠ 0)
    (ht : S.NonnegOnPlane u y) (hm : Real.sqrt (factor b N) ≤ M)
    (hF : IntervalIntegrable F volume a t) (z : ℝ) :
    ∃ (c : ℝ) (U : ℝ → E), Propagator.Solves S.A 0 a u u y U ∧
      S.pathTo hF u y z a = c • S.J.op (U a) ∧
      ∀ r ∈ Icc a u, U r ≠ 0 ∧ |c| * ‖U r‖ ≤ M * ‖S.pathTo hF u y z a‖ := by
  let W := S.restrict le_rfl hu.2
  have hi := hF.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hu))
  have ha := left_mem_Icc.mpr hu.1
  obtain ⟨c,hc⟩ := W.selected_line hu.1 y z hi
  have heq : S.pathTo hF u y z a = c • S.J.op (W.auxiliary y a) :=
    (S.pathTo_selected hF hu y z hi ha).trans hc
  refine ⟨c,W.auxiliary y,flow_solves W.contA (right_mem_Icc.mpr hu.1) y,heq,?_⟩
  intro r hr
  refine ⟨W.auxiliary_nonzero hy hr,?_⟩
  have hn := ((hyperplane (S := W) (hB.restrict le_rfl hu.2) ht ha).2 r hr).2
  rw [heq,norm_smul,Real.norm_eq_abs,S.J.norm,mul_left_comm M]
  exact mul_le_mul_of_nonneg_left (hn.trans (mul_le_mul_of_nonneg_right hm
    (norm_nonneg _))) (abs_nonneg c)

end Evolution

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε δ L μ l k η r₀ : ℝ}
variable {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}

namespace Window

def ending (_v : Window ν q R L μ l k η r₀ e w P Y) :=
  if l * μ ≤ Band.sigma ν q (l*k) 0 then t else e

variable (v : Window ν q R L μ l k η r₀ e w P Y)

theorem ending_mem : v.ending ∈ Icc a t := by
  unfold ending
  split
  · exact right_mem_Icc.mpr (v.join.1.trans v.join.2)
  · exact v.join

theorem ending_plane (s : Scales q R ε) (p : Profile ε ν) :
    (w.evolution s p v.freq.1.le).NonnegOnPlane v.ending Y := by
  unfold ending
  split
  · exact v.plane s p
  · rename_i hn
    obtain ⟨rfl,rfl⟩ := v.choice.zero s p (mul_pos (v.tuned.pos s p) v.freq.1) (lt_of_not_ge hn)
    exact w.mean_plane s p _ v.join

end Window

/-- The normal estimate behind `ev:trace`. The time u and the normal
are those of the actual solution, also in the branch u = e. -/
theorem trace_large (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {a e t l k r₀ : ℝ} {w : Schedule a t ((Q ^ 3)⁻¹)}
        {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν} {F : ℝ → Graph ν}
        (v : Window ν q R L (scaleMu L) l k (Real.sqrt Q)⁻¹ r₀ e w P Y),
        t - a ≤ Q ^ 2 → (∀ r ∈ Icc a t, w.lam r + w.shear r ≤ Q ^ n) →
        ∀ hF : IntervalIntegrable F volume a t,
        ∃ (c : ℝ) (U : ℝ → Graph ν),
          Propagator.Solves (w.evolution s p v.freq.1.le).A 0 a v.ending v.ending Y U ∧
          v.path s p hF a = c • (pairRotation _).op (U a) ∧
          ∀ r ∈ Icc a v.ending, U r ≠ 0 ∧
            |c| * ‖U r‖ ≤ Q ^ (30*n+200) * ‖v.path s p hF a‖ := by
  filter_upwards [junction_losses s p n] with L hu
  intro Q a e t l k r₀ w P Y F v hlen hw hF
  obtain ⟨N,hN,_,hJ⟩ := hu w v.freq.1.le v.freq.2 v.join hlen hw
  have hb := startFactor_nonneg hN.pos N
  have hle := le_mul_of_one_le_right (Real.sqrt_nonneg (factor ((Q ^ 3)⁻¹ / 2) N))
    (le_add_of_nonneg_left hb : 1 ≤ startFactor ((Q ^ 3)⁻¹ / 2) N + 1)
  exact Evolution.pathTo_line hN v.ending_mem v.choice.nonzero (v.ending_plane s p)
    (hle.trans ((le_add_of_nonneg_left hb).trans hJ)) hF 0

/-- For differentiated graph sources the factor k remains explicit
after removal of the upper bound for the physical frequency scale. -/
theorem tiny_source (s : Scales q R ε) (p : Profile ε ν) (n : ℕ) :
    ∀ᶠ L : ℝ in atTop, let Q := scaleQ L
      ∀ {a e t l k r₀ I : ℝ} {w : Schedule a t ((Q ^ 3)⁻¹)}
        {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν} {G : ℝ → Graph ν}
        (v : Window ν q R L (scaleMu L) l k (Real.sqrt Q)⁻¹ r₀ e w P Y),
        k ≤ Q⁻¹ → t - a ≤ Q ^ 2 → (∀ r ∈ Icc a t, w.lam r + w.shear r ≤ Q ^ n) →
        ∀ hF : IntervalIntegrable (fun r => (w.lam r * k) • G r) volume a t,
          0 ≤ I → (∀ᵐ r, r ∈ Icc a e → ‖G r‖ ≤ I) →
          ∀ r ∈ Icc a e, ‖v.path s p hF r‖ ≤ Q ^ (31*n+200) * k * I := by
  filter_upwards [tiny_large s p n] with L ht
  intro Q a e t l k r₀ I w P Y G v hk hlen hw hF hi hI r hr
  have hq : 0 < Q := scaleQ_pos L
  have hb : ∀ᵐ r, r ∈ Icc a e → ‖(w.lam r * k) • G r‖ ≤ k * (Q ^ n * I) := by
    filter_upwards [hI] with u hu
    intro hu'
    have hs := Icc_subset_Icc_right v.join.2 hu'
    have h₀ := w.lam_nonneg _ hs
    have h₁ := (le_add_of_nonneg_right (w.shear_nonneg _ hs)).trans (hw _ hs)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h₀ v.freq.1.le),
      mul_comm (w.lam u),mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul h₁ (hu hu') (norm_nonneg _) (by positivity))
      v.freq.1.le
  refine (ht v hk hlen hw hF (mul_nonneg (pow_nonneg hq.le n) hi) hb r hr).trans_eq ?_
  rw [show 31*n+200 = (30*n+200)+n by omega,pow_add]
  ring

end GsqgSingular.Hyperplane
