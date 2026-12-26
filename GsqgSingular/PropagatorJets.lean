module

public import GsqgSingular.PropagatorLift
public import GsqgSingular.PropagatorSpeed
public import GsqgSingular.PropagatorJetMoving

@[expose] public section

/-! # The integrated vertical inequality on the physical strip

This proves ev:jets for actual graph solutions with arbitrary integrable
sources, including the reversed estimate for homogeneous terminal data.
The supremum over the two closed components is taken after integrating
the norm at a fixed height.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Filter Horizontal.VerticalJet
open Hyperplane (Schedule)

variable {ε α a b d s t r C k δ : ℝ} {φ : ℝ → ℝ} {M j : ℕ} (w : StripProfile α ε φ)
    (S : Schedule a b d) {N X : ℝ → Jet (domain ε) M} {x : Jet (domain ε) M}

include w in
theorem nonempty_domain : Nonempty (domain ε) :=
  ⟨⟨1,Or.inr ⟨sub_le_self _ w.width.le,le_add_of_nonneg_right w.width.le⟩⟩⟩

include w in
theorem continuous_lowerNorm (M j : ℕ) :
    Continuous (fun u : Jet (domain ε) M => lowerNorm φ u j) := by
  by_cases hj : j = 0
  · simp only [lowerNorm,hj,↓reduceIte,← w.embed_norm]
    exact (w.embed M).continuous.norm
  simp only [lowerNorm,hj,↓reduceIte]
  exact continuous_finsetSum _ fun i _ => (component _ M i).continuous.norm

include w in
theorem speedCost_integrable (C k δ : ℝ) (j : ℕ)
    (hN : IntervalIntegrable N volume a b) (hc : ContinuousOn X (Icc a b)) (hab : a ≤ b) :
    IntervalIntegrable (fun u => speedCost φ α C (S.lam u*k) (S.shear u) δ j (X u) (N u))
      volume a b := by
  have hf : IntervalIntegrable (fun u => component _ M j (N u)) volume a b :=
    ⟨(component (domain ε) M j).integrable_comp hN.1,(component (domain ε) M j).integrable_comp hN.2⟩
  have hj := (((component (domain ε) M j).continuous.comp_continuousOn hc).norm).intervalIntegrable_of_Icc (μ := volume) hab
  have hl := (w.continuous_lowerNorm M j).comp_continuousOn hc
  have hs := (continuousOn_const (c := C)).mul
    (((continuousOn_const (c := (1:ℝ))).add S.cont_shear).add
      (continuousOn_const (c := δ^(2-α-1))))
  have hi := ((hf.norm.add (hj.const_mul (C*δ^(2-α)))).add
    ((hs.mul hl).intervalIntegrable_of_Icc (μ := volume) hab))
  exact hi.mul_continuousOn (by rw [uIcc_of_le hab]; exact (S.cont_lam.mul continuousOn_const).abs)

/-- Both directions of ev:jets, with the same sharp lower-order term
as in ev:cut and the original graph source rather than its derivative. -/
theorem ev_jets (h : w.SpeedEstimate M C)
    (hX : Solves (w.jetField S M k) (jetForcing S k N) a b r x X)
    (hN : IntervalIntegrable N volume a b) (hs : s ∈ Icc a b) (ht : t ∈ Icc s b)
    (hδ : δ ∈ Ioc 0 1) (hj : j ≤ M) :
    |jetNorm X j t - jetNorm X j s| ≤
      ∫ u in s..t, speedCost φ α C (S.lam u*k) (S.shear u) δ j (X u) (N u) := by
  let := w.nonempty_domain
  let g (u : ℝ) := speedCost φ α C (S.lam u*k) (S.shear u) δ j (X u) (N u)
  have hg : IntervalIntegrable g volume s t := by
    apply (w.speedCost_integrable S C k δ j hN hX.continuousOn (hs.1.trans hs.2)).mono_set
    rw [uIcc_of_le ht.1,uIcc_of_le (hs.1.trans hs.2)]
    exact Icc_subset_Icc hs.1 ht.2
  have hl (y : domain ε) :
      |‖jetAt _ M j y (X t)‖ - ‖jetAt _ M j y (X s)‖| ≤ ∫ u in s..t, g u := by
    refine complex_phase_bound _ (ω := fun u => w.angular (S.lam u*k) (S.shear u) y)
      hX hs ht hg ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact h (S.lam u*k) (S.shear u) δ (S.shear_nonneg _ (Icc_subset_Icc hs.1 ht.2 hu))
      hδ j hj (X u) (N u) y
  rw [abs_sub_le_iff]
  constructor
  · obtain ⟨y,hy⟩ := (jetNorm_greatest X j t).1
    refine (sub_le_sub (le_of_eq hy.symm) ((jetNorm_greatest X j s).2
      (mem_range_self y))).trans ((le_abs_self _).trans (hl y))
  · obtain ⟨y,hy⟩ := (jetNorm_greatest X j s).1
    refine (sub_le_sub (le_of_eq hy.symm) ((jetNorm_greatest X j t).2
      (mem_range_self y))).trans ?_
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hl y))

variable {A V D r₀ : ℝ} {ρ v : ℝ → ℝ} {bnd : ℕ → ℝ → ℝ} {g : ℕ → ℝ}

theorem earlyJetInput (h : w.SpeedEstimate M C) (hC : 0 ≤ C)
    (hk : 0 ≤ k) (hs : s ∈ Icc a b) (hδ : δ ∈ Ioc 0 1)
    (hA : ∀ u ∈ Icc a s, S.lam u ≤ A ∧ S.shear u ≤ A)
    (hv : ∀ u ∈ Icc a s, Real.exp (ρ u*k) * (1+|k|)^M * ‖w.embed M (X u)‖ ≤ V * v u)
    (hN : ∀ᵐ u ∂volume.restrict (Icc a s), Real.exp (ρ u*k) *
      (∑ i ∈ Finset.range (M+1), horizontal M k i * jetNorm N i u) ≤ D) :
    EarlyJetInput (w.jetField S M k) (jetForcing S k N) X N (fun u => ‖w.embed M (X u)‖)
      ρ v a s k (earlyCost α A C δ) (A*C*δ^(2-α)) V D := by
  refine ⟨fun _ _ => norm_nonneg _,hv,hN,?_⟩
  intro j hj y
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu' := Icc_subset_Icc_right hs.2 hu
  refine ⟨w.angular (S.lam u*k) (S.shear u) y,?_⟩
  rw [w.embed_norm]
  exact w.speed_early h hC (S.shear_nonneg _ hu') hδ hk (S.lam_nonneg _ hu')
    (hA u hu).1 (hA u hu).2 hj (X u) (N u) y

theorem lateJetInput {S : Schedule a 0 d} (h : w.SpeedEstimate M C) (hC : 0 ≤ C)
    (hk : 0 ≤ k) (hs : s ∈ Icc a 0) (hδ : δ ∈ Ioc 0 1)
    (hA : ∀ u ∈ Icc s 0, S.lam u ≤ A ∧ S.shear u ≤ A)
    (hv : ∀ u ∈ Icc s 0, Real.exp (ρ u*k) * (1+|k|)^M * ‖w.embed M (X u)‖ ≤ V * v u)
    (hN : ∀ j ≤ M, ∀ᵐ u ∂volume.restrict (Icc s 0),
      Real.exp (ρ u*k) * horizontal M k j * jetNorm N j u ≤ r₀*bnd j u*g j) :
    LateJetInput (w.jetField S M k) (jetForcing S k N) X N (fun u => ‖w.embed M (X u)‖)
      ρ v bnd g s k r₀ (lateCost A C) V (2-α) δ := by
  refine ⟨fun _ _ => norm_nonneg _,hv,hN,?_⟩
  intro j hj y
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  have hu' := Icc_subset_Icc_left hs.1 hu
  refine ⟨w.angular (S.lam u*k) (S.shear u) y,?_⟩
  rw [w.embed_norm]
  exact w.speed_late h hC (S.shear_nonneg _ hu') hδ hk (S.lam_nonneg _ hu')
    (hA u hu).1 (hA u hu).2 hj (X u) (N u) y

end GsqgSingular.Propagator.StripProfile
