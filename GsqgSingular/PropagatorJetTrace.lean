module

public import GsqgSingular.PropagatorBackward
public import GsqgSingular.PropagatorSelection

@[expose] public section

/-! # The graph trace of the selected solution

The homogeneous backward normal gives a graph by solving the same
equation on the vertical jet space. Its energy bound is transferred
without dividing by the amplitude of that normal or the selected
line coefficient. The prescribed bracket can be arbitrary, covering
the principal wave as well.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Horizontal.VerticalJet Set MeasureTheory

variable {E : Set ℝ} [CompactSpace E] [Nonempty E] {M : ℕ}
    {A : ℝ → Jet E M →L[ℝ] Jet E M} {F : ℝ → Jet E M}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b u C B K D : ℝ}

/-- Ev:trace from the backward energy bound D, the terminal graph
bound K, and the pointwise phase and cutoff estimate. -/
theorem selected_jet_trace (hA : ContinuousOn A (Icc a b)) (hF : IntervalIntegrable F volume a b)
    (ι : Jet E M →L[ℝ] H) (R : Jet E M →L[ℝ] Jet E M) (J : H →L[ℝ] H)
    (hR : ∀ x, ‖R x‖ ≤ ‖x‖) (hι : ∀ x, ‖ι (R x)‖ = ‖ι x‖)
    (hu : u ∈ Icc a b) (y : Jet E M) (z : ℝ)
    (hK : 1 ≤ K) (ht : ‖y‖ ≤ K * ‖ι y‖) (hD : 0 ≤ D)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hsmall : C * (u-a) ≤ 1/2)
    (he : ∀ r ∈ Icc a u, ‖ι (flow hA u r y)‖ ≤ D * ‖ι (flow hA u a y)‖)
    (h : ∀ j ≤ M, ∀ w : E, ∀ᵐ r ∂volume.restrict (Icc a u),
      let Y := fun t => flow hA u t y
      ∃ ω : ℝ, jetSpeed j w (Y r) (A r (Y r)) ω ≤ C * jetNorm Y j r +
        B * (‖ι (Y r)‖ + ∑ i ∈ Finset.range j, jetNorm Y i r)) :
    let Z := tracePath hA hF ι R J a u y z a
    ‖Z‖ ≤ (3 + 2*B*(u-a))^(M+1) * K * D * ‖ι Z‖ := by
  let Y := fun t => flow hA u t y
  let I := K * (D * ‖ι (Y a)‖)
  have hK₀ := zero_le_one.trans hK
  have ha := left_mem_Icc.mpr (hu.1.trans hu.2)
  have hb : Solves A 0 a u u y Y := (flow_solves hA hu y).restrict ha hu
  have hi : ‖y‖ ≤ I := by
    have h₀ : ‖ι (Y u)‖ ≤ D * ‖ι (Y a)‖ := he u (right_mem_Icc.mpr hu.1)
    rw [hb.2.1] at h₀
    exact ht.trans (mul_le_mul_of_nonneg_left h₀ hK₀)
  have hbound : ‖Y a‖ ≤ (3 + 2*B*(u-a))^(M+1) * I := by
    refine jet_trace hb (right_mem_Icc.mpr hu.1) hi hB hC hsmall ?_ a (left_mem_Icc.mpr hu.1)
    intro j hj w
    filter_upwards [ae_restrict_mem measurableSet_Icc,h j hj w] with r hr hw
    obtain ⟨ω,hω⟩ := hw
    have hle : ‖ι (Y r)‖ ≤ I :=
      (he r hr).trans (le_mul_of_one_le_left (mul_nonneg hD (norm_nonneg _)) hK)
    rw [Pi.zero_apply,add_zero]
    exact ⟨ω,hω.trans (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (add_le_add hle le_rfl) hB))⟩
  dsimp only
  rw [tracePath_start hA hF ι R J ha,traceInitial,map_smul,norm_smul,norm_smul,hι]
  refine (mul_le_mul_of_nonneg_left ((hR (Y a)).trans hbound) (norm_nonneg _)).trans_eq ?_
  unfold I Y
  ring

end GsqgSingular.Propagator
