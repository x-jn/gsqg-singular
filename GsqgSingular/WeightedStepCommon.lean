/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSigned
public import GsqgSingular.PropagatorJetMoving

@[expose] public section

/-!
# Fixed clock space

For comparing moving solutions all outputs are extended constantly on
the left. The extension is made only after solving on the actual time
interval. The inverse restriction and both weighted suprema below are
equalities, also for a jump in a weight at the joining point.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Propagator Hyperplane Horizontal.VerticalJet
open Band (Scales)

variable {ε α R s u k : ℝ} {φ : ℝ → ℝ} {M : ℕ}

def common (u : ℝ) (X : Course ε M s) : Course ε M u :=
  curve (extendLeft_continuousOn (extend_continuousOn X))

theorem common_apply (X : Course ε M s) (t : Icc u 0) :
    common u X t = extend X (max s t) := rfl

theorem common_extend (X : Course ε M s) {t : ℝ} (ht : t ∈ Icc u 0) :
    extend (common u X) t = extend X (max s t) := extend_on _ ht

theorem common_sub (u : ℝ) (X Y : Course ε M s) :
    common u (X-Y) = common u X - common u Y := by
  refine ContinuousMap.ext fun t => ?_
  rw [sub_apply,common_apply,common_apply,common_apply,extend_sub]
  rfl

theorem common_bar (u : ℝ) (X : Course ε M s) :
    common u (barPath X) = barPath (common u X) := by
  refine ContinuousMap.ext fun t => ?_
  rw [barPath_apply,common_apply,common_apply,extend_bar]
  rfl

theorem common_zero (u : ℝ) : common u (0 : Course ε M s) = 0 := by
  refine ContinuousMap.ext fun t => ?_
  rw [common_apply,extend_zero]; rfl

theorem common_odd (hs : s ≤ 0) (u : ℝ) {X : Course ε M s} (h : OddCoefficient X) :
    OddCoefficient (common u X) := by
  intro t
  rw [common_apply,extend_on _ (show max s t.val ∈ Icc s 0 from
    ⟨le_max_left _ _,max_le hs t.property.2⟩)]
  exact h _

def shrink (hs : u ≤ s) (X : Course ε M u) : Course ε M s :=
  curve ((extend_continuousOn X).mono (Icc_subset_Icc_left hs))

theorem shrink_apply (hs : u ≤ s) (X : Course ε M u) (t : Icc s 0) :
    shrink hs X t = X ⟨t,Icc_subset_Icc_left hs t.property⟩ :=
  extend_on X (Icc_subset_Icc_left hs t.property)

theorem shrink_common (hs : u ≤ s) (X : Course ε M s) : shrink hs (common u X) = X := by
  refine ContinuousMap.ext fun t => ?_
  rw [shrink_apply,common_apply]
  exact (congrArg (extend X) (max_eq_right t.property.1)).trans (extend_on _ t.property)

theorem shrink_sub (hs : u ≤ s) (X Y : Course ε M u) :
    shrink hs (X-Y) = shrink hs X - shrink hs Y := by
  refine ContinuousMap.ext fun t => ?_
  rw [sub_apply,shrink_apply,shrink_apply,shrink_apply,sub_apply]

theorem shrink_bar (hs : u ≤ s) (X : Course ε M u) :
    shrink hs (barPath X) = barPath (shrink hs X) := by
  refine ContinuousMap.ext fun t => ?_
  rw [barPath_apply,shrink_apply,shrink_apply,barPath_apply]

theorem shrink_even (hs : u ≤ s) {N : Course ε M u} (h : EvenPotential N) :
    EvenPotential (shrink hs N) := by
  intro t
  rw [shrink_apply]
  exact h _

theorem common_curve {X : ℝ → Jet (domain ε) M} (hs : s ≤ 0)
    (hX : ContinuousOn X (Icc s 0)) (u : ℝ) :
    common u (curve hX) = curve (extendLeft_continuousOn hX) := by
  refine ContinuousMap.ext fun t => ?_
  rw [common_apply,extend_on _ (show max s t.val ∈ Icc s 0 from
    ⟨le_max_left _ _,max_le hs t.property.2⟩)]
  rfl

variable {X : ℝ → Jet (domain ε) M} (w : StripProfile α ε φ) (σ : Scales (α-1) R ε)

theorem energy_common (u : ℝ) (hs : s ≤ 0) (hX : ContinuousOn X (Icc s 0))
    (ρ v : ℝ → ℝ) (hk : 0 ≤ k) :
    graphEnergy (energyMap w σ M) ρ v k (common u (curve hX)) =
      vSup u ρ v M k (extendLeft s (pairPath σ w.bump.profile (fun t => w.embed M (X t)))) := by
  rw [common_curve hs]
  have hc : ContinuousOn (extendLeft s X) (Icc u 0) := extendLeft_continuousOn hX
  have h := graphEnergy_eq (energyMap w σ M) hc ρ v k
  rw [abs_of_nonneg hk] at h
  exact h

theorem jets_common (u : ℝ) (hs : s ≤ 0) (hX : ContinuousOn X (Icc s 0))
    (ρ : ℝ → ℝ) (W : ℕ → ℝ → ℝ) (hk : 0 ≤ k) :
    graphJets ρ W k (common u (curve hX)) = verticalSup u s ρ W k X := by
  rw [common_curve hs]
  have hc : ContinuousOn (extendLeft s X) (Icc u 0) := extendLeft_continuousOn hX
  funext j
  have h := graphJets_eq hc ρ W k j
  rw [abs_of_nonneg hk] at h
  exact h

theorem energy_actual (hs : u ≤ s) (hX : ContinuousOn X (Icc s 0))
    {ρ v : ℝ → ℝ} (hρ : ContinuousOn ρ (Icc u 0)) (hv : MonotoneOn v (Icc u 0))
    (hv₀ : 0 < v u) (k : ℝ) {t : ℝ} (ht : t ∈ Icc s 0) :
    Real.exp (ρ t*k) * (1+|k|)^M * ‖w.embed M (X t)‖ ≤
      vSup u ρ v M k (extendLeft s (pairPath σ w.bump.profile
        (fun r => w.embed M (X r)))) * v t := by
  have hc : ContinuousOn (extendLeft s X) (Icc u 0) := extendLeft_continuousOn hX
  have h := energy_at σ w.bump.profile (Icc_subset_Icc_left hs ht) hρ hv hv₀
    ((w.embed M).continuous.comp_continuousOn hc) M k
  simp only [Function.comp_apply,extendLeft,max_eq_right ht.1] at h
  exact h

end GsqgSingular.WeightedStep
