module

public import GsqgSingular.PropagatorEmbedding

@[expose] public section

/-! # Multiplication by the sign of the height

The two closed bands do not meet the origin. The multiplier is constant
in a neighborhood of each height, so that multiplying every derivative
component by the same sign defines an isometry on the entire jet space.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set Filter MeasureTheory Horizontal Horizontal.VerticalJet
open Hyperplane (FullGraph)
open Band (density both)
open scoped Topology

variable {ε α : ℝ} {φ : ℝ → ℝ} {M : ℕ} (w : StripProfile α ε φ)

def orientation (z : ℝ) := (Real.sign z:ℂ)

include w in
theorem sign_cases {z : ℝ} (hz : z ∈ domain ε) : z < 0 ∨ 0 < z := by
  rcases hz with hz|hz
  · exact Or.inl (by linarith only [w.thin,hz.2])
  · exact Or.inr (by linarith only [w.thin,hz.1])

include w in
theorem orientation_eq {z : ℝ} (hz : z ∈ domain ε) :
    orientation =ᶠ[𝓝 z] fun _ => orientation z := by
  rcases w.sign_cases hz with hn|hp
  · filter_upwards [gt_mem_nhds hn] with y hy
    rw [orientation,orientation,Real.sign_of_neg hn,Real.sign_of_neg hy]
  · filter_upwards [lt_mem_nhds hp] with y hy
    rw [orientation,orientation,Real.sign_of_pos hp,Real.sign_of_pos hy]

include w in
theorem orientation_norm {z : ℝ} (hz : z ∈ domain ε) : ‖orientation z‖ = 1 := by
  rcases w.sign_cases hz with hn|hp
  · simp [orientation,Real.sign_of_neg hn]
  · simp [orientation,Real.sign_of_pos hp]

def multiplier : C(domain ε,ℂ) :=
  ⟨(domain ε).domRestrict orientation,continuousOn_iff_continuous_domRestrict.mp
    (show ContinuousOn orientation (domain ε) from fun _ hz =>
      (continuousAt_const.congr (w.orientation_eq hz).symm).continuousWithinAt)⟩

theorem multiplier_pair : Pair (domain ε) w.multiplier 0 := by
  intro K hK _ _ y hy
  rw [rep_zero,Pi.zero_apply]
  apply (hasDerivWithinAt_const y K (orientation y)).congr_of_eventuallyEq_of_mem _ hy
  filter_upwards [self_mem_nhdsWithin,(w.orientation_eq (hK hy)).filter_mono
    nhdsWithin_le_nhds] with z hz he
  rw [Compactness.rep_of_mem _ (hK hz)]
  exact he

def flatJet (u : Jet (domain ε) M) : Jet (domain ε) M :=
  ofPieces _ M (fun i => w.multiplier * coord _ M i u) fun i => by
    simpa only [zero_mul,zero_add] using
      pair_mul _ w.multiplier_pair (pair_coord _ M u i)

theorem flatJet_coord (u : Jet (domain ε) M) (i : Fin (M+1)) :
    coord _ M i (w.flatJet u) = w.multiplier * coord _ M i u := rfl

theorem flatJet_coord_norm (u : Jet (domain ε) M) (i : Fin (M+1)) (z : domain ε) :
    ‖coord _ M i (w.flatJet u) z‖ = ‖coord _ M i u z‖ := by
  change ‖orientation z * coord _ M i u z‖ = _
  rw [norm_mul,w.orientation_norm z.property,one_mul]

theorem flatJet_norm (u : Jet (domain ε) M) : ‖w.flatJet u‖ = ‖u‖ := by
  rw [norm_eq_sum,norm_eq_sum]
  refine Finset.sum_congr rfl fun i _ => le_antisymm ?_ ?_
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    exact fun z => (w.flatJet_coord_norm u i z).trans_le (ContinuousMap.norm_coe_le_norm _ _)
  · apply (ContinuousMap.norm_le _ (norm_nonneg _)).mpr
    exact fun z => (w.flatJet_coord_norm u i z).symm.trans_le (ContinuousMap.norm_coe_le_norm _ _)

def flatLinear (M : ℕ) : Jet (domain ε) M →ₗ[ℂ] Jet (domain ε) M where
  toFun u := w.flatJet u
  map_add' u v := by
    apply Horizontal.VerticalJet.ext _ M
    intro i
    simp only [map_add,w.flatJet_coord,mul_add]
  map_smul' c u := by
    apply Horizontal.VerticalJet.ext _ M
    intro i
    simp only [RingHom.id_apply,map_smul,w.flatJet_coord,mul_smul_comm]

def flat (M : ℕ) : Jet (domain ε) M →L[ℝ] Jet (domain ε) M :=
  ((w.flatLinear M).mkContinuous 1 (fun u => by
    rw [one_mul]
    exact (w.flatJet_norm u).le)).restrictScalars ℝ

theorem flat_norm (u : Jet (domain ε) M) : ‖w.flat M u‖ = ‖u‖ := w.flatJet_norm u

theorem flat_apply (u : Jet (domain ε) M) {z : ℝ} (hz : z ∈ domain ε) :
    value 0 (w.flat M u) z = orientation z * value 0 u z := by
  rw [value,value,Compactness.rep_of_mem _ hz,Compactness.rep_of_mem _ hz,
    component_eq _ _ (Nat.zero_le M)]
  rfl

theorem embed_flat_ae (u : Jet (domain ε) M) :
    ∀ᵐ z ∂both (density φ), w.embed M (w.flat M u) z = orientation z * w.embed M u z := by
  filter_upwards [w.ae_domain,w.embed_ae (w.flat M u),w.embed_ae u] with z hz hf hu
  rw [hf,hu,w.flat_apply u hz]

theorem embed_flat_norm (u : Jet (domain ε) M) :
    ‖w.embed M (w.flat M u)‖ = ‖w.embed M u‖ := by
  rw [w.embed_norm,w.embed_norm,GraphKernel.tau,GraphKernel.tau]
  congr 1
  apply integral_congr_ae
  refine Eventually.of_forall fun t => ?_
  dsimp only
  by_cases ht : t ∈ domain ε
  · rw [w.flat_apply u ht,norm_mul,w.orientation_norm ht,one_mul]
  simp [signedProfile,GraphKernel.signed_support w.bump ht]

theorem embed_flat {u : Jet (domain ε) M} {Y : FullGraph (density φ)}
    (h : ∀ᵐ z ∂both (density φ), Y z = orientation z * w.embed M u z) :
    w.embed M (w.flat M u) = Y :=
  Lp.ext ((w.embed_flat_ae u).and h |>.mono fun _ hz => hz.1.trans hz.2.symm)

end GsqgSingular.Propagator.StripProfile
