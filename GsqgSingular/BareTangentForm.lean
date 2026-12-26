/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentDuhamelBound
public import GsqgSingular.BareTangentVariation

@[expose] public section

/-!
# The transported one-form and true Jacobian paths
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent
open TorusFlow
open OldFlow (Selected LinearPath CommonGrowth normE)
open MovingFrame (Mat traceless)

variable {T w δ B : ℝ} {U : Velocity}

def pathMatrix (h : Regular T U) (q : Icc 0 T) (x : Point) (r : ℝ) : Mat :=
  fderiv ℝ (U r) (track h q r x)

def variation (h : Regular T U) (q : Icc 0 T) (x v : Point) (r : ℝ) : Point :=
  fderiv ℝ (track h q r) x v

def label (h : Regular T U) (w : ℝ) (t : ℝ) (x : Point) : CoVec :=
  if ht : t ∈ Icc 0 T then w⁻¹ • (ContinuousLinearMap.snd ℝ ℝ ℝ).comp
    (fderiv ℝ (flow h ⟨t,ht⟩ (start h)) x) else 0

theorem pathMatrix_cont (h : Regular T U) (q : Icc 0 T) (x : Point) :
    ContinuousOn (pathMatrix h q x) (Icc 0 T) := by
  have hc : ContinuousOn (tracePath h q x) (Icc 0 T) :=
    fun s hs => (trace_solves h q x s hs).continuousWithinAt
  exact h.derivative.comp (continuousOn_id.prodMk hc) fun _ hs => ⟨hs,trivial⟩

theorem variation_self (h : Regular T U) (q : Icc 0 T) (x v : Point) :
    variation h q x v q = v := by
  have he : track h q q = id := funext (fun y => trace_start h q y)
  rw [variation,he,fderiv_id]
  rfl

theorem variation_path (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    (q : Icc 0 T) (x v : Point) :
    LinearPath (pathMatrix h q x) 0 T (variation h q x v) := by
  let G : Velocity := fun r => U r ∘ track h q r
  have hq := track_family h hu q
  have hg : Family (fun s : Icc 0 T => G s) := hu.comp hq
  let H := fun s => fderiv ℝ (G s) x v
  have hc : ContinuousOn H (Icc 0 T) := (time_continuous hg.deriv x).clm_apply continuousOn_const
  have hi : IntervalIntegrable H volume 0 T := hc.intervalIntegrable_of_Icc h.positive.le
  have he (t : ℝ) (ht : t ∈ Icc 0 T) :
      variation h q x v t - variation h q x v 0 = ∫ s in (0:ℝ)..t, H s :=
    first_increment (Q := track h q) (G := G) ht.1
      (family_restrict hq (Icc_subset_Icc_right ht.2))
      (family_restrict hg (Icc_subset_Icc_right ht.2))
      (fun y _ hr => track_rate h q y ⟨hr.1,hr.2.trans_le ht.2⟩) x v
  refine ⟨(Propagator.primitive_ac hi left_mem_uIcc (variation h q x v 0)).congr ?_,?_⟩
  · rw [uIcc_of_le h.positive.le]
    intro t ht
    exact (add_comm _ _).trans (sub_eq_iff_eq_add.mp (he t ht)).symm
  filter_upwards [OldFlow.ae_interior 0 T] with s hs ht
  exact track_variational h hu q x v (hs ht)

theorem label_eval (h : Regular T U) (w : ℝ) (q : Icc 0 T) (x v : Point) :
    label h w q x v = w⁻¹ * (variation h q x v 0).2 := by
  rw [label, dite_eq_left q.property]
  rfl

theorem label_pull (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    (w : ℝ) (q p : Icc 0 T) (x v : Point) :
    label h w p (flow h q p x) (fderiv ℝ (flow h q p) x v) = label h w q x v := by
  have hc : (flow h p (start h)) ∘ (flow h q p) = flow h q (start h) :=
    funext (flow_trans h q p (start h))
  have he := fderiv_comp x ((flow_spatial h hu p (start h)).1.differentiable (by simp) _)
    ((flow_spatial h hu q p).1.differentiable (by simp) _)
  rw [hc] at he
  simp only [label, dite_eq_left p.property, dite_eq_left q.property, he,
    smul_apply, ContinuousLinearMap.comp_apply]

theorem dual_bound (hδ : 0 < δ) (hB : 0 ≤ B)
    {ξ : CoVec} (h : ∀ v, PV.radius v ≤ δ → |ξ v| ≤ B) :
    δ * PV.radius (dual ξ) ≤ B := by
  have he : ξ (dual ξ) = PV.radius (dual ξ)^2 := by
    rw [eval_dual ξ, radius_sq]; ring
  rcases (PV.radius_nonneg (dual ξ)).eq_or_lt with hz|hz
  · rwa [← hz,mul_zero]
  have hp := div_pos hδ hz
  have h₁ := h ((δ / PV.radius (dual ξ)) • dual ξ) (by
    rw [euclidean_smul, abs_of_pos hp, div_mul_cancel₀ _ hz.ne'])
  rw [map_smul,smul_eq_mul,he,abs_of_pos (mul_pos hp (pow_pos hz 2))] at h₁
  exact (show δ * PV.radius (dual ξ) = δ / PV.radius (dual ξ) *
    PV.radius (dual ξ)^2 by field_simp).trans_le h₁

end GsqgSingular.BareTangent
