/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyTransport

@[expose] public section

/-!
# Unforced residual comparison at a fixed physical length

Use the uncut velocity on the whole torus. The bound uses only a
C⁷ estimate of the reference solution at the chosen length scale.
The other solution need only be smooth on the common interval.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open UniformDecay FourierDeriv

variable {α δ B S t : ℝ} {f g : Field} {q G r : Path} {u v : Velocity} {R : ℝ → ℝ}

theorem Cut.full (hα : 1 < α) (hu : α < 2) (hf : SmoothPeriodic f) :
    compact α 1 f = Synthesis.velocity α f := by
  funext x
  simp [compact, physical, applied, law, PV.Convolution.action_full hα hu 1 hf,
    PV.Convolution.component]

theorem regular_bound (h : Regular S q) (δ : ℝ) (n : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc 0 S, SupBound δ n (q t) B := by
  choose A hA using fun w : Word => (path_reg h δ w).bounded
  refine ⟨∑ w ∈ words n, |A w|, Finset.sum_nonneg (fun _ _ => abs_nonneg _), ?_⟩
  intro t ht w hw x
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
  rw [(jet_reg (h.slice ht) δ w).2 y k, ← Real.norm_eq_abs]
  exact ((hA w t ht y hy).trans (le_abs_self _)).trans
    (Finset.single_le_sum (f := fun w => |A w|) (fun _ _ => abs_nonneg _) (mem_words.mpr hw))

theorem true_equation (hu : α ≤ 2) (h : Solves α f S q u) (ht : t ∈ Icc 0 S) (x : Point) :
    time S q t x + fderiv ℝ (q t) x (Synthesis.velocity α (q t) x) = 0 := by
  have hq := Lifetime.slice h ht
  have he : Synthesis.velocity α (q t) = u t :=
    FourierUnique.velocity_unique (Synthesis.velocity_smooth hu hq).continuous
      (EnergyUnique.velocity_slice h ht).continuous (Synthesis.velocity_periodic _ _)
      (h.velocityPeriodic _ ht) (Synthesis.velocity_law hu hq) (h.law _ ht)
  rw [he, time, (h.transport t ht x).derivWithin (uniqueDiffOn_Icc h.positive t ht)]
  exact neg_add_cancel _

def unforcedRate (α δ B : ℝ) : ℝ :=
  growth (factor α 1 δ) (Cut.constant α 0) 0 16 B

theorem unforcedRate_nonneg (hα : 1 < α) (hδ : 0 < δ) (hB : 0 ≤ B) :
    0 ≤ unforcedRate α δ B := by
  have hC : 0 ≤ Cut.constant α 0 :=
    zero_le_two.trans ((opConstant_ge hα).trans (le_max_left _ _))
  unfold unforcedRate growth factor
  positivity

theorem unforced_residual (hα : 1 < α) (hu : α < 2)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (hB : 0 ≤ B)
    (h : Solves α f S q u) (hG : Regular S G)
    (hb : ∀ s ∈ Ioo 0 S, SupBound δ 7 (G s) B)
    (hi : IntegrableOn R (Icc 0 S))
    (hR : ∀ s ∈ Icc 0 S, size δ (r s) ≤ R s)
    (hr : ∀ s ∈ Ioo 0 S, FinReg 6 (r s))
    (he : ∀ s ∈ Ioo 0 S, ∀ x, time S G s x +
      fderiv ℝ (G s) x (Synthesis.velocity α (G s) x) = r s x)
    (hs : (size δ (f - G 0) + ∫ s in (0:ℝ)..S, R s) *
      Real.exp (unforcedRate α δ B * S) < 1) (ht : t ∈ Icc 0 S) :
    size δ (q t - G t) ≤ (size δ (f - G 0) + ∫ s in (0:ℝ)..S, R s) *
      Real.exp (unforcedRate α δ B * S) := by
  have hq : Regular S q := ⟨h.positive,h.smooth,h.periodic⟩
  have hχ : Cut.Valid 0 1 := by
    refine ⟨contDiff_const,fun _ => rfl,fun _ => (by simp),?_⟩
    intro x
    change PV.radius x * ‖fderiv ℝ (fun _ : Point => (1:ℝ)) x‖ ≤ 0
    simp
  have hv : ContDiff ℝ ∞ (0 : VectorField) ∧ Periodic (0 : VectorField) ∧
      divergence (0 : VectorField) = 0 := by
    refine ⟨contDiff_const, fun _ _ => rfl, ?_⟩
    funext x
    simp [divergence]
  rw [← h.initial] at hs ⊢
  refine finite_comparison (χ := fun _ => 1) (X := 0) (d := fun _ => δ)
    hα hu zero_le_one le_rfl hB (unforcedRate_nonneg hα hδ hB)
    hq (FiniteTime.ClassicalPath.of_regular hG) continuousOn_const (fun _ _ => hδ)
    (fun _ _ => h₁) hi hR hr (fun _ _ => hχ) (fun _ _ => hv) ?_ hb ?_ ?_ ?_ hs ht
  · intro s _ i w _ _ x _
    have h₀ : exterior δ 0 i = 0 := by funext x; simp [exterior]
    change |jet δ w (exterior δ 0 i) x| ≤ 0
    rw [h₀, jet_zero]
    simp
  · intro s hs x
    simpa [active] using true_equation hu.le h (Ioo_subset_Icc_self hs) x
  · intro s hs x
    have hh := Ioo_subset_Icc_self hs
    simp only [Cut.modelVelocity, Cut.full hα hu (hq.slice hh),
      Cut.full hα hu (hG.slice hh), sub_self, Pi.zero_apply, one_smul, zero_add]
    exact he s hs x
  · intro s _
    exact ⟨0,hasDerivAt_const s δ, by simp [unforcedRate]⟩


/-- On every common subinterval of smooth existence there is one
Lipschitz constant determined by the reference solution and length.
The size restriction concerns only the initial discrepancy. -/
theorem unforced_stability (hα : 1 < α) (hu : α < 2)
    (hδ : 0 < δ) (h₁ : δ ≤ 1) (h : Solves α g S G v) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ {T : ℝ} {f : Field} {q : Path} {u : Velocity},
      T ≤ S → Solves α f T q u → size δ (f - g) * K < 1 →
      ∀ t ∈ Icc 0 T, size δ (q t - G t) ≤ size δ (f - g) * K := by
  have hreg : Regular S G := ⟨h.positive,h.smooth,h.periodic⟩
  obtain ⟨B,hB,hb⟩ := regular_bound hreg δ 7
  have hk := unforcedRate_nonneg hα hδ hB
  refine ⟨Real.exp (unforcedRate α δ B * S),
    Real.one_le_exp (mul_nonneg hk h.positive.le),?_⟩
  intro T f q u hT hq hs t ht
  have hv := Lifetime.restrict h hq.positive hT
  have hr : FinReg 6 0 := ⟨contDiff_const,fun _ _ => rfl⟩
  have hi : IntegrableOn (fun _ : ℝ => (0 : ℝ)) (Icc 0 T) := continuousOn_const.integrableOn_Icc
  have he : (size δ (f - G 0) + ∫ _ in (0:ℝ)..T, (0:ℝ)) *
      Real.exp (unforcedRate α δ B * T) ≤ size δ (f - g) * Real.exp (unforcedRate α δ B * S) := by
    simp only [h.initial, intervalIntegral.integral_zero, add_zero]
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hT hk)) (size_nonneg _ _)
  refine (unforced_residual (r := fun _ => 0) hα hu hδ h₁ hB hq
    ⟨hv.positive,hv.smooth,hv.periodic⟩ (fun s h => hb s ⟨h.1.le,h.2.le.trans hT⟩)
      hi (fun _ _ => (size_zero _).le) (fun _ _ => hr)
      (fun _ hs x => true_equation hu.le hv (Ioo_subset_Icc_self hs) x)
      (he.trans_lt hs) ht).trans he

end GsqgSingular.GlobalEnergy
