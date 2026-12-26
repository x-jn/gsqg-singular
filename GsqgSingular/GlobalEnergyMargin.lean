/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyFrame
public import Mathlib.Analysis.Calculus.ContDiff.Bounds

@[expose] public section

/-!
# From constant neighborhoods of the scalar to exterior margins

The ambient period cell and the width of each exterior layer may be
unrelated. The derivative estimate for the velocity on a plateau
requires a scalar bound and a constant neighborhood, with no bounds
for derivatives of that layer. The argument sums over a finite family.
-/

noncomputable section
open MeasureTheory Filter Set
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open FourierDeriv

variable {α δ ν ρ : ℝ} {e f g : Field} {w : Word} {X Y : VectorField}

theorem jet_le_iterated (hf : SmoothPeriodic f) (w : Word) (x : Point) :
    |jet 1 w f x| ≤ ‖iteratedFDeriv ℝ w.length f x‖ := by
  induction w using List.reverseRecOn generalizing f with
  | nil => simp only [jet,List.length_nil,norm_iteratedFDeriv_zero,Real.norm_eq_abs,le_refl]
  | append_singleton w i ih =>
    rw [jet_snoc, List.length_append, List.length_singleton]
    refine (ih (step_reg hf 1 i)).trans ?_
    have h : ‖(1:ℝ) • axis i‖ = 1 := by cases i <;> simp [axis, Prod.norm_def]
    have hb := norm_iteratedFDeriv_clm_apply_const (n := w.length) (x := x)
      (c := (1:ℝ) • axis i) (hf.1.fderiv_right (m := ∞) (by simp)).contDiffAt (by simp)
    rw [norm_iteratedFDeriv_fderiv, h, one_mul] at hb
    exact hb

theorem smaller_width (hδ : 0 < δ) (hρ : δ ≤ ρ) (hw : w ≠ []) :
    δ ^ w.length / δ ≤ ρ ^ ((w.length:ℝ)-1) := by
  have hn : (1:ℝ) ≤ w.length := by
    exact_mod_cast (List.length_pos_iff.mpr hw)
  rw [← Real.rpow_natCast, ← Real.rpow_sub_one hδ.ne']
  exact Real.rpow_le_rpow hδ.le hρ (sub_nonneg.mpr hn)

theorem margin_component (hc : ContDiff ℝ ∞ X) (hp : Periodic X)
    (hδ : 0 < δ) (hρ : δ ≤ ρ) (hw : w ≠ []) (i : Bool) (x : Point) :
    |jet δ w (exterior δ X i) x| ≤
      ρ ^ ((w.length : ℝ)-1) * ‖iteratedFDeriv ℝ w.length
        (fun y => PV.Convolution.component i (X y)) x‖ := by
  have has : SmoothPeriodic (fun y => proj i (X y)) :=
    ⟨(proj i).contDiff.comp hc, fun y k => congrArg (proj i) (hp y k)⟩
  have he : (fun y => PV.Convolution.component i (X y)) =
      (fun y => proj i (X y)) := by cases i <;> rfl
  rw [he, exterior_derivative (X := fun _ => X) (t := 0) hc hp, abs_mul,
    abs_of_pos (div_pos (pow_pos hδ _) hδ)]
  exact mul_le_mul (smaller_width hδ hρ hw) (jet_le_iterated has w x) (abs_nonneg _)
    (Real.rpow_nonneg (hδ.le.trans hρ) _)

theorem Margin.add {A B : ℝ} {u v : Field} (hu : SmoothPeriodic u) (hv : SmoothPeriodic v)
    (h : Margin δ u e A) (k : Margin δ v e B) : Margin δ (u+v) e (A+B) := by
  intro w hw hn x hx
  rw [jet_add hu hv, Pi.add_apply]
  exact (abs_add_le _ _).trans (add_le_add (h w hw hn x hx) (k w hw hn x hx))

theorem exterior_add (δ : ℝ) (X Y : VectorField) (i : Bool) :
    exterior δ (X+Y) i = exterior δ X i + exterior δ Y i := by
  funext x
  simp only [exterior,Pi.add_apply,map_add,mul_add]

theorem velocity_sum_two (hu : α ≤ 2) (hf : SmoothPeriodic f) (hg : SmoothPeriodic g) :
    Synthesis.velocity α (f+g) = Synthesis.velocity α f + Synthesis.velocity α g := by
  have h := sub_velocity hu (add_reg hf hg) hg
  rw [add_sub_cancel_right] at h
  exact (eq_sub_iff_add_eq.mp h).symm

theorem velocity_zero (hu : α ≤ 2) : Synthesis.velocity α 0 = 0 := by
  have h : SmoothPeriodic 0 := ⟨contDiff_const,fun _ _ => rfl⟩
  simpa only [sub_self] using sub_velocity hu h h


theorem Cut.compact_square (α d : ℝ) (O : Cut.Rotation) (f : Field) :
    Cut.compact α (PV.Convolution.mask d O) f = PV.Convolution.squareVelocity α d O f := by
  funext x
  simp only [Cut.compact, physical, applied, Cut.law, PV.Convolution.squareVelocity, one_mul]

theorem Cut.square_model (ha : 1 < α) (hb : α < 2) {d : ℝ} (hd : 0 < d)
    {O : Cut.Rotation} (hO : ∀ z, PV.radius (O z) = PV.radius z)
    (hf : SmoothPeriodic f) (X : VectorField) (a : ℝ) (g : Field) :
    Cut.modelVelocity α a X (PV.Convolution.mask d O) f g =
      X + a • PV.Convolution.exteriorVelocity α d O f +
        a • PV.Convolution.squareVelocity α d O g := by
  rw [Cut.modelVelocity, Cut.compact_square, Cut.compact_square,
    PV.Convolution.exteriorVelocity_eq ha hb hd hO hf]

/-- An interior point of a common plateau contributes no derivative
of the error. The derivative bound on the exterior is needed only on
the complement of this open set inside the union of the two supports. -/
theorem support_error {U : Set Point} (ho : IsOpen U) (h : EqOn f g U) :
    tsupport (f-g) ⊆ (tsupport f ∪ tsupport g) \ U := by
  have hs : Function.support (f-g) ⊆ (tsupport f ∪ tsupport g) \ U := by
    intro x hx
    refine ⟨?_, fun hu => hx (sub_eq_zero.mpr (h hu))⟩
    by_cases hz : f x = 0
    · exact Or.inr (subset_closure (show g x ≠ 0 from fun hg =>
        hx (by simp [hz,hg])))
    · exact Or.inl (subset_closure hz)
  exact closure_minimal hs ((isClosed_tsupport f).union (isClosed_tsupport g) |>.sdiff ho)

variable {ι : Type} {I : Finset ι} {F : ι → Field} {r μ : ι → ℝ}

theorem sum_reg (hF : ∀ k ∈ I, SmoothPeriodic (F k)) :
    SmoothPeriodic (∑ k ∈ I, F k) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact ⟨contDiff_const,fun _ _ => rfl⟩
  | @insert k I hk ih =>
    rw [Finset.sum_insert hk]
    exact add_reg (hF _ (Finset.mem_insert_self _ _))
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

theorem velocity_sum (hu : α ≤ 2) (hF : ∀ k ∈ I, SmoothPeriodic (F k)) :
    Synthesis.velocity α (∑ k ∈ I, F k) = ∑ k ∈ I, Synthesis.velocity α (F k) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, velocity_zero hu]
  | @insert k I hk ih =>
    have hj := fun j (h : j ∈ I) => hF j (Finset.mem_insert_of_mem h)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      velocity_sum_two hu (hF k (Finset.mem_insert_self _ _)) (sum_reg hj), ih hj]

theorem sum_margin (hu : α ≤ 2) {C : ℝ} (hF : ∀ k ∈ I, SmoothPeriodic (F k))
    (hm : ∀ k ∈ I, ∀ i, Margin δ (exterior δ (Synthesis.velocity α (F k)) i) e (C * μ k))
    (i : Bool) :
    Margin δ (exterior δ (Synthesis.velocity α (∑ k ∈ I, F k)) i) e
      (C * ∑ k ∈ I, μ k) := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, velocity_zero hu, mul_zero,
      show exterior δ 0 i = 0 by funext x; simp [exterior]]
    intro w _ _ x _
    simp [jet_zero]
  | @insert k I hk ih =>
    have hj := fun j (h : j ∈ I) => hF j (Finset.mem_insert_of_mem h)
    have hfk := hF k (Finset.mem_insert_self _ _)
    rw [Finset.sum_insert hk, Finset.sum_insert hk,
      velocity_sum_two hu hfk (sum_reg hj), exterior_add, mul_add]
    exact Margin.add
      (exterior_reg (Synthesis.velocity_smooth hu hfk) (Synthesis.velocity_periodic _ _) δ i)
      (exterior_reg (Synthesis.velocity_smooth hu (sum_reg hj))
        (Synthesis.velocity_periodic _ _) δ i)
      (hm k (Finset.mem_insert_self _ _) i)
      (ih hj (fun j h => hm j (Finset.mem_insert_of_mem h)))


/-- Uniform bound for exterior derivatives from plateau separation.
The radii rₖ and amplitudes μₖ can vary independently across layers.
No derivative of Fₖ occurs in the premises. -/
theorem margin_of_plateaux (ha : 1 < α) (hb : α < 2) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {δ : ℝ}, 0 < δ → ∀ (I : Finset ι) (F : ι → Field) (r μ : ι → ℝ) (e : Field),
      (∀ k ∈ I, SmoothPeriodic (F k)) → (∀ k ∈ I, δ ≤ r k) → (∀ k ∈ I, 0 ≤ μ k) →
      (∀ k ∈ I, ∀ x, |F k x| ≤ μ k * r k ^ α) →
      (∀ k ∈ I, ∀ x ∈ tsupport e, ∀ y, PV.radius (y-x) ≤ r k / 4 → F k y = F k x) →
      let X := Synthesis.velocity α (∑ k ∈ I, F k)
      (ContDiff ℝ ∞ X ∧ Periodic X ∧ divergence X = 0) ∧
        ∀ i, Margin δ (exterior δ X i) e (C * ∑ k ∈ I, μ k) := by
  choose C hC h using PV.Convolution.plateau_scaled ha hb
  let M := ∑ n ∈ Finset.range 7, C n
  have hM (n : ℕ) (hn : n ≤ 6) : C n ≤ M :=
    Finset.single_le_sum (f := C) (fun l _ => (hC l).le) (Finset.mem_range.mpr (by omega))
  refine ⟨M,(hC 0).trans_le (hM 0 (by decide)), ?_⟩
  intro δ hδ I F r μ e hF hr hμ hA hp
  have hf := sum_reg hF
  have hv := Synthesis.velocity_smooth hb.le hf
  have hper := Synthesis.velocity_periodic α (∑ k ∈ I, F k)
  refine ⟨⟨hv, hper, divergence_free (hv.of_le (by simp)) hper
    (Synthesis.velocity_law hb.le hf)⟩, sum_margin hb.le hF ?_⟩
  intro k hk i w hw hn x hx
  have h₀ := h w.length (r k) (hδ.trans_le (hr k hk)) (F k) (hF k hk)
    (μ k) (hA k hk) x (hp k hk x hx) i
  exact (margin_component (Synthesis.velocity_smooth hb.le (hF k hk))
    (Synthesis.velocity_periodic _ _) hδ (hr k hk) hw i x).trans
    (h₀.trans (mul_le_mul_of_nonneg_right (hM _ hn) (hμ k hk)))

end GsqgSingular.GlobalEnergy
