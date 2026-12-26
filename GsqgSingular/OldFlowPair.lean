/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowImpulse
public import GsqgSingular.OldFlowBorel

@[expose] public section

/-!
# Encoding pairs of piecewise, perturbed trajectories

A certificate records the difference of the two positions at the ends
and the charge of the difference of the forces and jumps. Intermediate
chords need only lie in the given convex sets. Two consecutive
certificates can be joined without keeping either selector fixed on
the other interval.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory MovingFrame TorusFlow
set_option maxRecDepth 4096

variable {D : ℝ → Set Mat} {A B : ℝ → Mat} {k d η : ℝ → ℝ} {a b c m n S : ℝ}
    {x y z : Point} {U V : Velocity} {P : ℝ → Set Point} {X Y E : ℝ → Point}

theorem Reach.change_matrix (h : Reach (linearField A) k a x b y m)
    (he : ∀ᵐ t, t ∈ Icc a b → A t = B t) : Reach (linearField B) k a x b y m := by
  induction h with
  | arc h =>
    refine .arc ⟨h.time,h.path,h.density,h.nonneg,h.force,?_⟩
    filter_upwards [he,h.deriv] with t ht hh hr
    rw [linearField,← ht hr]
    exact hh hr
  | jump hm h => exact .jump hm h
  | trans h₁ h₂ l r =>
    exact .trans (l (he.mono fun _ h ht => h (Icc_subset_Icc_right h₂.time ht)))
      (r (he.mono fun _ h ht => h (Icc_subset_Icc_left h₁.time ht)))

def Paired (D : ℝ → Set Mat) (S : ℝ) (k : ℝ → ℝ) (a : ℝ) (x : Point)
    (b : ℝ) (y : Point) (m : ℝ) : Prop :=
  ∃ A, AEStronglyMeasurable A (volume.restrict (Icc 0 S)) ∧
    Selected D 0 S A ∧ Reach (linearField A) k a x b y m

theorem Paired.trans (h : Paired D S k a x b y m) (h' : Paired D S k b y c z n) :
    Paired D S k a x c z (m+n) := by
  obtain ⟨A,hA,hsel,hp⟩ := h
  obtain ⟨B,hB,hsel',hp'⟩ := h'
  refine ⟨(Iic b).piecewise A B,
    AEStronglyMeasurable.piecewise measurableSet_Iic.nullMeasurableSet hA.restrict hB.restrict,?_,
    .trans (hp.change_matrix ?_) (hp'.change_matrix ?_)⟩
  · filter_upwards [hsel,hsel'] with t h₁ h₂ ht
    by_cases htb : t ∈ Iic b
    · rw [piecewise_eq_of_mem _ _ _ htb]
      exact h₁ ht
    · rw [piecewise_eq_of_notMem _ _ _ htb]
      exact h₂ ht
  · exact Eventually.of_forall fun _ ht => (piecewise_eq_of_mem _ _ _ ht.2).symm
  · filter_upwards [ae_interior b c] with t ht hmem
    exact (piecewise_eq_of_notMem _ _ _ (not_le.mpr (ht hmem).1)).symm

theorem regular_gradient (h : Regular S U) (ht : a ∈ Icc 0 S) (P : Set Point) :
    ContinuousOn (fderiv ℝ (U a)) P :=
  (h.derivative.comp_continuous (continuous_const.prodMk continuous_id)
    (fun _ => ⟨ht,trivial⟩)).continuousOn

theorem Paired.jump (hU : Regular S U) (V : Velocity)
    (h0 : ∀ t ∈ Icc 0 S, (0:Point) ∈ P t) (hm : 0 ≤ m)
    (hj : normE (y-x) ≤ k a * m) : Paired (samples U V P) S k a x a y m := by
  let A := fun t => fderiv ℝ (U t) (0:Point)
  have hc : ContinuousOn A (Icc 0 S) :=
    hU.derivative.comp (continuousOn_id.prodMk continuousOn_const) (fun _ ht => ⟨ht,trivial⟩)
  refine ⟨A,hc.aestronglyMeasurable measurableSet_Icc,?_,.jump hm hj⟩
  exact Eventually.of_forall fun t ht =>
    mem_hull (Or.inl (mem_image_of_mem _ (h0 t ht)))

/-- No global measurability of the position functions is required. -/
theorem arc_extension (h : AbsolutelyContinuousOnInterval X a b) :
    ∃ Z : ℝ → Point, Measurable Z ∧ EqOn Z X (Icc a b) ∧ ∀ t ∉ Icc a b, Z t = 0 := by
  classical
  have hc : ContinuousOn X (Icc a b) := h.continuousOn.mono Icc_subset_uIcc
  exact ⟨(Icc a b).piecewise X (fun _ => 0),
    hc.measurable_piecewise continuousOn_const measurableSet_Icc,
    fun _ ht => piecewise_eq_of_mem _ _ _ ht,fun _ ht => piecewise_eq_of_notMem _ _ _ ht⟩

def blend (U V : Velocity) (η : ℝ → ℝ) : Velocity :=
  fun t x => η t • U t x + (1-η t) • V t x

theorem Paired.arc (hU : Regular S U) (hV : Regular S V)
    (hP : ∀ t ∈ Icc 0 S, Convex ℝ (P t)) (h0 : ∀ t ∈ Icc 0 S, (0:Point) ∈ P t)
    (hη : Measurable η) (hw : ∀ᵐ t, t ∈ Icc 0 S → η t ∈ Icc 0 1)
    (hs : Icc a b ⊆ Icc 0 S) (hab : a ≤ b)
    (hx : AbsolutelyContinuousOnInterval X a b) (hy : AbsolutelyContinuousOnInterval Y a b)
    (hxy : ∀ t ∈ Icc a b, X t ∈ P t ∧ Y t ∈ P t)
    (he : ∀ᵐ t, t ∈ Icc a b → HasDerivAt (X-Y)
      (blend U V η t (X t) - blend U V η t (Y t) + E t) t)
    (hd : IntervalIntegrable d volume a b) (hd' : ∀ᵐ t, t ∈ Icc a b → 0 ≤ d t)
    (hf : ∀ᵐ t, t ∈ Icc a b → normE (E t) ≤ k t * d t) :
    Paired (samples U V P) S k a (X a - Y a) b (X b - Y b) (∫ t in a..b, d t) := by
  obtain ⟨X',hxm,hx₁,hx₂⟩ := arc_extension hx
  obtain ⟨Y',hym,hy₁,hy₂⟩ := arc_extension hy
  let M := mixedMean U V X' Y' η
  have hm : Selected (samples U V P) 0 S M := by
    refine mixedMean_selected hP (fun _ ht => regular_gradient hU ht _)
      (fun _ ht => regular_gradient hV ht _) ?_
    filter_upwards [hw] with t ht hr
    refine ⟨?_,?_,ht hr⟩
    · by_cases he' : t ∈ Icc a b
      · rw [hx₁ he']
        exact (hxy t he').1
      · rw [hx₂ t he']
        exact h0 t hr
    · by_cases he' : t ∈ Icc a b
      · rw [hy₁ he']
        exact (hxy t he').2
      · rw [hy₂ t he']
        exact h0 t hr
  have hq : Piece (linearField M) k a b (X-Y) E d := by
    refine ⟨hab,hx.sub hy,hd,hd',hf,?_⟩
    filter_upwards [he] with t ht hr
    refine (ht hr).congr_deriv ?_
    obtain ⟨htx,hty⟩ := hxy t hr
    have hline (W : Velocity) (hW : Regular S W) :
        meanPath W X' Y' t (X t - Y t) = W t (X t) - W t (Y t) := by
      rw [meanPath,hx₁ hr,hy₁ hr]
      exact average_apply (hP t (hs hr)) htx hty (regular_gradient hW (hs hr) _)
        (fun x _ => hW.differentiable t (hs hr) x)
    simp only [linearField,M,mixedMean,Pi.sub_apply,mat_add,
      mat_smul,hline U hU,hline V hV,smul_sub,blend]
    abel
  exact ⟨M,mixedMean_measurable hU hV hxm hym hη,hm,.arc hq⟩

end GsqgSingular.OldFlow
end
