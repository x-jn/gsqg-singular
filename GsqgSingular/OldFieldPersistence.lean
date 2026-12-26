/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldHyperbolic
public import GsqgSingular.Endpoint
public import GsqgSingular.FlowReflection
public import GsqgSingular.Local

@[expose] public section

/-!
# A true unforced trajectory from the selected nonlinear graph

The persistence interval below can depend on the cell, the amplitude and
the selected frequency. No estimate here bounds it below by a full
stretching interval.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.OldField
open FirstProfile Stretch MovingFrame Synthesis TorusFlow

variable {α S δ r c : ℝ} {f : Field} {θ : Path} {u : Velocity}

def determinant (A : Mat) := (entries A).a * (entries A).d - (entries A).b * (entries A).c

def Hyperbolic (m : ℝ) (A : Mat) : Prop :=
  0 < (entries A).b ∧ 0 < (entries A).c ∧
  m < (entries A).b*(entries A).c ∧ determinant A < -m

theorem hyperbolic_open (m : ℝ) : IsOpen {A | Hyperbolic m A} := by
  have ha : Continuous (fun A : Mat => (entries A).a) := by unfold entries; fun_prop
  have hb : Continuous (fun A : Mat => (entries A).b) := by unfold entries; fun_prop
  have hc : Continuous (fun A : Mat => (entries A).c) := by unfold entries; fun_prop
  have hd : Continuous (fun A : Mat => (entries A).d) := by unfold entries; fun_prop
  exact (isOpen_lt continuous_const hb).inter ((isOpen_lt continuous_const hc).inter
    ((isOpen_lt continuous_const (hb.mul hc)).inter
      (isOpen_lt ((ha.mul hd).sub (hb.mul hc)) continuous_const)))

theorem velocity_initial (hu : α ≤ 2) (h : Solves α (center f) S θ u)
    (hf : SmoothPeriodic f) : u 0 = velocity α f := by
  have ht := left_mem_Icc.mpr h.positive.le
  have hl := h.law 0 ht
  rw [h.initial] at hl
  exact FourierUnique.velocity_unique ((of_solves h).differentiable 0 ht).continuous
    (velocity_smooth hu hf).continuous (h.velocityPeriodic _ ht) (velocity_periodic _ _)
    hl (Shift.velocity_sub_const hf.1.continuous (velocity_law hu hf) _)

theorem short_interval {P : ℝ → Prop} (hS : 0 < S) (hP : ∀ᶠ t in 𝓝[Icc 0 S] 0, P t) :
    ∃ T ∈ Ioc 0 S, ∀ t ∈ Icc 0 T, P t := by
  obtain ⟨ε,hε,h⟩ := Metric.mem_nhdsWithin_iff.mp (show {t | P t} ∈ 𝓝[Icc 0 S] 0 from hP)
  refine ⟨min S (ε/2),⟨lt_min hS (half_pos hε),min_le_left _ _⟩,?_⟩
  intro t ht
  refine h ⟨?_,⟨ht.1,ht.2.trans (min_le_left _ _)⟩⟩
  rw [Metric.mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg ht.1]
  exact (ht.2.trans (min_le_right _ _)).trans_lt (half_lt_self hε)

theorem short_hyperbolic (h : Solves α f S θ u)
    (hp : Hyperbolic c (fderiv ℝ (u 0) 0)) :
    ∃ T ∈ Ioc 0 S, ∀ t ∈ Icc 0 T, Hyperbolic c (fderiv ℝ (u t) 0) := by
  have hc : ContinuousOn (fun t => fderiv ℝ (u t) 0) (Icc 0 S) :=
    (of_solves h).derivative.comp (continuousOn_id.prodMk continuousOn_const)
      (fun _ ht => ⟨ht,trivial⟩)
  exact short_interval h.positive
    ((hc.continuousWithinAt (left_mem_Icc.mpr h.positive.le)).eventually
      ((hyperbolic_open c).mem_nhds hp))

theorem passive_short_plateau (h : TorusFlow.Regular S u) (hδ : 0 < δ)
    (hP : ∀ x : Point, |x.2| ≤ δ/2 → f x = f 0) :
    ∃ T ∈ Ioc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Point, |x.2| ≤ δ/4 → passive h f t x = f 0 := by
  obtain ⟨M,hM⟩ := compact_bound h.continuous h.periodic
  have he : ∀ᶠ t in 𝓝[Icc 0 S] 0, (M:ℝ)*t < δ/4 := by
    have hc : Continuous (fun t : ℝ => (M:ℝ)*t) := continuous_const.mul continuous_id
    exact (hc.continuousWithinAt (x := 0) (s := Icc 0 S)).eventually
      (gt_mem_nhds (by simpa using (show 0 < δ/4 by positivity)))
  obtain ⟨T,hT,ht⟩ := short_interval h.positive he
  refine ⟨T,hT,?_⟩
  intro t hm x hx
  have ht' : t ∈ Icc 0 S := Icc_subset_Icc_right hT.2 hm
  obtain ⟨X,hX,hs⟩ := exists_trajectory h ht' x
  have hg := (convex_Icc (0:ℝ) S).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := X) (f' := fun t => u t (X t)) hs (fun t ht => hM _ ht _)
    (left_mem_Icc.mpr h.positive.le) ht'
  have h₀ := passive_trace h f hs ht'
  rw [hX] at h₀
  rw [hX,sub_zero,Real.norm_eq_abs,abs_of_nonneg hm.1] at hg
  have hy := (norm_snd_le _).trans hg
  rw [Prod.snd_sub,Real.norm_eq_abs] at hy
  refine h₀.trans (hP _ ?_)
  linarith only [ht _ hm,hx,hy,abs_sub_abs_le_abs_sub (X 0).2 x.2,abs_sub_comm (X 0).2 x.2]

theorem short_plateau (h : Solves α f S θ u) (hδ : 0 < δ)
    (hP : ∀ x : Point, |x.2| ≤ δ/2 → f x = f 0) :
    ∃ T ∈ Ioc 0 S, ∀ t ∈ Icc 0 T, ∀ x : Point, |x.2| ≤ δ/4 → θ t x = f 0 := by
  obtain ⟨T,hT,hpar⟩ := passive_short_plateau (of_solves h) hδ hP
  exact ⟨T,hT,fun t ht x hx => (congrFun (active_eq h (Icc_subset_Icc_right hT.2 ht)) x).trans
    (hpar _ ht x hx)⟩

theorem center_bound {A : ℝ} (hf : SmoothPeriodic f) (hr : ∀ x, f x ∈ Icc 0 A) :
    ∀ x, |center f x| ≤ A := by
  have h₀ : 0 ≤ mean f := mul_nonneg (inv_nonneg.mpr (sq_nonneg _))
    (integral_nonneg (fun x => (hr x).1))
  have hA : mean (fun _ => A) = A := by
    apply Complex.ofReal_injective
    rw [← FourierUnique.fourier_zero,fourier_constant_zero]
  have hfi : IntegrableOn f cell := hf.1.continuous.continuousOn.integrableOn_compact
    (show IsCompact cell from isCompact_Icc)
  have hci : IntegrableOn (fun _ => A) cell := (continuous_const (y := A)).continuousOn.integrableOn_compact
    (show IsCompact cell from isCompact_Icc)
  have h₁ : mean f ≤ A :=
    (show mean f ≤ mean (fun _ => A) from
      mul_le_mul_of_nonneg_left (integral_mono hfi hci (fun x => (hr x).2))
        (inv_nonneg.mpr (sq_nonneg _))).trans_eq hA
  intro x
  unfold center
  exact abs_le.mpr ⟨by linarith only [h₁,(hr x).1],by linarith only [h₀,(hr x).2]⟩

theorem episode (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ)
    (hf : SmoothPeriodic f) (he : Function.Even f)
    (hb : ∀ x, f x ∈ Icc 0 (δ^α))
    (hP : ∀ x : Point, |x.2| ≤ δ/2 → f x = f 0) (hh : Hyperbolic c (jac α f)) :
    Datum (center f) ∧ ∃ (T : ℝ) (θ : Path) (u : Velocity), Solves α (center f) T θ u ∧
      ∀ t ∈ Icc 0 T, (∀ x, |θ t x| ≤ δ^α) ∧
        (∀ x : Point, |x.2| ≤ δ/4 → θ t x = center f 0) ∧
        u t 0 = 0 ∧ Hyperbolic c (fderiv ℝ (u t) 0) := by
  have hd := centered_datum hf
  obtain ⟨S,θ,u,h⟩ := Lifetime.initial_existence (uniformDuration ha hu.le) hd.regular
  have hh' : Hyperbolic c (fderiv ℝ (u 0) 0) := by
    rw [velocity_initial hu.le h hf]
    exact hh
  have hp' (x : Point) (hx : |x.2| ≤ δ/2) : center f x = center f 0 := by
    rw [center,hP x hx]; rfl
  have he' (x : Point) : center f (-x) = center f x := by simp only [center,he x]
  obtain ⟨A,hA,h₀⟩ := short_hyperbolic h hh'
  obtain ⟨B,hB,h₁⟩ := short_plateau h hδ hp'
  have hT : 0 < min A B := lt_min hA.1 hB.1
  have hT' := (min_le_left A B).trans hA.2
  refine ⟨hd,min A B,θ,u,Lifetime.restrict h hT hT',?_⟩
  intro t ht
  have hmem := Icc_subset_Icc_right hT' ht
  refine ⟨?_,h₁ t (Icc_subset_Icc_right (min_le_right _ _) ht),?_,
    h₀ t (Icc_subset_Icc_right (min_le_left _ _) ht)⟩
  · intro x
    obtain ⟨X,hx,hX⟩ := exists_trajectory (of_solves h) hmem x
    rw [← hx,transported h hX hmem]
    exact center_bound hf hb _
  have hv := (FlowReflection.symmetry ha hu.le h he' hmem 0).2
  rw [neg_zero] at hv
  exact neg_eq_self.mp hv.symm

theorem selected_episode (ha : 1 < α) (hu : α < 2) :
    ∃ (e μ₀ η c : ℝ) (φ : ℝ → ℝ), 0 < e ∧ 0 < μ₀ ∧ 0 < η ∧ 0 < c ∧ Band.Bump e φ ∧
    ∀ μ ∈ Ioo 0 μ₀, ∃ (k : ℝ) (w : ℝ → ℂ), 0 < k ∧ Band.SmoothWave e φ (α-1) k μ w ∧
    ∀ r ∈ Ioc 0 η, ∀ R : ℝ, 0 < R → ∃ δ ∈ Ioc 0 R, ∃ (g : Field),
      SmoothPeriodic g ∧ Function.Even g ∧
      (∀ z : Point, ‖z‖ ≤ 1 → g (δ • z) = sheet φ k w r z) ∧
      let θ₀ := center (δ^α • g)
      Datum θ₀ ∧ ∃ (T : ℝ) (θ : Path) (u : Velocity), Solves α θ₀ T θ u ∧
        ∀ t ∈ Icc 0 T, (∀ x, |θ t x| ≤ δ^α) ∧
          (∀ x : Point, |x.2| ≤ δ/4 → θ t x = θ₀ 0) ∧
          u t 0 = 0 ∧ Hyperbolic (c*r) (fderiv ℝ (u t) 0) := by
  obtain ⟨e,μ₀,η,c,φ,he,hμ,hη,hc,hp,h⟩ := hyperbolic_cell ha hu
  refine ⟨e,μ₀,η,c/2,φ,he,hμ,hη,half_pos hc,hp,?_⟩
  intro μ hm
  obtain ⟨k,w,hk,hw,hg⟩ := h μ hm
  refine ⟨k,w,hk,hw,?_⟩
  intro r hr R hR
  obtain ⟨δ,hδ,g,hreg,heven,hb,hplateau,heq,hM⟩ := hg r hr R hR
  have hδ' := Real.rpow_pos_of_pos hδ.1 α
  have h₀ := hplateau 0 (by simpa using (half_pos hδ.1).le)
  refine ⟨δ,hδ,g,hreg,heven,heq,episode ha hu hδ.1 (GlobalEnergy.smul_reg hreg _)
    (fun x => congrArg (δ^α * ·) (heven x)) ?_ ?_ ⟨hM.1,hM.2.1,?_,?_⟩⟩
  · intro x
    exact ⟨mul_nonneg hδ'.le (hb x).1,mul_le_of_le_one_right hδ'.le (hb x).2⟩
  · intro x hx
    exact congrArg (δ^α * ·) ((hplateau x hx).trans h₀.symm)
  · exact lt_of_lt_of_le (by linarith only [mul_pos hc hr.1]) hM.2.2.1
  exact hM.2.2.2.trans_lt (by linarith only [mul_pos hc hr.1])

end GsqgSingular.OldField
end
