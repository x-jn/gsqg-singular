/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowMeasurable
public import GsqgSingular.OldFlowPrefix

@[expose] public section

/-!
# Construction and estimates of a two-sided fundamental matrix

For every integrable trace-free matrix field the two columns from the
left endpoint determine the full propagator. No pasting of norms across
the discontinuities of a selected field occurs.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter MovingFrame FlowJacobian

variable {a b u v K : ℝ} {A : ℝ → Mat} {P : ℝ → ℝ → Mat}
  {X Y W : ℝ → Point} {g : ℝ → ℝ} {S : ℝ → Set Mat}

def columns (x y : Point) : Mat :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight x + (ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight y

def inverseColumns (x y : Point) : Mat := columns (y.2,-x.2) (-y.1,x.1)

theorem columns_apply (x y p : Point) : columns x y p = p.1 • x + p.2 • y := rfl

theorem inverse_apply (x y p : Point) : inverseColumns x y p = (FlowJacobian.wedge p y,FlowJacobian.wedge x p) := by
  ext <;> simp [inverseColumns,columns_apply,FlowJacobian.wedge] <;> ring

theorem basis_identity {x y : Point} (h : FlowJacobian.wedge x y = 1) (p : Point) :
    columns x y (inverseColumns x y p) = p := by
  rw [inverse_apply,columns_apply]
  unfold FlowJacobian.wedge at h
  ext <;> simp only [FlowJacobian.wedge,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;>
    linarith only [congrArg (fun r : ℝ => r*p.1) h,congrArg (fun r : ℝ => r*p.2) h]

theorem LinearPath.columns (hx : LinearPath A a b X) (hy : LinearPath A a b Y) (p : Point) :
    LinearPath A a b (fun r => OldFlow.columns (X r) (Y r) p) := by
  simp only [columns_apply]
  refine ⟨(hx.ac.const_smul p.1).add (hy.ac.const_smul p.2),?_⟩
  filter_upwards [hx.law,hy.law] with r h₁ h₂ h
  exact (((h₁ h).const_smul p.1).add ((h₂ h).const_smul p.2)).congr_deriv
    (by rw [map_add,map_smul,map_smul])

structure Fundamental (A : ℝ → Mat) (a b : ℝ) (P : ℝ → ℝ → Mat) : Prop where
  path : ∀ u ∈ Icc a b, ∀ p, LinearPath A a b (fun r => P u r p)
  initial : ∀ u ∈ Icc a b, ∀ p, P u u p = p
  represent : ∀ u ∈ Icc a b, ∀ v ∈ Icc a b,
    ∀ w, LinearPath A a b w → P u v (w u) = w v

theorem fundamental_exists (hab : a ≤ b) (hA : IntervalIntegrable A volume a b)
    (ht : ∀ᵐ r, r ∈ Icc a b → traceless (A r)) :
    ∃ P, Fundamental A a b P := by
  obtain ⟨X,hx,hx₀⟩ := linear_exists hab hA (1,0)
  obtain ⟨Y,hy,hy₀⟩ := linear_exists hab hA (0,1)
  have hw (r : ℝ) (hr : r ∈ Icc a b) : FlowJacobian.wedge (X r) (Y r) = 1 := by
    rw [hx.wedge_eq hy ht (left_mem_Icc.mpr hab) hr,hx₀,hy₀]
    norm_num [FlowJacobian.wedge]
  refine ⟨fun u v => (columns (X v) (Y v)).comp (inverseColumns (X u) (Y u)),?_,?_,?_⟩
  · intro u _ p
    exact hx.columns hy (inverseColumns (X u) (Y u) p)
  · intro u hu
    exact basis_identity (hw _ hu)
  · intro u hu v hv w h
    rw [ContinuousLinearMap.comp_apply,inverse_apply,h.wedge_eq hy ht hv hu,
      hx.wedge_eq h ht hv hu,← inverse_apply]
    exact basis_identity (hw _ hv) _

theorem Fundamental.trans (h : Fundamental A a b P) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    {t : ℝ} (ht : t ∈ Icc a b) (p : Point) : P v t (P u v p) = P u t p :=
  h.represent v hv t ht _ (h.path u hu p)

theorem Fundamental.cancel (h : Fundamental A a b P) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b)
    (p : Point) : P v u (P u v p) = p :=
  (h.trans hu hv hu p).trans (h.initial _ hu p)

theorem Fundamental.unique (h : Fundamental A a b P) {Q : ℝ → ℝ → Mat}
    (h' : Fundamental A a b Q) (hu : u ∈ Icc a b) (hv : v ∈ Icc a b) :
    P u v = Q u v := by
  apply ContinuousLinearMap.ext
  intro x
  have he := h.represent u hu v hv _ (h'.path u hu x)
  rw [h'.initial u hu] at he
  exact he

theorem bounded_integrable {K : ℝ} (hab : a ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc a b)))
    (hk : ∀ᵐ r, r ∈ Icc a b → ‖A r‖ ≤ K) :
    IntervalIntegrable A volume a b := by
  have hi : IntervalIntegrable (fun _ => K) volume a b := intervalIntegrable_const
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab] at hi ⊢
  exact Integrable.mono' hi hA ((ae_restrict_iff' measurableSet_Icc).mpr hk)

theorem CommonGrowth.integrable (h : CommonGrowth S g 0 b K)
    (hb : 0 ≤ b) (hA : IntervalIntegrable A volume 0 b) (hs : Selected S 0 b A)
    (ht : ∀ r ∈ Icc 0 b, ∀ M ∈ S r, traceless M)
    (hg : ∀ r ∈ Icc 0 b, 0 < g r) (hk : 0 ≤ K) :
    ∃ P, Fundamental A 0 b P ∧
      ∀ u ∈ Icc 0 b, ∀ v ∈ Icc u b, opE (P u v) = opE (P v u) ∧
        opE (P u v) ≤ K * (g v / g u) := by
  obtain ⟨P,hP⟩ := fundamental_exists hb hA
    ((show ∀ᵐ r, r ∈ Icc 0 b → A r ∈ hull (S r) from hs).mono
      fun _ h' hr => hull_traceless (h' hr) (ht _ hr))
  refine ⟨P,hP,?_⟩
  intro u hu v hv
  have hv' : v ∈ Icc 0 b := ⟨hu.1.trans hv.1,hv.2⟩
  exact h.propagator (Φ := P u) hs ht hu hv hg hk
    (fun x => (hP.path u hu x).restrict hu hv') (hP.initial u hu)
    (hP.cancel hv' hu) (hP.cancel hu hv')

theorem CommonGrowth.measurable (h : CommonGrowth S g 0 b K)
    {C : ℝ} (hb : 0 ≤ b)
    (hA : AEStronglyMeasurable A (volume.restrict (Icc 0 b)))
    (hC : ∀ᵐ r, r ∈ Icc 0 b → ‖A r‖ ≤ C) (hs : Selected S 0 b A)
    (ht : ∀ r ∈ Icc 0 b, ∀ M ∈ S r, traceless M)
    (hg : ∀ r ∈ Icc 0 b, 0 < g r) (hk : 0 ≤ K) :
    ∃ P, Fundamental A 0 b P ∧
      ∀ u ∈ Icc 0 b, ∀ v ∈ Icc u b, opE (P u v) = opE (P v u) ∧
        opE (P u v) ≤ K * (g v / g u) :=
  h.integrable hb (bounded_integrable hb hA hC) hs ht hg hk

end GsqgSingular.OldFlow
end
