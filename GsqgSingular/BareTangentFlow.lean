/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentTransport
public import GsqgSingular.FlowMaterial

@[expose] public section

/-!
# The actual periodic two-time flow

The variational equation follows by differentiating the flow integral
in its spatial parameter. The transport estimate then needs only the
geometric inclusion for the derivative of the actual flow.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff Topology
namespace GsqgSingular.BareTangent
open TorusFlow
open PV.Convolution (component)

variable {a b t T : ℝ} {U : Velocity}

theorem family_restrict {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → Point → E} (hf : Family (fun s : Icc a b => F s)) {c d : ℝ}
    (h : Icc c d ⊆ Icc a b) : Family (fun s : Icc c d => F s) :=
  hf.reindex (a := fun s : Icc c d => (⟨s.val,h s.property⟩ : Icc a b))
    (continuous_subtypeVal.subtype_mk _)

theorem first_increment {Q G : Velocity} (hab : a ≤ b)
    (hq : Family (fun s : Icc a b => Q s)) (hg : Family (fun s : Icc a b => G s))
    (hd : ∀ y, ∀ s ∈ Ioo a b, HasDerivAt (fun t => Q t y) (G s y) s)
    (x v : Point) :
    fderiv ℝ (Q b) x v - fderiv ℝ (Q a) x v = ∫ s in a..b, fderiv ℝ (G s) x v := by
  rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc]
  simpa only [iteratedFDeriv_one_apply] using
    time_increment (Q := Q) (F := G) hab hg
      (hq.slice ⟨a,left_mem_Icc.mpr hab⟩) (hq.slice ⟨b,right_mem_Icc.mpr hab⟩)
      (time_continuous hq) hd x (fun _ : Fin 1 => v)

theorem variational {Q G : Velocity} (ht : t ∈ Ioo a b)
    (hq : Family (fun s : Icc a b => Q s)) (hg : Family (fun s : Icc a b => G s))
    (hd : ∀ y, ∀ s ∈ Ioo a b, HasDerivAt (fun r => Q r y) (G s y) s)
    (x v : Point) :
    HasDerivAt (fun r => fderiv ℝ (Q r) x v) (fderiv ℝ (G t) x v) t := by
  have hc : ContinuousOn (fun s => fderiv ℝ (G s) x v) (Icc a b) :=
    (time_continuous hg.deriv x).clm_apply continuousOn_const
  have he : (fun s => fderiv ℝ (Q s) x v) =ᶠ[𝓝 t]
      (fun s => (∫ r in a..s, fderiv ℝ (G r) x v) + fderiv ℝ (Q a) x v) := by
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    rw [← first_increment hs.1 (family_restrict hq (Icc_subset_Icc_right hs.2))
      (family_restrict hg (Icc_subset_Icc_right hs.2))
      (fun y r hr => hd y r ⟨hr.1,hr.2.trans_le hs.2⟩) x v, sub_add_cancel]
  have hh := intervalIntegral.integral_hasDerivAt_right
    ((hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
    ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
    (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))
  exact (hh.add_const (fderiv ℝ (Q a) x v)).congr_of_eventuallyEq he

def track (h : Regular T U) (p : Icc 0 T) : Velocity := fun t x => tracePath h p x t

theorem track_family (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    (p : Icc 0 T) : Family (fun s : Icc 0 T => track h p s) :=
  family_flow (P := Icc 0 T) (U := fun _ => U) (fun _ => h) (hu.reindex continuous_snd)
    (continuous_const (y := p)) continuous_id

theorem track_rate (h : Regular T U) (p : Icc 0 T) (x : Point) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => track h p r x) (U t (track h p t x)) t :=
  (trace_solves h p x t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

theorem track_variational (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    (p : Icc 0 T) (x v : Point) (ht : t ∈ Ioo 0 T) :
    HasDerivAt (fun r => fderiv ℝ (track h p r) x v)
      (fderiv ℝ (U t) (track h p t x) (fderiv ℝ (track h p t) x v)) t := by
  have hf := track_family h hu p
  have hi := Ioo_subset_Icc_self ht
  have ht' := variational (Q := track h p) (G := fun r => U r ∘ track h p r)
    ht hf (hu.comp hf) (fun y _ hs => track_rate h p y hs) x v
  rw [fderiv_comp x ((hu.slice ⟨t,hi⟩).differentiable (by simp) _)
    ((hf.slice ⟨t,hi⟩).differentiable (by simp) _)] at ht'
  exact ht'

/-- Extend the time-indexed pullback to total real time for calculus.
All assertions below are on the slab. -/
def pull (h : Regular T U) (p : Icc 0 T) (f : Field) : Path :=
  fun s => if hs : s ∈ Icc 0 T then f ∘ flow h ⟨s,hs⟩ p else 0

theorem pull_eq (h : Regular T U) (p : Icc 0 T) (f : Field) (ht : t ∈ Icc 0 T) :
    pull h p f t = f ∘ flow h ⟨t,ht⟩ p := dite_eq_left ht

theorem pull_self (h : Regular T U) (p : Icc 0 T) (f : Field) : pull h p f p = f := by
  rw [pull_eq h p f p.property]
  exact funext (fun x => by rw [Function.comp_apply, flow_identity])

theorem pull_family (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    (p : Icc 0 T) {f : Field} (hf : ContDiff ℝ ∞ f) :
    Family (fun s : Icc 0 T => pull h p f s) := by
  rw [show (fun s : Icc 0 T => pull h p f s) =
      (fun s : Icc 0 T => f ∘ flow h s p) from funext fun s => pull_eq h p f s.property]
  exact (Family.constant hf).comp
    (family_flow (P := Icc 0 T) (U := fun _ => U) (fun _ => h) (hu.reindex continuous_snd)
      continuous_id (continuous_const (y := p)))

theorem pull_material (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    (p : Icc 0 T) {f : Field} (hf : ContDiff ℝ ∞ f) (ht : t ∈ Icc 0 T) (x : Point) :
    HasDerivWithinAt (fun s => pull h p f s x)
      (-(fderiv ℝ (pull h p f t) x (U t x))) (Icc 0 T) t := by
  let q : Icc 0 T := ⟨t,ht⟩
  have hs := material_of_spatial (q := pull h p f) (pull_family h hu p hf)
    (trace_solves h q x) ht
  have hh : tracePath h q x t = x := trace_start h q x
  rw [hh] at hs
  apply hs
  intro r hr
  rw [pull_eq h p f hr, pull_eq h p f ht]
  exact congrArg f (flow_trans h q ⟨r,hr⟩ p x)

variable {A M ε : ℝ} {m : ℕ} {S : ℝ → Set Point} {V : ℝ → Point → Set Point} {σ : ℝ → ℝ}

theorem pull_bound (h : Regular T U) (hu : Family (fun s : Icc 0 T => U s))
    (p q : Icc 0 T) (hpq : p ≤ q)
    (hA : 1 ≤ A) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hsmall : T * (4 * (m:ℝ)^2 * ε * (1+ε)^m) ≤ 1)
    {f : Field} (hf : ContDiff ℝ ∞ f) (hbase : Bound (S p) (V p) A m f M)
    (hσ : ∀ s ∈ Icc 0 T, 0 < σ s)
    (hin : ∀ s ∈ Icc 0 T, ∀ z ∈ S s, ∀ u, PV.radius u ≤ σ s → u ∈ V s z)
    (hhigh : ∀ s ∈ Icc 0 T, ∀ z ∈ S s, ∀ i : Bool,
      Higher (V s z) z m (fun y => component i (U s y)) (σ s) ε)
    (hgeo : ∀ t s : Icc 0 T, s ≤ t → ∀ z ∈ S t,
      flow h t s z ∈ S s ∧ ∀ v ∈ V t z, fderiv ℝ (flow h t s) z v ∈ V s (flow h t s z)) :
    Bound (S q) (V q) A m (f ∘ flow h q p) (2*M) := by
  have hsub : Icc p.val T ⊆ Icc 0 T := Icc_subset_Icc_left p.property.1
  have hsmall' : (T-p.val) * (4 * (m:ℝ)^2 * ε * (1+ε)^m) ≤ 1 :=
    (mul_le_mul_of_nonneg_right (sub_le_self _ p.property.1) (by positivity)).trans hsmall
  rw [← pull_eq h p f q.property]
  have hb : Bound (S p) (V p) A m (pull h p f p) M := by rwa [pull_self]
  refine propagate (F := pull h p f) (U := U) (S := S) (V := V) (σ := σ) hA hM he hsmall'
    (family_restrict (pull_family h hu p hf) hsub) (family_restrict hu hsub)
    ?_ hb (fun s hs => hσ s (hsub hs)) (fun s hs => hin s (hsub hs))
    (fun s hs => hhigh s (hsub hs)) ?_ q ⟨hpq,q.property.2⟩
  · intro s hs x
    have hs' : s ∈ Ioo 0 T := ⟨p.property.1.trans_lt hs.1,hs.2⟩
    exact (pull_material h hu p hf (Ioo_subset_Icc_self hs') x).hasDerivAt
      (Icc_mem_nhds hs'.1 hs'.2)
  intro t ht z hz
  let e : Icc 0 T := ⟨t,hsub ht⟩
  have H := track_family h hu e
  have hst : Icc p.val t ⊆ Icc 0 T := Icc_subset_Icc p.property.1 ht.2
  have hst' : Ioo p.val t ⊆ Ioo 0 T := Ioo_subset_Ioo p.property.1 ht.2
  refine ⟨fun s => track h e s z, fun s => fderiv ℝ (track h e s) z,
    trace_start h e z, ?_, (time_continuous H z).mono hst, (time_continuous H.deriv z).mono hst,
    fun _ hs => track_rate h e z (hst' hs), fun _ hs y => track_variational h hu e z y (hst' hs),
    fun s hs => hgeo e ⟨s,hst hs⟩ hs.2 z hz⟩
  intro y
  have hi : track h e t = id := funext (fun x => trace_start h e x)
  dsimp only
  rw [hi, fderiv_id]
  rfl

end GsqgSingular.BareTangent
