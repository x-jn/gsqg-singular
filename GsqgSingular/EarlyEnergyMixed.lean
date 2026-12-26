/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyJets
public import GsqgSingular.EarlyProfileDefs

@[expose] public section

/-!
# Time derivatives of spatial jets

The transport equation gives an ordinary differential equation at every
fixed spatial point. Differentiating its integrated form along straight
lines proves the commutation without assuming any second time derivative.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Topology ContDiff
namespace GsqgSingular.EarlyEnergy
open EarlyProfile (Spatial CompactSlab)
open GlobalEnergy (Word step axis jet)

section compact
variable {X : Type*} [TopologicalSpace X] [T2Space X] [MeasureSpace X] [BorelSpace X]
  [IsLocallyFiniteMeasure (volume : Measure X)]
  {K : Set X} {a b t : ℝ} {F D : ℝ → X → ℝ}

theorem compact_continuous (hK : IsCompact K)
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ K)) :
    ContinuousOn (fun t => ∫ x in K, F t x) (Icc a b) := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hc
  refine continuousOn_of_dominated (bound := fun _ => B) ?_ ?_
    (integrableOn_const hK.measure_lt_top.ne) ?_
  · intro t ht
    exact (ContinuousOn.uncurry_left t ht hc).aestronglyMeasurable hK.measurableSet
  · intro t ht
    filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hB (t,x) ⟨ht,hx⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact hc.comp (continuousOn_id.prodMk continuousOn_const) (fun _ h => ⟨h,hx⟩)

theorem compact_deriv (hK : IsCompact K)
    (hc : ContinuousOn (Function.uncurry F) (Icc a b ×ˢ K))
    (hd : ContinuousOn (Function.uncurry D) (Icc a b ×ˢ K))
    (h : ∀ s ∈ Ioo a b, ∀ x ∈ K, HasDerivAt (fun r => F r x) (D s x) s)
    (ht : t ∈ Ioo a b) :
    HasDerivAt (fun r => ∫ x in K, F r x) (∫ x in K, D t x) t := by
  obtain ⟨B,hB⟩ := (isCompact_Icc.prod hK).exists_bound_of_continuousOn hd
  have hmem := Ioo_subset_Icc_self ht
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := D)
    (bound := fun _ => B) (Ioo_mem_nhds ht.1 ht.2) ?_
    ((ContinuousOn.uncurry_left t hmem hc).integrableOn_compact hK)
    ((ContinuousOn.uncurry_left t hmem hd).aestronglyMeasurable hK.measurableSet)
    ?_ (integrableOn_const hK.measure_lt_top.ne) ?_).2
  · filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    exact (ContinuousOn.uncurry_left s hs hc).aestronglyMeasurable hK.measurableSet
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact fun s hs => hB (s,x) ⟨Ioo_subset_Icc_self hs,hx⟩
  · filter_upwards [ae_restrict_mem hK.measurableSet] with x hx
    exact fun s hs => h s hs x hx

end compact


def vectors : (w : Word) → Fin w.length → Point
  | [] => Fin.elim0
  | i::w => Fin.cons ((1:ℝ) • axis i) (vectors w)

variable {m : ℕ} {w : Word} {T t : ℝ} {u v : Path}

theorem jet_vectors {f : Field} (hf : ContDiff ℝ m f) (hw : w.length ≤ m) :
    jet 1 w f = fun x => iteratedFDeriv ℝ w.length f x (vectors w) := by
  induction w with
  | nil =>
    funext x
    simp only [jet, List.length_nil, iteratedFDeriv_zero_apply]
  | cons i w ih =>
    simp only [List.length_cons] at hw
    rw [jet, ih (by omega)]
    funext x
    have hd := hf.differentiable_iteratedFDeriv (m := w.length)
      (by exact_mod_cast (show w.length < m from hw)) x
    change _ = iteratedFDeriv ℝ (w.length + 1) f x (Fin.cons
      ((1:ℝ) • axis i) (vectors w))
    rw [hd.iteratedFDeriv_succ_apply_left']
    simp only [Fin.cons_zero, Fin.tail_cons]
    rfl

def pathJet (w : Word) (u : Path) : Path := fun t => jet 1 w (u t)

def Joint (T : ℝ) (f : Path) :=
  ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ (univ : Set Point))

theorem joint_jet (hu : Spatial T m u) (hw : w.length ≤ m) :
    Joint T (pathJet w u) := by
  refine ((hu.2 _ hw).eval_const (vectors w)).congr ?_
  intro z hz
  exact congrFun (jet_vectors (hu.1 _ hz.1) hw) z.2

theorem Joint.time (hu : Joint T u) (x : Point) : ContinuousOn (fun s => u s x) (Icc 0 T) :=
  hu.comp (continuousOn_id.prodMk continuousOn_const) fun _ ht => ⟨ht,mem_univ _⟩

def pathStep (i : Bool) (u : Path) : Path := fun t => step 1 i (u t)

theorem path_along {f : Field} (hf : Differentiable ℝ f)
    (i : Bool) (x : Point) (a : ℝ) :
    HasDerivAt (fun r : ℝ => f (x + r • axis i))
      (step 1 i f (x + a • axis i)) a :=
  (hf _).hasFDerivAt.comp_hasDerivAt a (((hasDerivAt_id' a).smul_const (axis i)).const_add x)

/-- Transport of one spatial derivative through the integrated equation. -/
theorem step_integral (hu : Joint T u) (hv : Joint T v)
    (hdu : ∀ s ∈ Icc 0 T, Differentiable ℝ (u s))
    (hdv : ∀ s ∈ Icc 0 T, Differentiable ℝ (v s))
    (h : ∀ s ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => u r x) (v s x) s)
    (i : Bool) (hi : Joint T (pathStep i v)) (ht : t ∈ Icc 0 T) (x : Point) :
    (∫ r in (0:ℝ)..t, step 1 i (v r) x) = step 1 i (u t) x - step 1 i (u 0) x := by
  let F : ℝ → ℝ → ℝ := fun a r => v r (x + a • axis i)
  let D : ℝ → ℝ → ℝ := fun a r => step 1 i (v r) (x + a • axis i)
  have hs : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2
  have hc {g : Path} (hh : Joint T g) :
      ContinuousOn (fun z : ℝ × ℝ => g z.2 (x + z.1 • axis i)) (Icc (-1) 1 ×ˢ Icc 0 t) :=
    hh.comp (continuous_snd.prodMk
      (continuous_const.add (continuous_fst.smul continuous_const))).continuousOn
        (fun _ hz => ⟨hs hz.2, mem_univ _⟩)
  have hd := compact_deriv (F := F) (D := D) isCompact_Icc (hc hv) (hc hi)
    (fun a _ r hr => path_along (hdv _ (hs hr)) i x a)
    (show (0:ℝ) ∈ Ioo (-1) 1 by constructor <;> norm_num)
  have eq : (fun a => ∫ r in Icc 0 t, F a r) =
      fun a => u t (x + a • axis i) - u 0 (x + a • axis i) := by
    funext a
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ht.1]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hu.time _).mono hs) (fun r hr => h r ⟨hr.1,hr.2.trans_le ht.2⟩ _)
      (((hv.time _).mono hs).intervalIntegrable_of_Icc ht.1)
  rw [eq] at hd
  have hu₀ := hdu 0 (hs (left_mem_Icc.mpr ht.1))
  have he := hd.unique ((path_along (hdu t ht) i x 0).sub (path_along hu₀ i x 0))
  simpa only [D, zero_smul, add_zero, integral_Icc_eq_integral_Ioc,
    intervalIntegral.integral_of_le ht.1] using he


theorem jet_time (hu : Spatial T m u) (hv : Spatial T m v)
    (he : ∀ t ∈ Icc 0 T, ∀ x, HasDerivWithinAt (fun r => u r x) (v t x) (Icc 0 T) t)
    (hw : w.length ≤ m) :
    ∀ t ∈ Ioo 0 T, ∀ x, HasDerivAt (fun r => jet 1 w (u r) x) (jet 1 w (v t) x) t := by
  induction w with
  | nil =>
    intro t ht x
    exact (he t (Ioo_subset_Icc_self ht) x).hasDerivAt (Icc_mem_nhds ht.1 ht.2)
  | cons i w ih =>
    intro t ht x
    simp only [List.length_cons] at hw
    have hi := joint_jet hv (w := i::w) hw
    have hc := hi.time x
    have hint := intervalIntegral.integral_hasDerivAt_right
      ((hc.mono (Icc_subset_Icc_right ht.2.le)).intervalIntegrable_of_Icc ht.1.le)
      ((hc.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo t ht)
      (hc.continuousAt (Icc_mem_nhds ht.1 ht.2))
    refine (hint.add_const (step 1 i (jet 1 w (u 0)) x)).congr_of_eventuallyEq ?_
    filter_upwards [Icc_mem_nhds ht.1 ht.2] with s hs
    have h := step_integral (joint_jet hu (w := w) (by omega))
      (joint_jet hv (w := w) (by omega))
      (fun q hq => jet_diff (hu.1 q hq) hw)
      (fun q hq => jet_diff (hv.1 q hq) hw)
      (ih (by omega)) i hi hs x
    exact (eq_sub_iff_add_eq.mp h).symm

end GsqgSingular.EarlyEnergy
