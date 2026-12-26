module

public import GsqgSingular.PropagatorJoin
public import GsqgSingular.PropagatorSum

@[expose] public section

/-! # Joint continuity of the actual time suprema

The denominator w jumps at the joining point. Only the continuous
numerator is put in the supremum-norm space. Division and the time
supremum together are Lipschitz with constant 1/w(u). In particular
a measurable family of continuous paths gives measurable weighted
bounds at every frequency without having to discard any atom.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory

variable {u : ℝ} {ρ w g : ℝ → ℝ}

def timeSup (u : ℝ) (w : ℝ → ℝ) (f : C(Icc u 0,ℝ)) :=
  sSup (range (fun t : Icc u 0 => f t / w t))

private theorem timeSup_diff (hu : u ≤ 0) (hw : MonotoneOn w (Icc u 0)) (hw₀ : 0 < w u)
    (f g : C(Icc u 0,ℝ)) : timeSup u w f ≤ timeSup u w g + dist f g / w u := by
  let t₀ : Icc u 0 := ⟨u,left_mem_Icc.mpr hu⟩
  have hwt (t : Icc u 0) : w u ≤ w t := hw t₀.property t.property t.property.1
  have hb : BddAbove (range (fun t : Icc u 0 => g t / w t)) := by
    refine ⟨‖g‖ / w u,?_⟩
    rintro _ ⟨t,rfl⟩
    exact div_le_div₀ (norm_nonneg _) (g.apply_le_norm t) hw₀ (hwt t)
  refine csSup_le ⟨_,mem_range_self t₀⟩ ?_
  rintro _ ⟨t,rfl⟩
  have hd : f t - g t ≤ dist f g := by
    rw [dist_eq_norm]
    exact (f-g).apply_le_norm t
  calc
    _ = g t / w t + (f t - g t) / w t := by rw [← add_div]; ring
    _ ≤ _ := add_le_add (le_csSup hb (mem_range_self t))
      (div_le_div₀ dist_nonneg hd hw₀ (hwt t))

theorem continuous_timeSup (hu : u ≤ 0) (hw : MonotoneOn w (Icc u 0)) (hw₀ : 0 < w u) :
    Continuous (timeSup u w) := by
  refine LipschitzWith.continuous (K := ⟨(w u)⁻¹,by positivity⟩)
    (LipschitzWith.of_dist_le_mul ?_)
  intro f g
  change dist _ _ ≤ (w u)⁻¹ * dist f g
  rw [Real.dist_eq,inv_mul_eq_div,abs_sub_le_iff]
  have hfg := timeSup_diff hu hw hw₀ f g
  have hgf := timeSup_diff hu hw hw₀ g f
  rw [dist_comm g f] at hgf
  constructor <;> linarith only [hfg,hgf]

variable {E : Type*} [NormedAddCommGroup E] {J : E → ℝ}

/-- Energy and vertical suprema in the common path space, evaluated
at signed frequency k with the weights at its absolute value. -/
def pathSup (u : ℝ) (ρ w g : ℝ → ℝ) (J : E → ℝ) (k : ℝ) (X : C(Icc u 0,E)) :=
  sSup (range (fun t : Icc u 0 => Real.exp (ρ t * |k|) * g |k| * J (X t) / w t))

theorem continuous_pathSup (hu : u ≤ 0) (hw : MonotoneOn w (Icc u 0)) (hw₀ : 0 < w u)
    (hρ : ContinuousOn ρ (Icc u 0)) (hg : Continuous g) (hJ : Continuous J) :
    Continuous (fun p : ℝ × C(Icc u 0,E) => pathSup u ρ w g J p.1 p.2) := by
  have hR : Continuous (fun t : Icc u 0 => ρ t) :=
    continuousOn_iff_continuous_domRestrict.mp hρ
  let Z (p : ℝ × C(Icc u 0,E)) : C(Icc u 0,ℝ) :=
    ⟨fun t => Real.exp (ρ t * |p.1|) * g |p.1| * J (p.2 t),
      (((hR.mul continuous_const).rexp).mul continuous_const).mul (hJ.comp p.2.continuous)⟩
  have hZ : Continuous Z := by
    apply ContinuousMap.continuous_of_continuous_uncurry
    have hX : Continuous (fun z : (ℝ × C(Icc u 0,E)) × Icc u 0 => z.1.2 z.2) :=
      continuous_fst.snd.eval continuous_snd
    have hk : Continuous (fun z : (ℝ × C(Icc u 0,E)) × Icc u 0 => |z.1.1|) :=
      continuous_fst.fst.abs
    exact ((((hR.comp continuous_snd).mul hk).rexp).mul (hg.comp hk)).mul (hJ.comp hX)
  exact (continuous_timeSup hu hw hw₀).comp hZ

theorem pathSup_eq {X : ℝ → E} (hX : ContinuousOn X (Icc u 0))
    (ρ w g : ℝ → ℝ) (J : E → ℝ) (k : ℝ) :
    pathSup u ρ w g J k ⟨_,continuousOn_iff_continuous_domRestrict.mp hX⟩ =
      jetSup u ρ w |k| (g |k|) (fun r => J (X r)) := by
  unfold pathSup jetSup
  congr 1
  ext y
  constructor
  · rintro ⟨t,rfl⟩
    exact ⟨t,t.property,rfl⟩
  · rintro ⟨t,ht,rfl⟩
    exact ⟨⟨t,ht⟩,rfl⟩

private theorem measurable_eval {F : Type*} [TopologicalSpace F] {ν : Measure ℝ}
    {X : ℝ → F} {Φ : ℝ × F → ℝ} (hΦ : Continuous Φ) (hX : AEStronglyMeasurable X ν) :
    AEStronglyMeasurable (fun k => Φ (k,X k)) ν := by
  have hz : AEStronglyMeasurable (fun k : ℝ => (k,X k)) ν :=
    continuous_id.aestronglyMeasurable.prodMk hX
  exact hΦ.comp_aestronglyMeasurable hz

theorem measurable_pathSup {ν : Measure ℝ} {X : ℝ → C(Icc u 0,E)}
    (hu : u ≤ 0) (hw : MonotoneOn w (Icc u 0)) (hw₀ : 0 < w u)
    (hρ : ContinuousOn ρ (Icc u 0)) (hg : Continuous g) (hJ : Continuous J)
    (hX : AEStronglyMeasurable X ν) :
    AEStronglyMeasurable (fun k => pathSup u ρ w g J k (X k)) ν :=
  measurable_eval (continuous_pathSup hu hw hw₀ hρ hg hJ) hX

end GsqgSingular.Propagator
