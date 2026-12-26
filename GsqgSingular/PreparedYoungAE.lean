/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungTrial

@[expose] public section

/-!
# Representative independence for the separated bands

The physical convolution on the bands uses an integrable kernel against
the source. This formula is unchanged by modifying the source on a null
set. For a compensated formula with a point value of the scalar we also
give an explicit even representative vanishing on the bands.
-/

noncomputable section
open Set Filter Real MeasureTheory
open scoped Topology

namespace GsqgSingular.PreparedYoung
open PV.Convolution (green component)
open EarlyKernel (outer kdComp Kd)
open StripTimes (q nextScale)

variable {f g : Field} {R r α d : ℝ} {z : Point}

def essential (R r : ℝ) (f : Field) : Prop :=
  ∀ᵐ x : Point, f (-x) = f x ∧ (f x ≠ 0 → |x.1| ≤ R ∧ |x.2| ≤ r)

/-- A choice independent of any proof of the support properties. -/
def representative (R r : ℝ) (f : Field) : Field := fun x =>
  if |x.1| ≤ R ∧ |x.2| ≤ r ∧ f (-x) = f x then f x else 0

theorem representative_even (R r : ℝ) (f : Field) (x : Point) :
    representative R r f (-x) = representative R r f x := by
  simp only [representative, Prod.fst_neg, Prod.snd_neg, abs_neg, neg_neg]
  by_cases h : f (-x) = f x
  · simp only [h]
  · simp [h,Ne.symm h]

theorem representative_bounds (R r : ℝ) (f : Field) (x : Point)
    (hx : representative R r f x ≠ 0) : |x.1| ≤ R ∧ |x.2| ≤ r := by
  unfold representative at hx
  split_ifs at hx with h
  · exact ⟨h.1,h.2.1⟩
  · exact (hx rfl).elim

theorem essential.eq (h : essential R r f) : representative R r f =ᵐ[volume] f := by
  filter_upwards [h] with x hx
  by_cases hf : f x = 0
  · simp [representative,hf]
  exact ite_eq_left ⟨(hx.2 hf).1,(hx.2 hf).2,hx.1⟩


theorem size_ae (h : f =ᵐ[volume] g) : size f = size g :=
  integral_congr_ae (h.mono fun _ e => congrArg abs e)

theorem stream_ae (h : f =ᵐ[volume] g) (α d : ℝ) :
    stream α d f = stream α d g := by
  funext Y x
  exact integral_congr_ae (h.mono fun q e => congrArg
    (fun r : ℝ => (r:ℂ) * shot α d Y x q) e)

theorem mode_ae (h : f =ᵐ[volume] g) (α d k : ℝ) :
    mode α d k f = mode α d k g := by
  funext n Y
  rw [mode,mode,stream_ae h]

theorem potential_ae (h : f =ᵐ[volume] g) (α d : ℝ) :
    potential α d f = potential α d g := by
  funext x
  exact integral_congr_ae (h.mono fun q e => congrArg
    (fun r : ℝ => r • collar α d (x-q)) e)

theorem velocity_ae (h : f =ᵐ[volume] g) (α d : ℝ) :
    velocity α d f = velocity α d g := by
  rw [velocity,velocity,potential_ae h]

theorem essential.potential (h : essential R r f) (hr : r ≤ 1/32)
    (α : ℝ) (hd : 1 ≤ d) (hi : Integrable f) (hz : 1/2 ≤ |z.2|) :
    Integrable (fun q => f q * (outer d * green α) (z-q)) ∧
    PreparedYoung.potential α d f z = ∫ q, f q * (outer d * green α) (z-q) := by
  have hn : narrow (representative R r f) :=
    fun x hx => (representative_bounds _ _ _ _ hx).2.trans hr
  have h₀ := essential.eq h
  obtain ⟨hi',he⟩ := potential_exact α hd (hi.congr h₀.symm) hn hz
  have hh := h₀.mono fun q e => congrArg (fun y : ℝ => y * (outer d * green α) (z-q)) e
  exact ⟨hi'.congr hh,(congrFun (potential_ae h₀ α d).symm z).trans
    (he.trans (integral_congr_ae hh))⟩


theorem essential.velocity (h : essential R r f) (hr : r ≤ 1/32)
    (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (hz : 1/2 ≤ |z.2|) (i : Bool) :
    Integrable (fun q => f q * kdComp α d i (z-q)) ∧
    component i (PreparedYoung.velocity α d f z) = ∫ q, f q * kdComp α d i (z-q) := by
  have hh : (fun q => f q • probe α d i (z-q)) =ᵐ[volume]
      fun q => f q * kdComp α d i (z-q) := by
    filter_upwards [h] with q hq
    by_cases hv : f q = 0
    · simp [hv]
    rw [probe_far α d i hz ((hq.2 hv).2.trans hr),smul_eq_mul]
  refine ⟨(blend_input hi (probe_compact ha hd i)
    (probe_smooth α (zero_lt_one.trans_le hd) i).continuous z).congr hh,?_⟩
  exact (congrFun (velocity_component ha hd hi i) z).trans (integral_congr_ae hh)

theorem essential.compensated (h : essential R r f) (hr : r ≤ 1/32)
    (ha : 1 < α) (hd : 1 ≤ d) (hi : Integrable f) (hz : 1/2 ≤ |z.2|) :
    let g := representative R r f
    (∀ i, Integrable (fun w => kdComp α d i w * (g (z-w) - g z))) ∧
    PreparedYoung.velocity α d f z = Kd α d g z := by
  have hn : narrow (representative R r f) :=
    fun x hx => (representative_bounds _ _ _ _ hx).2.trans hr
  have h₀ := essential.eq h
  obtain ⟨ht,he⟩ := velocity_exact ha hd (hi.congr h₀.symm) hn hz
  exact ⟨ht,(congrFun (velocity_ae h₀ α d).symm z).trans he⟩


variable {X : Type*} [TopologicalSpace X] {T P c l : ℝ}
  {a u : X → Path}

/-- The continuity hypotheses are norm hypotheses and therefore also
pass to any family of representatives. No single exceptional set
uniform in time is used. -/
theorem uniform_ae (h : TrialYoung.UniformL1 T a)
    (he : ∀ x, ∀ t ∈ Icc 0 T, u x t =ᵐ[volume] a x t) :
    TrialYoung.UniformL1 T u := by
  refine ⟨fun x t ht => (h.1 x t ht).congr (he x t ht).symm,?_,?_⟩
  · intro x t ε hε
    filter_upwards [h.2.1 x t ε hε] with s hs
    have hd : size (u x s - u x t) = size (a x s - a x t) :=
      size_ae ((he x s s.property).sub (he x t t.property))
    exact hd.trans_lt hs
  · intro x ε hε
    filter_upwards [h.2.2 x ε hε] with y hy t ht
    have hd : size (u y t - u x t) = size (a y t - a x t) :=
      size_ae ((he y t ht).sub (he x t ht))
    exact hd.trans_lt (hy t ht)

def dataMass (P c l : ℝ) := q l ^ P * exp (-c * nextScale l)

def DataPath (P c l T : ℝ) (a : X → Path) : Prop :=
  TrialYoung.UniformL1 T a ∧
    ∀ x, ∀ t ∈ Icc 0 T, essential (q l ^ P) ((l^30)⁻¹) (a x t) ∧
      size (a x t) ≤ dataMass P c l

def concrete (P l : ℝ) (a : X → Path) : X → Path :=
  fun x t => representative (q l ^ P) ((l^30)⁻¹) (a x t)


theorem thin (hl : 32 ≤ l) : (l^30)⁻¹ ≤ 1/32 := by
  rw [inv_eq_one_div]
  exact one_div_le_one_div_of_le (by norm_num)
    (hl.trans (le_self_pow₀ (by linarith : 1 ≤ l) (by decide)))

theorem DataPath.concrete_eq (h : DataPath P c l T a) (x : X) {t : ℝ}
    (ht : t ∈ Icc 0 T) : concrete P l a x t =ᵐ[volume] a x t :=
  essential.eq (h.2 x t ht).1

theorem DataPath.uniform (h : DataPath P c l T a) :
    TrialYoung.UniformL1 T (concrete P l a) :=
  uniform_ae h.1 (fun x _ ht => h.concrete_eq x ht)

theorem DataPath.bounds (h : DataPath P c l T a) (hl : 32 ≤ l)
    (x : X) {t : ℝ} (ht : t ∈ Icc 0 T) :
    let f := concrete P l a x t
    (∀ z, f (-z) = f z) ∧ narrow f ∧ confined (q l ^ P) f ∧ size f ≤ dataMass P c l :=
  ⟨representative_even _ _ _,
    fun _ hz => (representative_bounds _ _ _ _ hz).2.trans (thin hl),
    fun _ hz => (representative_bounds _ _ _ _ hz).1,
    (size_ae (h.concrete_eq x ht)).trans_le (h.2 x t ht).2⟩

theorem DataPath.source (h : DataPath 2 c l T a) (hl : 32 ≤ l) :
    Source c l T (concrete 2 l a) := by
  refine ⟨h.uniform,fun x t ht => ?_⟩
  simpa only [dataMass,sourceMass,Real.rpow_two] using h.bounds hl x ht

end GsqgSingular.PreparedYoung

