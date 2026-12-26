/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyPrepared
public import GsqgSingular.EarlyProfileValues

@[expose] public section

/-!
# Uniform early estimates and continuity on a family of frames

Only the values of the slow profile and the joining trace need to
vary continuously in the trial parameter. The characteristic proof
uses the same first derivative constants on the whole family. The
clock endpoint can vary with the data.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology NNReal
namespace GsqgSingular.EarlyEnergy
open MovingFrame (Mat Frame)
open StripTimes (nextScale q)

structure Family (p : Tuning) (H lo hi l T P : ℝ) (X : Type*) [TopologicalSpace X] where
  c : X → ℝ
  τ : X → ℝ
  S : X → ℝ
  f : ℝ
  N : X → ℝ → Mat
  F : ∀ x, Frame T (N x)
  b : X → ℝ → ℝ
  time : 0 ≤ T
  continuous : Continuous (fun z : X × Icc 0 T => N z.1 z.2)
  duration : Continuous S
  endTime : ∀ x, S x ∈ Icc 0 T
  frequency : f ∈ Icc lo hi
  data : ∀ x, TimeChange.Data T P (c x) H (τ x) l (nextScale l) (q l) (F x) (b x)
  join : ∀ x, TimeChange.freq f T (F x).g (S x) = q l ^ StripTimes.exponent p.α
  bound : ∀ x, ∀ t ∈ Icc 0 T, FirstStretch.Box (N x t) (H*P)

namespace Family
variable {p : Tuning} {H lo hi l T P C₀ c₁ : ℝ} {X : Type*} [TopologicalSpace X]
  (a : Family p H lo hi l T P X)

def frame (x : X) : FrameData p H lo hi l :=
  ⟨T,P,a.c x,a.τ x,a.S x,a.f,a.N x,a.F x,a.b x,a.data x,a.frequency,
    a.endTime x,a.join x,FrameExistence.matrix_slice a.continuous x,a.bound x⟩

def index (z : X × Icc (0:ℝ) 1) : X × Icc (0:ℝ) T :=
  (z.1,⟨a.S z.1 * z.2,Icc_subset_Icc_right (a.endTime z.1).2
    (EarlyProfile.unit_time (a.endTime z.1).1 z.2.property)⟩)

theorem index_cont : Continuous a.index :=
  continuous_fst.prodMk (((a.duration.comp continuous_fst).mul
    continuous_snd.subtypeVal).subtype_mk _)

def Normalized {E : Type} [TopologicalSpace E] (u : X → ℝ → Point → E) : Prop :=
  Continuous (fun z : (X × Icc (0:ℝ) 1) × Point => u z.1.1 (a.S z.1.1 * z.1.2) z.2)

theorem Normalized.locallyUniform {u : X → Path} (h : a.Normalized u) :
    EarlyProfile.LocallyUniform a.S u :=
  EarlyProfile.locallyUniform_of_continuous h

theorem Normalized.initial {u : X → Path} (h : a.Normalized u) :
    Continuous (fun z : X × Point => u z.1 0 z.2) := by
  have ht : (0:ℝ) ∈ Icc (0:ℝ) 1 := left_mem_Icc.mpr zero_le_one
  have hf : Continuous (fun z : X × Point => ((z.1,(⟨0,ht⟩ : Icc (0:ℝ) 1)),z.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  unfold Normalized at h
  simpa only [Function.comp_def,mul_zero] using h.comp hf

theorem Normalized.terminal {u : X → Path} (h : a.Normalized u) :
    Continuous (fun z : X × Point => u z.1 (a.S z.1) z.2) := by
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := right_mem_Icc.mpr zero_le_one
  have hf : Continuous (fun z : X × Point => ((z.1,(⟨1,ht⟩ : Icc (0:ℝ) 1)),z.2)) :=
    (continuous_fst.prodMk continuous_const).prodMk continuous_snd
  unfold Normalized at h
  simpa only [Function.comp_def,mul_one] using h.comp hf

theorem Normalized.difference {u v : X → Path} (hu : a.Normalized u) (hv : a.Normalized v) :
    a.Normalized (u-v) := Continuous.sub hu hv

theorem lam_cont :
    Continuous (fun z : X × Icc (0:ℝ) 1 => (a.frame z.1).lam (a.S z.1 * z.2)) :=
  (ClockContinuity.fields (F := a.F) (α := p.α) (H := q l * P) (f := a.f)
    a.time a.continuous).frequency.comp a.index_cont

variable {A : X → ℝ → PreparedOld.Input p.α C₀ l} {θ : X → Path}

theorem old_cont (hC₀ : 1 ≤ C₀) (hR : 2 ≤ PacketBudget.boxSize p.α l)
    (hΞ : 0 < PreparedOld.cutoff p.α p.C C₀ l) (hl : 0 < l) (hlo : 0 < lo)
    (hA : Continuous (fun z : X × Icc 0 T => A z.1 z.2))
    (hmin : ∀ x, ∀ t ∈ Icc 0 (a.S x), lo/l^2 ≤ (a.frame x).lam t) :
    a.Normalized (fun x => Old.field p H (A x) (a.frame x).lam) := by
  have h₁ := hA.comp a.index_cont
  have h₂ (z : X × Icc (0:ℝ) 1) := hmin z.1 _
    (EarlyProfile.unit_time (a.endTime z.1).1 z.2.property)
  exact (Old.cjets p.lower hC₀ hR h₁ a.lam_cont H hΞ
    (show 0<lo/l^2 by positivity) h₂ 0).continuous

set_option maxHeartbeats 700000 in
theorem young_cont (hr : p.Ready l) (hθ : PreparedYoung.Source c₁ l T θ) :
    a.Normalized (fun x => Young.field p l (θ x)) := by
  have h := (PreparedYoung.vector_jets (a := θ) p.lower hr.d₁ hθ.1 0).reindex a.index_cont
  exact h.continuous

variable [FirstCountableTopology X] {Wb W : X → Path} {g : X → Field} {O Y : X → Velocity}

theorem profiles (h : FrameData.ScaleReady p H hi l) (hlo : 0 < lo)
    (ho : a.Normalized O) (hy : a.Normalized Y) (hb : a.Normalized Wb)
    (hg : Continuous (fun z : X × Point => g z.1 z.2))
    (ha : ∀ x, ((a.frame x).stream (Wb x) (O x) (Y x)).Physical p l (a.S x) (g x))
    (hw : ∀ x, ((a.frame x).stream (Wb x) (O x) (Y x)).Solution p l (a.S x) (g x) (W x)) :
    a.Normalized W := by
  exact EarlyProfile.moving_values (N := a.N) (F := a.F) (S := a.S) (H := q l * P)
    (O := O) (Y := Y) (Wb := Wb) (W := W) (g := g) (n := p.m) (m := p.m)
    (M := p.M l) (R := edgeRadius p.α l) (K := FrameData.speedBound p l)
    (L := 1) (J := EarlyProfile.cutoffConstant) (G := FrameData.traceBound p l)
    p.lower p.upper (zero_lt_one.trans_le h.ready.d₁) a.continuous a.time
    a.duration a.endTime ho hy hb (fun x => (ha x).slow.lower)
    p.slow₀ (fun x => (ha x).slowBound) hg
    (fun x => ((a.frame x).construct h hlo (ha x)).1)
    (fun x => (hw x).range) (fun x => (hw x).profile)
    (fun x => (hw x).transport) (fun x => (hw x).terminal)

omit [FirstCountableTopology X] in
theorem physical_cont {A : X → ℝ → PreparedOld.Input p.α C₀ l}
    (hA : Continuous (fun z : X × Icc 0 T => A z.1 z.2)) (x : X) :
    ContinuousOn (A x) (Icc 0 (a.S x)) := by
  have h₀ : ContinuousOn (A x) (Icc 0 T) :=
    continuousOn_iff_continuous_domRestrict.mpr
      (hA.comp ((continuous_const (y := x)).prodMk continuous_id))
  exact h₀.mono (Icc_subset_Icc_right (a.endTime x).2)

end Family

variable {C₀ c₁ : ℝ}

theorem assignment (a : Parameters) (i : ℕ) (hC₀ : 1 ≤ C₀) (hc : a.c ≤ c₁)
    (hB : 2003+4*a.C ≤ a.B) (hV : 3 ≤ a.V) :
    ∀ᶠ l : ℝ in atTop, ∀ {X : Type*} [TopologicalSpace X] [FirstCountableTopology X],
      ∀ {T P : ℝ} (r : Family (a.tune i) a.H a.lo a.hi l T P X),
      ∀ A : X → ℝ → PreparedOld.Input a.α C₀ l,
      Continuous (fun z : X × Icc 0 T => A z.1 z.2) →
      ∀ θ : X → Path, PreparedYoung.Source c₁ l T θ →
      ∀ (Wb : X → Path) (g : X → Field), r.Normalized Wb →
      Continuous (fun z : X × Point => g z.1 z.2) →
      (∀ x, ((r.frame x).packet (A x) (θ x) (Wb x)).Slow (a.tune i) l (r.S x)) →
      (∀ x, Stream.Joining (a.tune i) l (r.S x) (Wb x) (g x)) →
      ∃ W : X → Path, r.Normalized W ∧ ∀ x,
        (r.frame x).Prepared (A x) (θ x) ∧
        ((r.frame x).packet (A x) (θ x) (Wb x)).Solution (a.tune i) l (r.S x) (g x) (W x) ∧
        ((r.frame x).packet (A x) (θ x) (Wb x)).EarlyBounds (a.tune i) l (r.S x) (W x) i := by

  have hg := zero_lt_one.trans_le (PreparedOld.const_ge hC₀)
  filter_upwards [prepared_early_uniform a i hC₀ hc hB hV,
    FrameData.scale_ready (a.tune i) a.H a.hi,
    FrameData.frequencies (a.tune i) a.H a.hi a.positive,
    PreparedOld.scale_choice a.lower a.upper (zero_le_one.trans a.strain)
      (zero_lt_one.trans_le a.mass) hg 0, eventually_gt_atTop (0:ℝ)]
    with l he hscale hf hsc hl
  intro X _ _ T P r A hA θ hθ Wb g hw hg' hb hj
  have hdata := fun x => he (r.frame x) (A x) (r.physical_cont hA x)
    θ hθ x (Wb x) (g x) (hb x) (hj x)
  choose W hW hresult using fun x => (hdata x).2
  refine ⟨W,?_,fun x => ⟨(hdata x).1,hW x,hresult x⟩⟩
  have ho := r.old_cont hC₀ hsc.1 hsc.2.2.1.pos hl a.positive hA
    (fun x t ht => (hf (r.frame x) t ht).1)
  exact r.profiles hscale a.positive ho (r.young_cont hscale.ready hθ) hw hg'
    (fun x => (hdata x).1.physical (hb x) (hj x)) hW

end GsqgSingular.EarlyEnergy
