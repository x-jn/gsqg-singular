/- Jianuo Xu, 2026. CC BY 4.0. Adapted from x-jn/gsqg-blowup,
   Gsqg/ClockContinuity.lean, commit 5315524442723829cee65b04dccfa85617ac1f0a. -/
module

public import GsqgSingular.TimeChange
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Order.ProjIcc
public import Mathlib.Topology.UniformSpace.CompactConvergence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

@[expose] public section

/-!
# Moving strip clocks and coefficients, §5.11 Step 1

The parameters vary in any topological space X. Joint continuity with
time on a fixed compact interval implies convergence in the uniform
topology. The physical crossing is unique in the (H2) window.
The inverse clock is evaluated only after extending the s-coordinate
by θ(s)=max(s,s₀). Its graph is determined by the closed conditions
t ≥ t₀ and s(t)=θ(s). Compactness in t then gives joint continuity.
-/

noncomputable section
namespace GsqgSingular.ClockContinuity

open Set Filter MeasureTheory
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {T a : ℝ}
    {t b y : X → ℝ} {u : X → ℝ → ℝ}

/-- Continuity of a uniquely determined time in a moving interval.
The graph is closed in X × [a,T], with compact second factor.
No differentiability in the parameter or the time variable is needed. -/
theorem time_of_unique
    (hb : Continuous b) (hy : Continuous y)
    (hu : Continuous fun z : X × Icc a T => u z.1 z.2)
    (ht : ∀ x, t x ∈ Icc a T)
    (hl : ∀ x, b x ≤ t x)
    (he : ∀ x, u x (t x) = y x)
    (huniq : ∀ x s, s ∈ Icc (b x) T → u x s = y x → s = t x) : Continuous t := by
  let f : X → Icc a T := fun x => ⟨t x,ht x⟩
  have hf : Continuous f := by
    apply continuous_of_isClosed_graph
    have hgraph : f.graph = {p | b p.1 ≤ p.2.val} ∩ {p | u p.1 p.2 = y p.1} := by
      ext ⟨x,s⟩
      change f x = s ↔ b x ≤ s.val ∧ u x s = y x
      constructor
      · rintro rfl
        exact ⟨hl _,he _⟩
      · rintro ⟨h,h'⟩
        exact Subtype.ext (huniq x s ⟨h,s.property.2⟩ h').symm
    rw [hgraph]
    exact (isClosed_le (hb.comp continuous_fst) continuous_snd.subtypeVal).inter
      (isClosed_eq hu (hy.comp continuous_fst))
  exact hf.subtypeVal

/-- A continuous family restricted to compact time has uniform limits. -/
theorem uniform_time {ι : Type*} {l : Filter ι} {w : ι → X} {x : X}
    (hu : Continuous fun z : X × Icc a T => u z.1 z.2)
    (hx : Tendsto w l (𝓝 x)) :
    TendstoUniformlyOn (fun i => u (w i)) (u x) l (Icc a T) := by
  let U : C(X × Icc a T, ℝ) := ⟨_,hu⟩
  rw [tendstoUniformlyOn_iff_tendstoUniformly_comp_coe]
  exact ContinuousMap.tendsto_iff_tendstoUniformly.mp ((U.curry.continuous.tendsto x).comp hx)

/-- Extend the speed constantly beyond the physical interval before
applying the parameter-dependent primitive theorem. -/
theorem primitive (hT : 0 ≤ T)
    (hv : Continuous fun z : X × Icc 0 T => u z.1 z.2) :
    Continuous fun z : X × Icc 0 T => -(∫ t in z.2.val..T, u z.1 t) := by
  let v := fun x t => u x (projIcc 0 T hT t)
  have hvc : Continuous v.uncurry :=
    hv.comp (continuous_fst.prodMk ((continuous_projIcc (h := hT)).comp continuous_snd))
  have hp := intervalIntegral.continuous_parametric_primitive_of_continuous
    (μ := volume) (a₀ := T) hvc
  refine (hp.comp (continuous_fst.prodMk continuous_snd.subtypeVal)).congr ?_
  intro z
  change (∫ t in T..z.2.val, v z.1 t) = _
  rw [← intervalIntegral.integral_symm]
  refine intervalIntegral.integral_congr ?_
  intro t ht
  have h := uIcc_subset_Icc (show T ∈ Icc 0 T from ⟨hT,le_rfl⟩) z.2.property ht
  simp [v,projIcc_of_mem hT h]


open GsqgSingular.TimeChange GsqgSingular.MovingFrame GsqgSingular.StripTimes

/-- Shifted origin s₀, in the new time scale. -/
def first (T : ℝ) (u : X → ℝ → ℝ) (t : X → ℝ) (x : X) :=
  clock T (u x) (t x)

def extend (T : ℝ) (u : X → ℝ → ℝ) (t : X → ℝ) (x : X) (s : ℝ) :=
  max s (first T u t x)

def inverse (T : ℝ) (u : X → ℝ → ℝ) (t : X → ℝ) (x : X) (s : ℝ) :=
  physical (t x) T (u x) (extend T u t x s)

variable {Q α H f : ℝ}

/-- Joint continuity on the fixed extended interval. -/
structure Regular (T Q : ℝ) (u : X → ℝ → ℝ) (t : X → ℝ) : Prop where
  start : Continuous t
  clock : Continuous fun z : X × Icc 0 T => TimeChange.clock T (u z.1) z.2
  initial : Continuous (first T u t)
  shift : Continuous fun z : X × Icc (-(Q^2)) 0 => extend T u t z.1 z.2
  back : Continuous fun z : X × Icc (-(Q^2)) 0 => inverse T u t z.1 z.2
  range : ∀ x s, s ≤ 0 → inverse T u t x s ∈ Icc (t x) T
  left : ∀ x s, s ≤ first T u t x → inverse T u t x s = t x

theorem regular (hT : 0 ≤ T)
    (hv : Continuous fun z : X × Icc 0 T => u z.1 z.2)
    (ht : Continuous t) (hm : ∀ x, t x ∈ Icc 0 T) (hc : ∀ x, Change (t x) T (u x)) :
    Regular T Q u t := by
  have hcl : Continuous fun z : X × Icc 0 T => clock T (u z.1) z.2 := primitive hT hv
  have hm' : Continuous (fun x : X => (⟨t x, hm x⟩ : Icc 0 T)) := ht.subtype_mk _
  have hfirst : Continuous (first T u t) := by
    unfold first
    have hfirst' := hcl.comp (continuous_id.prodMk hm')
    exact hfirst'
  have hshift : Continuous fun z : X × Icc (-(Q^2)) 0 => extend T u t z.1 z.2 :=
    continuous_snd.subtypeVal.max (hfirst.comp continuous_fst)
  have he (x : X) (s : ℝ) (hs : s ≤ 0) : extend T u t x s ∈ span (t x) T (u x) :=
    ⟨le_max_right _ _,max_le hs (hc x).zero_mem.1⟩
  have hr (x : X) (s : ℝ) (hs : s ≤ 0) : inverse T u t x s ∈ Icc (t x) T :=
    (hc x).back (he x s hs)
  refine ⟨ht,hcl,hfirst,hshift,?_,hr,?_⟩
  · apply time_of_unique (X := X × Icc (-(Q^2)) 0) (a := 0) (T := T)
      (b := fun z => t z.1) (y := fun z => extend T u t z.1 z.2)
      (u := fun z => clock T (u z.1))
      (ht.comp continuous_fst) hshift
    · exact hcl.comp₂ continuous_fst.fst continuous_snd
    · intro z
      exact Icc_subset_Icc (hm z.1).1 le_rfl (hr _ _ z.2.property.2)
    · exact fun z => (hr _ _ z.2.property.2).1
    · exact fun z => (hc z.1).right (he _ _ z.2.property.2)
    · intro z r hmem heq
      exact (hc z.1).strict.injOn hmem (hr _ _ z.2.property.2)
        (heq.trans ((hc z.1).right (he _ _ z.2.property.2)).symm)
  · intro x s hs
    rw [inverse,extend,max_eq_right hs]
    exact (hc x).left (left_mem_Icc.mpr (hm x).2)

theorem Regular.compose {v : X → ℝ → ℝ} (h : Regular T Q u t)
    (ha : ∀ x, a ≤ t x) (hv : Continuous fun z : X × Icc a T => v z.1 z.2) :
    Continuous fun z : X × Icc (-(Q^2)) 0 => v z.1 (inverse T u t z.1 z.2) := by
  have hmem (z : X × Icc (-(Q^2)) 0) : inverse T u t z.1 z.2 ∈ Icc a T :=
    Icc_subset_Icc (ha z.1) le_rfl (h.range z.1 z.2 z.2.property.2)
  have hr : Continuous (fun z => (⟨_,hmem z⟩ : Icc a T)) := h.back.subtype_mk _
  have hh := hv.comp (continuous_fst.prodMk hr)
  exact hh

/-- Step 1 gives a uniform ratio in either time variable. -/
theorem uniform_ratio {ι : Type*} {l : Filter ι} {w : ι → X} {x : X}
    (hu : Continuous fun z : X × Icc a T => u z.1 z.2)
    (hp : ∀ r ∈ Icc a T, 0 < u x r) (hx : Tendsto w l (𝓝 x)) :
    TendstoUniformlyOn (fun i r => u (w i) r / u x r) (fun _ => (1:ℝ)) l (Icc a T) := by
  have hd : Continuous fun z : X × Icc a T => u x z.2 :=
    hu.comp (continuous_const.prodMk continuous_snd)
  have hr : Continuous fun z : X × Icc a T => u z.1 z.2 / u x z.2 :=
    hu.div hd (fun z => (hp z.2 z.2.property).ne')
  apply (uniform_time (u := fun p r => u p r / u x r) hr hx).congr_right
  intro r h
  exact div_self (hp r h).ne'

variable {M : X → ℝ → Mat} {F : ∀ x, Frame T (M x)}
    {b₀ : X → ℝ → ℝ}

def lam (f : ℝ) (F : ∀ x, Frame T (M x)) (x : X) := TimeChange.freq f T (F x).g
def vel (α H : ℝ) (F : ∀ x, Frame T (M x)) (x : X) := speed α H T (F x).g

/-- The frame theorem already gives g, e, χ and b_*. -/
structure Fields (α H f : ℝ) (F : ∀ x, Frame T (M x)) : Prop where
  frame : FrameExistence.ContinuousFrame F
  frequency : Continuous fun z : X × Icc 0 T => lam f F z.1 z.2
  speed : Continuous fun z : X × Icc 0 T => vel α H F z.1 z.2

theorem fields (hT : 0 ≤ T) (hM : Continuous fun z : X × Icc 0 T => M z.1 z.2) :
    Fields α H f F := by
  have h := FrameExistence.frame_continuous hT hM F
  have hp (z : X × Icc 0 T) : 0 < (F z.1).g z.2 := (F z.1).positive _ z.2.property
  let r : Icc (0:ℝ) T := ⟨T,hT,le_rfl⟩
  have hr (z : X × Icc 0 T) : 0 < (F z.1).g T := (F z.1).positive _ r.property
  have hR : Continuous fun z : X × Icc 0 T => (F z.1).g T := by
    have hc := h.g.comp (continuous_fst (Y := Icc (0:ℝ) T) |>.prodMk (continuous_const (y := r)))
    exact hc
  refine ⟨h,?_,?_⟩
  · exact (continuous_const.mul (hR.pow 2)).div (h.g.pow 2)
      (fun z => (pow_pos (hp z) 2).ne')
  · exact continuous_const.mul ((h.g.div hR (fun z => (hr z).ne')).rpow_const
      (fun z => Or.inl (div_pos (hp z) (hr z)).ne'))

def oldTime (α H : ℝ) (F : ∀ x, Frame T (M x)) (t : X → ℝ) :=
  inverse T (vel α H F) t

def pull (α H : ℝ) (F : ∀ x, Frame T (M x)) (t : X → ℝ) (v : X → ℝ → ℝ) (x : X) (s : ℝ) :=
  v x (oldTime α H F t x s)

def ratio (α H : ℝ) (F : ∀ x, Frame T (M x)) (t : X → ℝ) (b : X → ℝ → ℝ) (x : X) (s : ℝ) :=
  pull α H F t b x s / pull α H F t (vel α H F) x s

/-- The extended strip coefficients in Step 1 as functions of the data
and the common s-coordinate. -/
structure Coefficients (α H f Q : ℝ) (F : ∀ x, Frame T (M x)) (b₀ : X → ℝ → ℝ)
    (t : X → ℝ) : Prop where
  physical : Fields α H f F
  change : Regular T Q (vel α H F) t
  frequency : Continuous fun z : X × Icc (-(Q^2)) 0 => pull α H F t (lam f F) z.1 z.2
  speed : Continuous fun z : X × Icc (-(Q^2)) 0 => pull α H F t (vel α H F) z.1 z.2
  reciprocal : Continuous fun z : X × Icc (-(Q^2)) 0 => (pull α H F t (vel α H F) z.1 z.2)⁻¹
  B : Continuous fun z : X × Icc (-(Q^2)) 0 => ratio α H F t b₀ z.1 z.2
  Bhat : Continuous fun z : X × Icc (-(Q^2)) 0 =>
    ratio α H F t (fun x => transverse (F x)) z.1 z.2

theorem coefficients {target : ℝ} (ha : 0 ≤ a) (hT : 0 ≤ T)
    (hM : Continuous fun z : X × Icc 0 T => M z.1 z.2)
    (hb : Continuous fun z : X × Icc a T => b₀ z.1 z.2)
    (ht : ∀ x, t x ∈ Icc a T)
    (hl : ∀ x, lam f F x (t x) = target)
    (hu : ∀ x r, r ∈ Icc a T → lam f F x r = target → r = t x)
    (hc : ∀ x, Change (t x) T (vel α H F x)) :
    Coefficients α H f Q F b₀ t := by
  have h : Fields α H f F := fields hT hM
  have hm (x : X) : t x ∈ Icc 0 T := Icc_subset_Icc ha le_rfl (ht x)
  have ht' : Continuous t :=
    time_of_unique (u := lam f F) (b := fun _ => a) (y := fun _ => target)
      continuous_const continuous_const h.frequency hm (fun x => (ht x).1) hl hu
  have r : Regular T Q (vel α H F) t := regular hT h.speed ht' hm hc
  have hv : Continuous fun z : X × Icc (-(Q^2)) 0 => pull α H F t (vel α H F) z.1 z.2 :=
    r.compose (v := vel α H F) (fun x => (hm x).1) h.speed
  have hvp (z : X × Icc (-(Q^2)) 0) : pull α H F t (vel α H F) z.1 z.2 ≠ 0 :=
    ((hc z.1).pos _ (r.range _ _ z.2.property.2)).ne'
  have hb₀ : Continuous fun z : X × Icc (-(Q^2)) 0 => pull α H F t b₀ z.1 z.2 :=
    r.compose (v := b₀) (fun x => (ht x).1) hb
  have hb₁ : Continuous fun z : X × Icc (-(Q^2)) 0 =>
      pull α H F t (fun x => transverse (F x)) z.1 z.2 :=
    r.compose (v := fun x => transverse (F x)) (fun x => (hm x).1) h.frame.shear
  exact ⟨h,r,r.compose (v := lam f F) (fun x => (hm x).1) h.frequency,hv,
    hv.inv₀ hvp,hb₀.div hv hvp,hb₁.div hv hvp⟩

variable {ι : Type*} {p : Filter ι} {w : ι → X} {x : X}

/-- All uniform convergences in the first paragraph of Step 1.
This formulation applies equally to a convergent sequence and to a
parameter tending to its limit in the topology of the data. -/
structure Limits (α H f Q : ℝ) (F : ∀ x, Frame T (M x)) (b₀ : X → ℝ → ℝ)
    (t : X → ℝ) (w : ι → X) (x : X) (p : Filter ι) : Prop where
  g : TendstoUniformlyOn (fun i => (F (w i)).g) (F x).g p (Icc 0 T)
  χ : TendstoUniformlyOn (fun i => longitudinal (F (w i))) (longitudinal (F x)) p (Icc 0 T)
  shear : TendstoUniformlyOn (fun i => transverse (F (w i))) (transverse (F x)) p (Icc 0 T)
  lam : TendstoUniformlyOn (fun i => lam f F (w i)) (lam f F x) p (Icc 0 T)
  ν : TendstoUniformlyOn (fun i => vel α H F (w i)) (vel α H F x) p (Icc 0 T)
  clock : TendstoUniformlyOn (fun i => clock T (vel α H F (w i)))
    (clock T (vel α H F x)) p (Icc 0 T)
  joining : Tendsto (fun i => t (w i)) p (𝓝 (t x))
  initial : Tendsto (fun i => first T (vel α H F) t (w i)) p (𝓝 (first T (vel α H F) t x))
  θ : TendstoUniformlyOn (fun i => extend T (vel α H F) t (w i))
    (extend T (vel α H F) t x) p (Icc (-(Q^2)) 0)
  inverse : TendstoUniformlyOn (fun i => oldTime α H F t (w i))
    (oldTime α H F t x) p (Icc (-(Q^2)) 0)
  frequency : TendstoUniformlyOn (fun i => pull α H F t (ClockContinuity.lam f F) (w i))
    (pull α H F t (ClockContinuity.lam f F) x) p (Icc (-(Q^2)) 0)
  speed : TendstoUniformlyOn (fun i => pull α H F t (vel α H F) (w i))
    (pull α H F t (vel α H F) x) p (Icc (-(Q^2)) 0)
  reciprocal : TendstoUniformlyOn (fun i s => (pull α H F t (vel α H F) (w i) s)⁻¹)
    (fun s => (pull α H F t (vel α H F) x s)⁻¹) p (Icc (-(Q^2)) 0)
  B : TendstoUniformlyOn (fun i => ratio α H F t b₀ (w i))
    (ratio α H F t b₀ x) p (Icc (-(Q^2)) 0)
  Bhat : TendstoUniformlyOn (fun i => ratio α H F t (fun y => transverse (F y)) (w i))
    (ratio α H F t (fun y => transverse (F y)) x) p (Icc (-(Q^2)) 0)
  physical_ratio : TendstoUniformlyOn
    (fun i r => ClockContinuity.lam f F (w i) r / ClockContinuity.lam f F x r)
    (fun _ => 1) p (Icc 0 T)
  extended_ratio : TendstoUniformlyOn
    (fun i s => pull α H F t (ClockContinuity.lam f F) (w i) s /
      pull α H F t (ClockContinuity.lam f F) x s) (fun _ => 1) p (Icc (-(Q^2)) 0)

theorem Coefficients.limits (h : Coefficients α H f Q F b₀ t)
    (hf : 0 < f) (ht : ∀ y, t y ∈ Icc 0 T)
    (hx : Tendsto w p (𝓝 x)) : Limits α H f Q F b₀ t w x p := by
  have hT := (ht x).1.trans (ht x).2
  have hfp (r : ℝ) (hr : r ∈ Icc 0 T) : 0 < lam f F x r :=
    freq_pos hf ((F x).positive _ ⟨hT,le_rfl⟩) ((F x).positive _ hr)
  have hsp (s : ℝ) (hs : s ∈ Icc (-(Q^2)) 0) : 0 < pull α H F t (lam f F) x s :=
    hfp _ (Icc_subset_Icc (ht x).1 le_rfl (h.change.range x s hs.2))
  exact ⟨uniform_time (u := fun y => (F y).g) h.physical.frame.g hx,
    uniform_time (u := fun y => longitudinal (F y)) h.physical.frame.chi hx,
    uniform_time (u := fun y => transverse (F y)) h.physical.frame.shear hx,
    uniform_time (u := lam f F) h.physical.frequency hx,
    uniform_time (u := vel α H F) h.physical.speed hx,
    uniform_time (u := fun y => clock T (vel α H F y)) h.change.clock hx,
    (h.change.start.tendsto x).comp hx, (h.change.initial.tendsto x).comp hx,
    uniform_time (u := extend T (vel α H F) t) h.change.shift hx,
    uniform_time (u := oldTime α H F t) h.change.back hx,
    uniform_time (u := pull α H F t (lam f F)) h.frequency hx,
    uniform_time (u := pull α H F t (vel α H F)) h.speed hx,
    uniform_time (u := fun y s => (pull α H F t (vel α H F) y s)⁻¹) h.reciprocal hx,
    uniform_time (u := ratio α H F t b₀) h.B hx,
    uniform_time (u := ratio α H F t (fun y => transverse (F y))) h.Bhat hx,
    uniform_ratio (u := lam f F) h.physical.frequency hfp hx,
    uniform_ratio (u := pull α H F t (lam f F)) h.frequency hsp hx⟩

variable {l c C τ lo hi c₀ P : ℝ}

/-- Choose the crossings from the existence part of Lemma 5.2.
Uniqueness forces the choice to agree with any previous construction
using the same level. -/
theorem of_estimates (ha : 0 ≤ T-τ*l^40/P) (hT : 0 ≤ T)
    (hM : Continuous fun z : X × Icc 0 T => M z.1 z.2)
    (hb : Continuous fun z : X × Icc (T-τ*l^40/P) T => b₀ z.1 z.2)
    {S : ℝ} (h : ∀ x, Estimates T P α c C τ l Q S lo hi f (F x) (b₀ x)) :
    ∃ t : X → ℝ,
      (∀ x, t x ∈ Ioo (T-τ*l^40/P) T ∧ lam f F x (t x) = Q^exponent α ∧
        (∀ r ∈ Icc (T-τ*l^40/P) T, lam f F x r = Q^exponent α → r = t x) ∧
        Late (t x) T α C l Q S f (F x).g (b₀ x) (transverse (F x)) (vel α (Q*P) F x)) ∧
      Coefficients α (Q*P) f Q F b₀ t := by
  choose t ht he hu using fun x => (h x).joining
  exact ⟨t,fun x => ⟨ht x,he x,(hu x).1,(hu x).2.2.2.2⟩,
    coefficients ha hT hM hb (fun x => Ioo_subset_Icc_self (ht x)) he
      (fun x => (hu x).1) (fun x => (hu x).2.2.2.2.rescale)⟩

/-- The first paragraph of §5.11 Step 1 at fixed scales. On compact
physical intervals the joint continuity assumptions are equivalent to
continuity of the matrix and b₀ as families of functions in the sup norm.
The (H2) left endpoint is fixed, whereas the joining times can vary. -/
theorem step_one (hα : 0 < α) (hα' : α < 2) (hc : 0 < c) (hC : 1 ≤ C)
    (hlo : 0 < lo) (hlh : lo ≤ hi) (hτ : 0 < τ) (hc₀ : 0 < c₀)
    (hx : Tendsto w p (𝓝 x)) :
    ∀ᶠ l : ℝ in atTop, ∀ f ∈ Icc lo hi, ∀ (T P : ℝ) (M : X → ℝ → Mat)
      (F : ∀ y, Frame T (M y)) (b₀ : X → ℝ → ℝ),
      (Continuous fun z : X × Icc 0 T => M z.1 z.2) →
      (Continuous fun z : X × Icc (T-τ*l^40/P) T => b₀ z.1 z.2) →
      (∀ y, Data T P c C τ l (nextScale l) (q l) (F y) (b₀ y)) →
      ∃ t : X → ℝ,
        (∀ y, t y ∈ Ioo (T-τ*l^40/P) T ∧ lam f F y (t y) = q l ^ exponent α ∧
          (∀ r ∈ Icc (T-τ*l^40/P) T, lam f F y r = q l ^ exponent α → r = t y) ∧
          Late (t y) T α C l (q l) (FirstScale.duration c₀ f (nextScale l)) f
            (F y).g (b₀ y) (transverse (F y)) (vel α (q l * P) F y)) ∧
        Coefficients α (q l * P) f (q l) F b₀ t ∧
        Limits α (q l * P) f (q l) F b₀ t w x p := by
  filter_upwards [st_t hα hα' hc hC hlo hlh hτ hc₀, eventually_gt_atTop 0] with l h hl
  intro f hf T P M F b₀ hM hb hd
  have hP := zero_lt_one.trans_le (hd x).scale
  have ha := sub_nonneg.mpr (hd x).window
  have hT : 0 ≤ T := le_trans (by positivity) (hd x).window
  obtain ⟨t,ht,hr⟩ := of_estimates ha hT hM hb (fun y => h f hf T P (F y) _ (hd y))
  exact ⟨t,ht,hr,hr.limits (hlo.trans_le hf.1)
    (fun y => Icc_subset_Icc ha le_rfl (Ioo_subset_Icc_self (ht y).1)) hx⟩


omit [TopologicalSpace X] in
/-- Quantitative lower bound in the alternative inverse comparison from
the paper. It is uniform in all exterior data at the given scales. -/
theorem common_lower (hα : 0 < α) (hl : 0 < l) (hQ : 0 < Q) {L : ℝ}
    (h : ∀ y, Data T P c C τ l L Q (F y) (b₀ y)) :
    ∀ y, ∀ r ∈ Icc 0 T,
      Q*P * (1 / (l * Real.exp (C*l)))^α ≤ vel α (Q*P) F y r := by
  intro y r hr
  have hP := zero_lt_one.trans_le (h y).scale
  have hT := hr.1.trans hr.2
  have hR := (F y).positive T ⟨hT,le_rfl⟩
  have h1 := (h y).growth 0 ⟨le_rfl,hT⟩ r hr
  rw [(F y).g_zero] at h1
  have hratio : 1 / (l * Real.exp (C*l)) ≤ (F y).g r / (F y).g T := by
    rw [div_le_div_iff₀ (by positivity) hR,one_mul]
    exact (h y).size.trans (by
      linarith only [mul_le_mul_of_nonneg_right h1 (Real.exp_pos (C*l)).le])
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (by positivity) hratio hα.le) (by positivity)

/-- Passing to the compact-time formulation in step_one from the
topology of (S5), with no assumptions on the parameter space. -/
theorem joint_iff_sup {E : Type*} [MetricSpace E] {v : X → ℝ → E}
    (hv : ∀ y, ContinuousOn (v y) (Icc a T)) :
    (Continuous fun z : X × Icc a T => v z.1 z.2) ↔
    Continuous (fun y => (⟨fun r => v y r, continuousOn_iff_continuous_domRestrict.mp (hv y)⟩ :
      C(Icc a T,E))) := by
  constructor
  · intro h
    let V : C(X × Icc a T, E) := ⟨_,h⟩
    exact V.curry.continuous
  · intro h
    exact (h.comp continuous_fst).eval continuous_snd

end GsqgSingular.ClockContinuity
