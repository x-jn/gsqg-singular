/- The endpoint symmetry argument adapts Jianuo Xu, StripLimitSymmetry.lean.
   CC BY 4.0. The limit and the preterminal peak use the same subsequence. -/
module

public import GsqgSingular.StrictPeakFlow

@[expose] public section

/-!
# Strictness on the selected singular trajectory

Keep all the terminal information and the convergence of the rows,
including the particular subsequence. Strictness is asserted only at
times strictly before the singular endpoint.
-/

noncomputable section
open Set Filter
open scoped Topology NNReal
namespace GsqgSingular.StrictPeak

open StripLimit SmoothStability SmoothLimit
open TrialUpdate (Domain)
open FiniteHistory (datum datum_even)

variable {α S b first c C : ℝ} {K : ℕ → ℝ} {f : ℕ → Smooth} {θ : ℕ → Path}

structure Outcome (α S : ℝ) (p : Field) (χ : Path) (v : Velocity)
    (z : Field) (M : ℝ) (A B : ℝ → ℝ) : Prop where
  blowup : BlowupAt α S p
  even : Function.Even p
  peak : Peak p
  maximal : Maximal α p χ v
  diverges : Diverges α χ S
  symmetry : ∀ t ∈ Icc 0 S, Function.Even (closeScalar S χ z t) ∧ Function.Odd (v t)
  strict : During S χ
  velocity : VelocityTrace S v (Ioo 0 1) M B
  regular : ContDiff ℝ 1 z
  periodic : Periodic z
  trace : TendstoUniformly χ z (𝓝[<] S)
  derivative : TendstoUniformly (fun t => fderiv ℝ (χ t)) (fderiv ℝ z) (𝓝[<] S)
  holder : ∀ β ∈ Ioo 0 (α - 1), ∀ x y,
    dist (gradient z x) (gradient z y) ≤ A β * dist x y ^ β
  seminorm : ∀ β ∈ Ioo 0 (α - 1), ∀ γ : ℝ, 0 ≤ γ → γ < β →
    SmoothTrace.SeminormLimit S γ (fun t => gradient (χ t)) (gradient z)
  terminal_max : ∀ x, z x ≤ z 0
  critical : ¬ CriticalAtZero α z
  law : VelocityLaw α z (v S)
  terminal_transport : ∀ x, HasDerivWithinAt (fun t => closeScalar S χ z t x)
    (-(fderiv ℝ z x (v S x))) (Iic S) S
  nonlip : ∀ W ∈ 𝓝 (0 : Point), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (v S) W
  local_divergence : DivergesAtZero α S χ v
  orders : Orders α S χ
  physical : PhysicalOrders S v
  flat : FlatMaximum S χ
  value : ∀ t ∈ Ico 0 S, χ t 0 = p 0
  terminal_value : z 0 = p 0
  matrix : MatrixOrders S v

def Singularity (α S : ℝ) : Prop := ∃ p χ v z M A B, Outcome α S p χ v z M A B

def Limit (α S : ℝ) (f : ℕ → Smooth) (θ : ℕ → Path) : Prop :=
  ∃ (p : Smooth) (φ : ℕ → ℕ) (χ : Path) (v : Velocity) (z : Field) (M : ℝ) (A B : ℝ → ℝ),
    StrictMono φ ∧ Tendsto (f ∘ φ) atTop (𝓝 p) ∧
    TendstoUniformly (fun n x => θ (φ n) S x - mean p.val) z atTop ∧
    Outcome α S (center p.val) χ v z M A B

theorem Singularity.symmetric (h : Singularity α S) : SymmetricSingularity α S := by
  obtain ⟨p,χ,v,z,M,A,B,o⟩ := h
  exact ⟨p,o.blowup,o.even,χ,v,z,M,A,B,o.maximal,o.diverges,o.symmetry,o.velocity,
    o.regular,o.periodic,o.trace,o.derivative,o.holder,o.seminorm,o.terminal_max,
    o.critical,o.law,o.terminal_transport,o.nonlip,o.local_divergence,o.orders,o.physical,
    o.flat,o.value,o.terminal_value,o.matrix⟩

theorem Limit.singularity (h : Limit α S f θ) : Singularity α S := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,o⟩ := h
  exact ⟨_,_,_,_,_,_,_,o⟩

theorem Limit.singularLimit (h : Limit α S f θ) : SingularLimit α S f θ := by
  obtain ⟨p,φ,χ,v,z,M,A,B,hφ,hlim,hclosed,o⟩ := h
  exact ⟨p,φ,hφ,hlim,o.blowup,χ,v,o.maximal,o.diverges,A,M,B,z,o.velocity,
    o.regular,o.periodic,o.trace,o.derivative,o.holder,o.seminorm,hclosed,o.terminal_max,
    o.critical,o.law,o.terminal_transport,o.nonlip,o.local_divergence,o.orders,o.physical,
    o.flat,o.value,o.terminal_value,o.matrix⟩

theorem of_singular_rows (ha : 1 < α) (hu : α ≤ 2) (hb : 0 < b) (hf : 0 < first)
    {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    {x : ℕ → Domain α b first c C K} (hs : ∀ n, OldFlow.Starts (N n) (x n))
    (h : SingularLimit α S (fun n => datum (N n) (x n)) θ) :
    Limit α S (fun n => datum (N n) (x n)) θ := by
  obtain ⟨p,φ,hφ,hlim,hbl,χ,v,hm,hd,A,M,B,z,hv,hz,pz,h₀,h₁,hh,hsem,hclosed,
    hmax,hcrit,hl,ht,hn,hlocal,ho,hphys,hflat,hvalue,hz',hmat⟩ := h
  have hc (y : Point) :
      Tendsto (fun n => (datum (N (φ n)) (x (φ n))).val y) atTop (𝓝 (p.val y)) :=
    (Schauder.continuous_value y).continuousAt.tendsto.comp hlim
  have he : Function.Even (center p.val) := by
    intro y
    have he' : p.val (-y) = p.val y := tendsto_nhds_unique (hc (-y))
      ((hc y).congr' (Eventually.of_forall fun n => (datum_even (N (φ n)) (x (φ n)) y).symm))
    exact congrArg (· - mean p.val) he'
  have hp := (peak_of_rows hb hf (hN.comp hφ.tendsto_atTop) (z := x ∘ φ)
    (fun n => hs (φ n)) hlim).centered
  have hS := hbl.2.1
  refine ⟨p,φ,χ,v,z,M,A,B,hφ,hlim,hclosed,hbl,he,hp,hm,hd,?_,
    maximal ha hu hS hbl.2.2.1 hm he hp,hv,hz,pz,h₀,h₁,hh,hsem,hmax,hcrit,
    hl,ht,hn,hlocal,ho,hphys,hflat,hvalue,hz',hmat⟩
  have hsym (t : ℝ) (h : t ∈ Ico 0 S) (y : Point) :
      χ t (-y) = χ t y ∧ v t (-y) = -v t y := by
    obtain ⟨s,hts,hst⟩ := exists_between h.2
    have hsol := hm.solves s (h.1.trans_lt hts)
      (((ENNReal.ofReal_lt_ofReal_iff hS).mpr hst).trans_eq hbl.2.2.1.symm)
    exact FlowReflection.symmetry ha hu hsol he ⟨h.1,hts.le⟩ y
  intro t h
  rcases h.2.eq_or_lt with heq|h'
  · subst t
    rw [show closeScalar S χ z S = z by simp [closeScalar]]
    constructor
    · intro y
      refine tendsto_nhds_unique (h₀.tendsto_at (-y)) ((h₀.tendsto_at y).congr' ?_)
      filter_upwards [Ico_mem_nhdsLT hS] with s hs'
      exact (hsym s hs' y).1.symm
    intro y
    have hvel := hv.2.2.2.2.2.2.1
    refine tendsto_nhds_unique (hvel.tendsto_at (-y)) ((hvel.tendsto_at y).neg.congr' ?_)
    filter_upwards [Ico_mem_nhdsLT hS] with s hs'
    exact (hsym s hs' y).2.symm
  rw [show closeScalar S χ z t = χ t from ite_eq_left h']
  exact ⟨fun y => (hsym t ⟨h.1,h'⟩ y).1, fun y => (hsym t ⟨h.1,h'⟩ y).2⟩

theorem of_singular (ha : 1 < α) (hu : α ≤ 2) (hb : 0 < b) (hf : 0 < first)
    {x : ℕ → Domain α b first c C K} (hs : ∀ n, OldFlow.Starts n (x n))
    (h : SingularLimit α S (fun n => datum n (x n)) θ) :
    Limit α S (fun n => datum n (x n)) θ :=
  of_singular_rows ha hu hb hf (N := id) tendsto_id hs h

end GsqgSingular.StrictPeak
