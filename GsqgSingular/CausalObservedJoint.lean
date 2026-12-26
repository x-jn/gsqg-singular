/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedDiagonal
public import GsqgSingular.CausalObservedCluster
public import GsqgSingular.StripLimitMain
public import GsqgSingular.OffRows
public import GsqgSingular.CausalObservedRadialLift

@[expose] public section

/-!
# The scalar and velocity traces and the tangent at the same limit

The symmetry argument is the one in StripLimitSymmetry. It is
applied after extracting the limit, with the very same subsequence,
velocity, and preterminal maximal trajectory.
-/

noncomputable section
open Set Filter
open scoped Topology NNReal
namespace GsqgSingular.Causal.Observed.Diagonal

open SmoothStability Scales FrameChain LayerScale TrialUpdate StripLimit
open FiniteHistory (datum strip caps)

variable {α b first c C τ c₀ D : ℝ} {d : WaveBounds}
  {W : ℕ → Schauder.Window} {f : ℕ → Smooth} {θ : ℕ → Path}

def TerminalFlow (b : ℝ) (v : Velocity) : Prop :=
  ∃ h : ∀ S, 0 < S → S < T b → TorusFlow.Regular S v,
    Turn.Tangent b (Turn.flowMatrix v h) (fun t => fderiv ℝ (v t) 0) ∧
    Turn.StretchOrders b (Turn.length v h) ∧
    Shear.Terminal b (Shear.direction v h) v ∧ StripLimit.PhysicalOrders (T b) v ∧
    Turn.Fast b (fun t => fderiv ℝ (v t) 0) (Turn.length v h)

def Joint (α b : ℝ) : Prop :=
  let S := T b
  ∃ f₀ : Field, BlowupAt α S f₀ ∧ Function.Even f₀ ∧
  ∃ (χ : Path) (v : Velocity) (z : Field) (M : ℝ) (A B : ℝ → ℝ),
    Maximal α f₀ χ v ∧ Diverges α χ S ∧
    (∀ t ∈ Icc 0 S, Function.Even (closeScalar S χ z t) ∧ Function.Odd (v t)) ∧
    VelocityTrace S v (Ioo 0 1) M B ∧
    ContDiff ℝ 1 z ∧ Periodic z ∧ TendstoUniformly χ z (𝓝[<] S) ∧
    TendstoUniformly (fun t => fderiv ℝ (χ t)) (fderiv ℝ z) (𝓝[<] S) ∧
    (∀ β ∈ Ioo 0 (α - 1), ∀ x y,
      dist (gradient z x) (gradient z y) ≤ A β * dist x y ^ β) ∧
    (∀ β ∈ Ioo 0 (α - 1), ∀ γ : ℝ, 0 ≤ γ → γ < β →
      SmoothTrace.SeminormLimit S γ (fun t => gradient (χ t)) (gradient z)) ∧
    (∀ x, z x ≤ z 0) ∧ ¬ CriticalAtZero α z ∧
    VelocityLaw α z (v S) ∧
    (∀ x, HasDerivWithinAt (fun t => closeScalar S χ z t x)
      (-(fderiv ℝ z x (v S x))) (Iic S) S) ∧
    (∀ W ∈ 𝓝 (0 : Point), ∀ L : ℝ≥0, ¬ LipschitzOnWith L (v S) W) ∧
    DivergesAtZero α S χ v ∧ Orders α S χ ∧ PhysicalOrders S v ∧
    FlatMaximum S χ ∧ (∀ t ∈ Ico 0 S, χ t 0 = f₀ 0) ∧ z 0 = f₀ 0 ∧ MatrixOrders S v ∧ TerminalFlow b v

theorem augment (h : SingularLimit α (T b) f θ) (ha : 1 < α) (hu : α ≤ 2)
    (hf : ∀ n, Function.Even (f n).val)
    (hflow : ∀ {p : Smooth} {φ : ℕ → ℕ} {χ : Path} {v : Velocity},
      StrictMono φ → Tendsto (f ∘ φ) atTop (𝓝 p) → Maximal α (center p.val) χ v →
      lifetime α (center p.val) = ENNReal.ofReal (T b) → TerminalFlow b v) :
    Joint α b := by
  let S := T b
  obtain ⟨p,φ,hφ,hlim,hbl,χ,v,hm,hd,A,M,B,z,hv,hz,pz,h₀,h₁,hh,hsem,_,
    hmax,hcrit,hl,ht,hn,hlocal,ho,hphys,hflat,hvalue,hz'⟩ := h
  have hc (x : Point) : Tendsto (fun n => (f (φ n)).val x) atTop (𝓝 (p.val x)) :=
    (Schauder.continuous_value x).continuousAt.tendsto.comp hlim
  have he : Function.Even (center p.val) := by
    intro x
    have he' : p.val (-x) = p.val x := tendsto_nhds_unique (hc (-x))
      ((hc x).congr' (Eventually.of_forall fun n => (hf (φ n) x).symm))
    exact congrArg (· - mean p.val) he'
  refine ⟨center p.val,hbl,he,χ,v,z,M,A,B,hm,hd,?_,hv,hz,pz,h₀,h₁,hh,hsem,
    hmax,hcrit,hl,ht,hn,hlocal,ho,hphys,hflat,hvalue,hz'.1,hz'.2,hflow hφ hlim hm hbl.2.2.1⟩
  have hS := hbl.2.1
  have hsym (t : ℝ) (ht : t ∈ Ico 0 S) (x : Point) :
      χ t (-x) = χ t x ∧ v t (-x) = -v t x := by
    obtain ⟨s,hts,hst⟩ := exists_between ht.2
    have hs := hm.solves s (ht.1.trans_lt hts)
      (((ENNReal.ofReal_lt_ofReal_iff hS).mpr hst).trans_eq hbl.2.2.1.symm)
    exact FlowReflection.symmetry ha hu hs he ⟨ht.1,hts.le⟩ x
  intro t h
  rcases h.2.eq_or_lt with heq|h'
  · subst t
    change Function.Even (closeScalar S χ z S) ∧ Function.Odd (v S)
    rw [show closeScalar S χ z S = z by simp [closeScalar]]
    constructor
    · intro x
      refine tendsto_nhds_unique (h₀.tendsto_at (-x)) ((h₀.tendsto_at x).congr' ?_)
      filter_upwards [Ico_mem_nhdsLT hS] with s hs
      exact (hsym s hs x).1.symm
    · intro x
      have hvel := hv.2.2.2.2.2.2.1
      refine tendsto_nhds_unique (hvel.tendsto_at (-x)) ((hvel.tendsto_at x).neg.congr' ?_)
      filter_upwards [Ico_mem_nhdsLT hS] with s hs
      exact (hsym s hs x).2.symm
  · change Function.Even (closeScalar S χ z t) ∧ Function.Odd (v t)
    rw [show closeScalar S χ z t = χ t from ite_eq_left h']
    exact ⟨fun x => (hsym t ⟨h.1,h'⟩ x).1, fun x => (hsym t ⟨h.1,h'⟩ x).2⟩

theorem Joint.symmetric (h : Joint α b) : SymmetricSingularity α (T b) := by
  obtain ⟨f,hbl,he,χ,v,z,M,A,B,hm,hd,hs,hv,hz,pz,h₀,h₁,hh,hsem,
    hmax,hcrit,hl,ht,hn,hlocal,ho,hphys,hflat,hvalue,hz',hmat,_⟩ := h
  exact ⟨f,hbl,he,χ,v,z,M,A,B,hm,hd,hs,hv,hz,pz,h₀,h₁,hh,hsem,
    hmax,hcrit,hl,ht,hn,hlocal,ho,hphys,hflat,hvalue,hz',hmat⟩

theorem Joint.tangent (h : Joint α b) : TangentSingularity α b := by
  obtain ⟨f,hbl,he,χ,v,z,M,A,B,hm,hd,hs,hv,hz,pz,h₀,h₁,hh,hsem,
    hmax,hcrit,hl,ht,hn,hlocal,ho,hphys,hflat,hvalue,hz',hmat,hflow⟩ := h
  exact ⟨f,χ,v,M,he,hbl,hm,hd,fun t ht =>
    ⟨hv.2.2.2.2.1 t (Ico_subset_Icc_self ht),hv.2.2.1 t (Ico_subset_Icc_self ht)⟩,hflow⟩

set_option maxHeartbeats 1800000

/-- Retain the actual row sequence so that further conclusions can use
the very same subsequence. In particular the tangent statement holds
for every subsequence and corresponding classical maximal pair with
this lifetime. The geometric and jet bounds hold on the completed
slabs, independently of the choices of subsequence and time. -/
def Prepared (x : ℕ → Trials W α b first c C) : Prop :=
  ∃ (C' τ : ℝ) (θ : ℕ → Path) (u : ℕ → Velocity) (q : StripLimit.Profile) (y : LayerScale.Rows),
    40 ≤ b ∧ 0 < first ∧ 0 < c ∧ 0 < C ∧ 0 < C' ∧ 0 < τ ∧
    (∀ n, Solves α (datum n (x n)).val (T b) (θ n) (u n)) ∧
    Expansion (T b) (amplitudes α b first y) q θ ∧
    (∀ n, Growth b c C' n (y n)) ∧ (∀ n, EndStretch b c C τ n (y n)) ∧
    Geometry b first (1/2) 3 y q ∧
    ScaledJets b first y q (Icc 0 (T b)) 4 ∧
    (∀ m ≤ 2, ScaledJets b first y q (Icc 0 (T b)) m) ∧
    EndMap.Sparse b q ∧ OffCenter.Recovered x q u y ∧
    (∃ R > 0, ∀ n, RadialOn α b first R n (y n) (q n)) ∧
    SingularLimit α (T b) (fun n => datum n (x n)) θ ∧
    ∀ {p : Smooth} {φ : ℕ → ℕ} {χ : Path} {v : Velocity},
      StrictMono φ → Tendsto ((fun n => datum n (x n)) ∘ φ) atTop (𝓝 p) →
      Maximal α (center p.val) χ v → lifetime α (center p.val) = ENNReal.ofReal (T b) →
      TerminalFlow b v

theorem Prepared.joint {x : ℕ → Trials W α b first c C}
    (h : Prepared x) (ha : 1 < α) (hu : α ≤ 2) : Joint α b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,hl,hflow⟩ := h
  exact augment hl ha hu (fun n => FiniteHistory.datum_even n (x n)) hflow

theorem joint_of_complete (ha : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (ht : 0 < τ) (ht' : τ ≤ Stretch.window d.hi)
    (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ {W : ℕ → Schauder.Window} {first D : ℝ}
      {B : ℕ → ℝ} {x : ℕ → Trials W α b first c C}
      {s : ℕ → Seed W α b first c C} {r : ℕ → Step W α b first c C}
      {p : ℕ → ℕ → Entry (Trials W α b first c C) b},
      laws d α b c C τ c₀ → 0 < first → 0 < D → caps b first W →
      (∀ n, phased W (s n) (r n) d α c C τ c₀ n (p n)) →
      (∀ n, agrees n (p n) (x n)) → (∀ n, Complete ha hu (B n) D n (p n) (x n)) →
      (∀ n i, i ≤ n → ∀ t ∈ Icc 0 (T b),
        FlatDrop (strip ha hu.le (B n) (T_pos b) n (x n) i t)
          (width b first (rowLengths (p n) (x n)) i t) (1/2) 3) →
      EndMap.Sparse b (fun n => strip ha hu.le (B n) (T_pos b) n (x n)) →
      first ≤ 1 → (∀ n,
        RecoveryEnergy.Nested ha hu (B n) (T b) n (x n) (fun i => (p n i).y (x n)) ∧
        RecoveryEnergy.Plateaus ha hu (B n) (T b) n (x n) (fun i => (p n i).y (x n))) →
      (∃ R > 0, ∀ n, RadialOn α b first R n (rowLengths (p n) (x n))
        (strip ha hu.le (B n) (T_pos b) n (x n))) →
      Prepared x := by
  filter_upwards [eventually_ge_atTop 40,RecoveryEnergy.eventual_horizontal_margin ha hu,
    Turn.recovered_tangent ha hu hd hc hC ht ht' h₀ h₀']
    with b hb hr htangent W first D B x s r p hl hf hD hcap ho hx h hgeometry hcluster hf' hn hradial
  let g := fun n => datum n (x n)
  let y := fun n => rowLengths (p n) (x n)
  let θ := fun n => Clock.transported ha hu.le (B n) (g n)
  let u := fun n => Clock.physicalVelocity ha hu.le (B n) (g n)
  have hs (n : ℕ) : Solves α (g n).val (T b) (θ n) (u n) := (h n).1.2
  have hy (n : ℕ) : Growth b c (budget d c₀ C) n (y n) := (ho n).growth_at hl (x n)
  have hC' := budget_pos (d := d) (c₀ := c₀) hC
  obtain ⟨he,hi,hp,hj⟩ := StripLimit.recovered_estimates ha hu (by linarith : 0 < b) hf hc hC' hD hcap
    (B := B) (z := x) hy (fun n i ih => (hx n i ih).2)
    (fun n => (h n).1) (fun n => (h n).2.1)
  have hM (n : ℕ) (t : ℝ) (hr : t ∈ Icc 0 (T b)) :
      ((p n n).y (x n)).M t = fderiv ℝ (u n t) 0 := by
    rw [(h n).2.2 hr,matrix_speed ha hu.le (B n) (T_pos b) n (x n) n hr,
      ← total ha hu.le (B n) (T_pos b) n (x n) hr]
  have hw (n : ℕ) : EndStretch b c C τ n (y n) :=
    endStretch_of_stages (y := fun i => (p n i).y (x n)) (fun i hi => ((ho n).2.1 i hi).2 (x n))
  have hlim := from_lengths_ordered ha hu hb hc hC' hf (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 3) hc (zero_lt_one.trans_le hC) ht hs he hy hw hi hp hj hgeometry
  refine ⟨budget d c₀ C,τ,θ,u,_,y,hb,hf,hc,zero_lt_one.trans_le hC,hC',ht,
    hs,he,hy,hw,hgeometry,hp,hj,hcluster,
    ⟨ha,hu,B,(fun n i => (p n i).y (x n)),hf',hcap,hr,rfl,rfl,rfl,
      fun n => (h n).1,fun n => (hn n).1,fun n => (hn n).2⟩,hradial,hlim,?_⟩
  intro z φ χ v hφ hlim hm hlife
  refine ⟨Shear.regular_of_lifetime hm hlife,?_⟩
  have hzero (n : ℕ) (t : ℝ) (hr : t ∈ Icc 0 (T b)) : u n t 0 = 0 := by
    change Clock.physicalVelocity ha hu.le (B n) (datum n (x n)) t 0 = 0
    rw [total ha hu.le (B n) (T_pos b) n (x n) hr]
    exact speed_zero ha hu (B n) (T_pos b) n (x n) n hr
  exact htangent (X := fun _ => Trials W α b first c C)
    (E := fun _ => Trials W α b first c C → Smooth)
    (init := fun n => seedRule W (s (φ n))) (step := fun n => stepRule W (r (φ n)))
    (N := φ) (o := p ∘ φ) (x := x ∘ φ) (g := g ∘ φ) (θ := θ ∘ φ) (u := u ∘ φ)
    hl hφ.tendsto_atTop (fun n => ho (φ n)) (fun n => hs (φ n)) hlim
    (fun n => hzero (φ n)) (fun n => hM (φ n)) hm hlife

end GsqgSingular.Causal.Observed.Diagonal
