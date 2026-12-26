/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfilePrimitive
public import GsqgSingular.LateProfileLattice
public import GsqgSingular.GraphLevelLatticeEvolution
public import GsqgSingular.Horizontal.LatticeReal
public import GsqgSingular.Horizontal.LatticeMean
public import GsqgSingular.Horizontal.LatticeTime
public import GsqgSingular.LateGraphMask
public import GsqgSingular.LateGraphPrimitive
public import GsqgSingular.YoungStripInversion

@[expose] public section

/-!
# Moving-lattice fields and their physical times

No temporal extension is used to differentiate an endpoint. The
clock is differentiated within its physical interval, and the values
of the extension outside that interval are immaterial.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.LateProfile.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open LateGraph
open GraphLevel (Event bands slice)
open GraphLevel.Lattice (Evolves dx)
open YoungStrip (eval atom)

variable {P : Moving} {G : Grid}
  {e K s t Δ B c : ℝ} {m n i : ℕ}
  {u v f : P.Paths G K (domain e) m}
  {σ ν : ℝ → ℝ} {I : Set ℝ} {b : Event → ℝ}

def sheet (σ : ℝ → ℝ) (u : P.Paths G K (domain e) m) (q : Event) : ℝ :=
  GraphLevel.Lattice.graph P.interval u ((σ q.1.1,q.1.2),q.2)

def rate (σ ν : ℝ → ℝ) (u : P.Paths G K (domain e) m) (q : Event) : ℝ :=
  ν q.1.1 * sheet σ u q

theorem field_eq (u : P.Paths G K (domain e) m)
    (s : P.Time) (x y : ℝ) :
    field u s (x,y) =
      (value 0 (synth G (ENNReal.ofReal K) P.W (domain e) m x s u) y).re := by
  unfold field KernelData.graph
  rw [Weights.synth_atTime,synth_plain]

theorem realizes_field (u : P.Paths G K (domain e) m) (s : P.Time) :
    Realizes u s (field u s) := fun z _ => (field_eq u s z.1 z.2).symm

theorem sheet_eq (u : P.Paths G K (domain e) m)
    (hs : σ t ∈ Icc P.a 0) (x y : ℝ) :
    sheet σ u ((t,x),y) = field u ⟨σ t,hs⟩ (x,y) :=
  (GraphLevel.Lattice.graph_eq P.interval u ⟨σ t,hs⟩ x y).trans
    (field_eq u ⟨σ t,hs⟩ x y).symm

theorem slice_sheet (u : P.Paths G K (domain e) m)
    (hs : σ t ∈ Icc P.a 0) :
    slice (sheet σ u) t = field u ⟨σ t,hs⟩ :=
  funext fun z => sheet_eq u hs z.1 z.2

theorem field_add (u v : P.Paths G K (domain e) m) (s : P.Time) (x y : ℝ) :
    field (u+v) s (x,y) = field u s (x,y) + field v s (x,y) := by
  rw [field_eq,field_eq,field_eq,map_add,value_add,Pi.add_apply,Complex.add_re]

theorem field_sub (u v : P.Paths G K (domain e) m) (s : P.Time) (x y : ℝ) :
    field (u-v) s (x,y) = field u s (x,y) - field v s (x,y) := by
  rw [field_eq,field_eq,field_eq,map_sub,value_sub,Pi.sub_apply,Complex.sub_re]

theorem field_mask (hK : 0 ≤ K) (hb : CutBound G Δ i m K P.base B c)
    (u : P.Paths G K (domain e) m) (s : P.Time) (x y : ℝ) :
    field ((P.admissible hK).mask G (domain e) m (etaCoeff G Δ i) u) s (x,y) =
      eta G Δ i x * field u s (x,y) := by
  rw [field_eq,field_eq,(P.admissible hK).eta_mask hb,value_smul,
    Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem field_clock (u : P.Paths G K (domain e) m) (s : P.Time) (x y : ℝ)
    {w : C(P.Time,ℂ)} {a : ℝ} (ha : w s = (a:ℂ)) :
    field ((clock G (ENNReal.ofReal K) P.W (domain e) m w).map u) s (x,y) =
      a * field u s (x,y) := by
  rw [field_eq,field_eq]
  generalize h : (clock G (ENNReal.ofReal K) P.W (domain e) m w).map u = z
  have hz : synth G (ENNReal.ofReal K) P.W (domain e) m x s z =
      (a:ℂ) • synth G (ENNReal.ofReal K) P.W (domain e) m x s u := by
    refine (synth_hasSum z x s).unique (((synth_hasSum u x s).const_smul (a:ℂ)).congr_fun ?_)
    intro j
    rw [← h,Capped.wave,Capped.wave,clock_coeff,ha,smul_comm _ (a:ℂ)]
  rw [hz,value_smul,Pi.smul_apply,smul_eq_mul,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem atom_field (u : P.Paths G K (domain e) m)
    (s : P.Time) (x : ℝ) (y : domain e) :
    field u s (x,y.val) = (eval G (ENNReal.ofReal K) P.W m x s y u).re := by
  rw [field_eq,value,Compactness.rep_of_mem _ y.property,
    component_eq _ _ (Nat.zero_le m)]
  rfl

theorem field_dx (hn : n+1 ≤ m)
    (hx : ∀ j, LateGraph.symbol (G.freq j) • coeff u j = coeff v j)
    (s : P.Time) (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    field (dx hn u) s (x,y) = field v s (x,y) := by
  rw [bands_eq_domain] at hy
  let z : domain e := ⟨y,hy⟩
  rw [atom_field (dx hn u) s x z,atom_field v s x z]
  apply congrArg Complex.re
  rw [← (YoungStrip.eval_hasSum (dx hn u) s z x).tsum_eq,
    ← (YoungStrip.eval_hasSum v s z x).tsum_eq]
  refine tsum_congr fun j => congrArg (Capped.phase G j x * ·) ?_
  rw [atom,atom,GraphLevel.Lattice.dx_coeff,
    show P.W.ω s = 1 from rfl,one_mul,← hx,smul_apply,map_smul,map_smul]
  rfl

theorem horizontal (u : P.Paths G K (domain e) m)
    (hn : n+1 ≤ m) (hs : σ t ∈ Icc P.a 0) (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    HasDerivAt (fun r => sheet σ u ((t,r),y)) (sheet σ (dx hn u) ((t,x),y)) x := by
  have h := GraphLevel.Lattice.horizontal P.interval hn u ⟨σ t,hs⟩ x hy
  rw [show P.W.ω ⟨σ t,hs⟩ = 1 from rfl,div_one] at h
  exact h

theorem graph_eq (hm : 0 < m) (hs : σ t ∈ Icc P.a 0)
    (hx : ∀ j, LateGraph.symbol (G.freq j) • coeff u j = coeff v j)
    (hb : ∀ x, ∀ y ∈ bands e, b ((t,x),y) = field f ⟨σ t,hs⟩ (x,y))
    (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    Primitive.graph b (sheet σ u) ((t,x),y) = field (f+v) ⟨σ t,hs⟩ (x,y) := by
  change b ((t,x),y) + deriv (fun r => sheet σ u ((t,r),y)) x = _
  have hn : 0+1 ≤ m := hm
  rw [hb x y hy,(horizontal u hn hs x hy).deriv,sheet_eq _ hs,
    field_dx hn hx _ _ hy,field_add]

theorem physical_time {w : P.Paths G K (domain e) n}
    (h : Evolves u w) (hm : MapsTo σ I (Icc P.a 0)) (ht : t ∈ I)
    (hd : HasDerivWithinAt σ (ν t) I t) (x : ℝ) {y : ℝ} (hy : y ∈ bands e) :
    HasDerivWithinAt (fun r => sheet σ u ((r,x),y))
      (rate σ ν w ((t,x),y)) I t := by
  have he := (h.time P.interval ⟨σ t,hm ht⟩ x hy).comp (h := σ) t hd hm
  rw [mul_comm] at he
  exact he

theorem physical_ux (u : P.Paths G K (domain e) m)
    (hm : 0 < m) (hs : σ t ∈ Icc P.a 0) {y : ℝ} (hy : y ∈ bands e) :
    Differentiable ℝ fun x => sheet σ u ((t,x),y) :=
  fun x => (horizontal u (n := 0) hm hs x hy).differentiableAt

theorem physical_dx (u : P.Paths G K (domain e) m)
    (hn : n+1 ≤ m) (hs : σ t ∈ Icc P.a 0) (ν : ℝ → ℝ) (x : ℝ)
    {y : ℝ} (hy : y ∈ bands e) :
    HasDerivAt (fun r => rate σ ν u ((t,r),y)) (rate σ ν (dx hn u) ((t,x),y)) x :=
  (horizontal u hn hs x hy).const_mul (ν t)

theorem sheet_continuous (u : P.Paths G K (domain e) m)
    (hm : MapsTo σ I (Icc P.a 0)) (hs : ContinuousOn σ I)
    {y : ℝ} (hy : y ∈ bands e) :
    ContinuousOn (fun z : ℝ × ℝ => sheet σ u ((z.2,z.1),y)) (univ ×ˢ I) := by
  rw [bands_eq_domain] at hy
  let a : domain e := ⟨y,hy⟩
  let D : Set (ℝ × ℝ) := univ ×ˢ I
  let s : D → P.Time := fun z => ⟨σ z.val.2,hm z.property.2⟩
  have h : Continuous s := (hs.comp_continuous continuous_subtypeVal.snd
    (fun z : D => z.property.2)).subtype_mk _
  have h₁ := (synth_continuous u).comp (continuous_subtypeVal.fst.prodMk h)
  have h₂ := Complex.continuous_re.comp ((coordCLM (domain e) m 0 a).continuous.comp h₁)
  rw [continuousOn_iff_continuous_domRestrict]
  apply h₂.congr
  intro z
  change _ = sheet σ u ((z.val.2,z.val.1),y)
  rw [sheet_eq u (hm z.property.2),atom_field u (s z) z.val.1 a]
  rfl

theorem rate_continuous (u : P.Paths G K (domain e) m)
    (hm : MapsTo σ I (Icc P.a 0)) (hs : ContinuousOn σ I) (hv : ContinuousOn ν I)
    {y : ℝ} (hy : y ∈ bands e) :
    ContinuousOn (fun z : ℝ × ℝ => rate σ ν u ((z.2,z.1),y)) (univ ×ˢ I) :=
  (show ContinuousOn (fun z : ℝ × ℝ => ν z.2) (univ ×ˢ I) from
    hv.comp (s := (univ ×ˢ I : Set (ℝ × ℝ))) continuous_snd.continuousOn (fun _ h => h.2)).mul (sheet_continuous u hm hs hy)

theorem rate_derivative_continuous (u : P.Paths G K (domain e) m)
    (h : 0 < m) (hm : MapsTo σ I (Icc P.a 0))
    (hs : ContinuousOn σ I) (hv : ContinuousOn ν I)
    {y : ℝ} (hy : y ∈ bands e) :
    ContinuousOn (fun z : ℝ × ℝ =>
      deriv (fun x => rate σ ν u ((z.2,x),y)) z.1) (univ ×ˢ I) := by
  have hn : 0+1 ≤ m := h
  exact (rate_continuous (dx hn u) hm hs hv hy).congr fun z hz =>
    (physical_dx u hn (hm hz.2) ν z.1 hy).deriv

end GsqgSingular.LateProfile.Lattice
