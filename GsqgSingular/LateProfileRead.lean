/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateProfileFamily
public import GsqgSingular.LateProfileClassical
public import GsqgSingular.LateProfileSeed
public import GsqgSingular.LateIterationSpace
public import GsqgSingular.YoungStripInversion
public import GsqgSingular.Horizontal.LatticeReal
public import GsqgSingular.Horizontal.LatticeMean

@[expose] public section

/-!
# Evaluating the late iteration on the physical clock

The lattice origin is preserved by both symmetries. Time samples on
varying slabs are compared through their padded representatives.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 900000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.LateProfile.Lattice
open Horizontal Horizontal.Capped
open LateIteration LateGraph
open GraphLevel (Event bands)
open YoungStrip (eval atom flip)

variable {G : Grid} {T : Type*} [TopologicalSpace T] [CompactSpace T]
  {W : Weights T} {J : ℝ≥0∞} {e K s : ℝ} {m : ℕ}
  {u : Space G J W (VerticalJet.domain e) m} {t : T} {F : Event → ℝ}

theorem parity_represents {σ : ℂ} (hp : Parity σ u) (t : T) :
    Represents u t (Capped.field u t) :=
  Hermitian.represents hp.1 t

theorem read_eval (u : Space G J W (VerticalJet.domain e) m)
    (t : T) (x : ℝ) (y : VerticalJet.domain e) :
    eval G J W m x t y u =
      value 0 (synth G J W (VerticalJet.domain e) m x t u) y.val := by
  rw [value,Compactness.rep_of_mem _ y.property,
    VerticalJet.component_eq _ _ (Nat.zero_le m)]
  rfl

theorem eval_reflection {σ : ℂ} (hp : Parity σ u) (t : T) (x : ℝ)
    (y : VerticalJet.domain e) :
    eval G J W m (-x) t (flip y) u = σ * eval G J W m x t y u := by
  rw [← (YoungStrip.eval_hasSum u t (flip y) (-x)).tsum_eq,
    ← (YoungStrip.eval_hasSum u t y x).tsum_eq,← (Equiv.neg ℤ).tsum_eq,← tsum_mul_left]
  refine tsum_congr fun j => ?_
  simp only [Equiv.neg_apply,YoungStrip.phase_flip,YoungStrip.atom_value]
  change Capped.phase G j x * value 0 (coeff u (-j) t) (-(y:ℝ)) = _
  rw [hp.2]
  ring

theorem realized_eval (hr : Realizes u t (fun z => F ((s,z.1),z.2)))
    (x : ℝ) (y : VerticalJet.domain e) :
    (eval G J W m x t y u).re = F ((s,x),y.val) := by
  rw [read_eval]
  exact hr (x,y.val) y.property

theorem reflected (hp : Parity 1 u)
    (hr : Realizes u t (fun z => F ((s,z.1),z.2))) :
    Primitive.Reflected e s F := by
  intro x y hy
  rw [bands_eq_domain] at hy
  have h := eval_reflection hp t x ⟨y,hy⟩
  rw [one_mul] at h
  exact (realized_eval hr (-x) (flip ⟨y,hy⟩)).symm.trans
    ((congrArg Complex.re h).trans (realized_eval hr x ⟨y,hy⟩))

theorem odd (hp : Parity (-1) u)
    (hr : Realizes u t (fun z => F ((s,z.1),z.2))) :
    ∀ x, ∀ y ∈ bands e, F ((s,-x),-y) = -F ((s,x),y) := by
  intro x y hy
  rw [bands_eq_domain] at hy
  have h := congrArg Complex.re (eval_reflection hp t x ⟨y,hy⟩)
  rw [neg_one_mul,Complex.neg_re,realized_eval hr,realized_eval hr] at h
  exact h

theorem periodic_event (hr : Realizes u t (fun z => F ((s,z.1),z.2))) :
    Primitive.HorizontalPeriod (G.period/2) F s e := by
  intro y hy x
  rw [bands_eq_domain] at hy
  change F ((s,x+2*(G.period/2)),y) = F ((s,x),y)
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  have h := hr (x+G.period,y) hy
  change (value 0 (synth G J W _ m (x+G.period) t u) y).re = _ at h
  rw [periodic] at h
  exact h.symm.trans (hr (x,y) hy)

variable {I : Set ℝ} [CompactSpace I] {P : Moving}
    {E : Set ℝ} [CompactSpace E]

theorem synth_pad (u : P.Paths G K E m) (x : ℝ)
    (t : I) (ht : t.val ∈ Icc P.a 0) :
    synth G 0 (LateIteration.uniform I) E m x t (pad I u) =
      synth G (ENNReal.ofReal K) P.W E m x ⟨t,ht⟩ u := by
  have hs := synth_hasSum (pad I u) x t
  have hw : Capped.wave (pad I u) x t = Capped.wave u x ⟨t,ht⟩ := by
    funext j
    rw [Capped.wave,Capped.wave,pad_apply,projIcc_of_mem _ ht]
  rw [hw] at hs
  exact hs.unique (synth_hasSum u x ⟨t,ht⟩)

variable {X : Type*} [TopologicalSpace X]

theorem common_synth {u : X → Common I G E m} {x : X → ℝ} {t : X → I}
    (hu : Continuous u) (hx : Continuous x) (ht : Continuous t) :
    Continuous fun z => synth G 0 (LateIteration.uniform I) E m (x z) (t z) (u z) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  have hd : Tendsto
      (fun v => synth G 0 (LateIteration.uniform I) E m (x v) (t v) (u v - u z))
      (𝓝 z) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun v => ‖u v - u z‖)
      (Eventually.of_forall fun v => ?_)
      (tendsto_iff_norm_sub_tendsto_zero.mp (hu.tendsto z))
    exact (wave_sum_bound (u v - u z) (x v) (t v)).trans_eq (one_mul _)
  have h₀ : Continuous (fun v => synth G 0 (LateIteration.uniform I) E m (x v) (t v) (u z)) :=
    (synth_continuous (u z)).comp (hx.prodMk ht)
  simpa only [ContinuousAt,map_sub,sub_add_cancel,zero_add] using hd.add (h₀.tendsto z)

theorem common_value {u : X → Common I G (VerticalJet.domain e) m} {x : X → ℝ}
    {t : X → I} {y : X → ℝ}
    (hu : Continuous u) (hx : Continuous x) (ht : Continuous t) (hy : Continuous y)
    (he : ∀ z, y z ∈ VerticalJet.domain e) :
    Continuous fun z => (value 0
      (synth G 0 (LateIteration.uniform I) (VerticalJet.domain e) m (x z) (t z) (u z))
      (y z)).re := by
  refine Complex.continuous_re.comp (continuous_iff_continuousAt.mpr fun z => ?_)
  exact value_tendsto 0 (common_synth hu hx ht).continuousAt
    (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hy.continuousAt
      (Eventually.of_forall he)) (he z)

theorem samples {Q : X → Moving} {u : ∀ x, (Q x).Paths G K (VerticalJet.domain e) m}
    {lam : X → ℝ → ℝ} {s : X → ℝ}
    {Z : X → Event → ℝ} {τ : X → ℝ}
    (ht : ∀ x, τ x ∈ Icc (Q x).a 0)
    (hr : ∀ x, Realizes (u x) ⟨τ x,ht x⟩ (fun z => Z x ((s x,z.1),z.2)))
    (htrack : Tracked I u) (hi : ∀ x, τ x ∈ I)
    (hτ : Continuous τ) (hl : Continuous fun x => lam x (s x)) :
    Plane.Samples e lam s Z := by
  let A := (X × Point) × bands e
  let a : A → X := fun z => z.1.1
  have ha : Continuous a := continuous_fst.fst
  let t : A → I := fun z => ⟨τ (a z),hi (a z)⟩
  let y : A → ℝ := fun z => z.2.val
  let x : A → ℝ := fun z => lam (a z) (s (a z)) * z.1.2.1
  have ht' : Continuous t := (hτ.comp ha).subtype_mk _
  have hx : Continuous x := (hl.comp ha).mul continuous_fst.snd.fst
  have hy : Continuous y := continuous_snd.subtypeVal
  have he (z : A) : y z ∈ VerticalJet.domain e := by
    rw [← bands_eq_domain]
    exact z.2.property
  have hc : Continuous (fun z : A => pad I (u (a z))) := by
    unfold Tracked at htrack
    exact htrack.comp ha
  apply (common_value hc hx ht' hy he).congr
  intro z
  rw [synth_pad (u (a z)) (x z) (t z) (ht (a z))]
  exact hr (a z) (x z,y z) (he z)


theorem combined_samples {Q : X → Moving}
    {u v : ∀ x, (Q x).Paths G K (VerticalJet.domain e) m}
    {σ lam : X → ℝ → ℝ} {s : X → ℝ} {b : X → Event → ℝ}
    (hm : 0 < m)
    (ht : ∀ x, σ x (s x) ∈ Icc (Q x).a 0)
    (hx : ∀ x j, LateGraph.symbol (G.freq j) • coeff (u x) j = coeff (v x) j)
    (htrack : Tracked I v) (hi : ∀ x, σ x (s x) ∈ I)
    (hτ : Continuous fun x => σ x (s x)) (hl : Continuous fun x => lam x (s x))
    (hb : Plane.Samples e lam s b) :
    Plane.Samples e lam s (fun x => Primitive.graph (b x) (sheet (σ x) (u x))) := by
  have h₀ (x : X) :
      Realizes (v x) ⟨σ x (s x),ht x⟩ (GraphLevel.slice (sheet (σ x) (v x)) (s x)) := by
    rw [slice_sheet _ (ht x)]
    exact realizes_field (v x) ⟨σ x (s x),ht x⟩
  have h₁ := samples (Z := fun x => sheet (σ x) (v x)) (s := s)
    (τ := fun x => σ x (s x)) (lam := lam) ht h₀ htrack hi hτ hl
  unfold Plane.Samples at *
  exact (hb.add h₁).congr fun p =>
    (graph_sheet hm (ht p.1.1) (hx p.1.1) (b p.1.1) _ p.2.property).symm

end GsqgSingular.LateProfile.Lattice
