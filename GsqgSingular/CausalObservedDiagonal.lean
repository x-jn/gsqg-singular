/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedTangent
public import GsqgSingular.CausalObservedWind
public import GsqgSingular.CausalObservedClock
public import GsqgSingular.TrialClosure
public import GsqgSingular.StripLimitUpdate

@[expose] public section

/-!
# Passage to a single physical tangent from finite trials

A fourth-order bound on each physical prefix and agreement of the final
matrix on the completed slab suffice. Neither a rectangle test nor a
support or plateau hypothesis enters this implication. The endpoint
test uses the norm of the actual velocity gradient. The construction
of the required choices is a separate question.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Diagonal

open SmoothStability Scales LayerScale FrameChain FiniteHistory TrialUpdate

variable {α b first c C τ c₀ D : ℝ} {d : WaveBounds} {K : ℕ → ℝ}
  {W : ℕ → Schauder.Window} {lo hi : ℕ → ℝ}

theorem terminal_energy (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hc : 0 < c)
    {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity}
    (hs : ∀ n, Solves α (g n).val (T b) (θ n) (u n))
    (h : ∀ n, c * H b n ≤ ‖fderiv ℝ (u n (T b)) 0‖) :
    Tendsto (fun n => hsEnergy 4 (fourier (θ n (T b)))) atTop atTop := by
  refine tendsto_atTop.2 fun A => ?_
  filter_upwards [((tendsto_H hb).const_mul_atTop hc).eventually
    (eventually_gt_atTop (2 * (Wiener.embedding * Real.sqrt A)))] with n hn
  apply le_of_not_gt
  intro hA
  have ht := right_mem_Icc.mpr (T_pos b).le
  have hf := Lifetime.slice (hs n) ht
  have hd := Terminal.fderiv_zero_le_wiener ha hu.le hf
    (EnergyUnique.velocity_slice (hs n) ht).continuous ((hs n).law _ ht)
  exact hn.not_ge ((h n).trans (hd.trans (mul_le_mul_of_nonneg_left
    ((Wiener.le_h4_of_smooth ha hu.le hf).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hA.le) Wiener.embedding_pos.le))
    (by norm_num))))

/-- All the conclusions here concern one and the same centered datum. -/
def TangentSingularity (α b : ℝ) : Prop :=
  ∃ (f : Field) (χ : Path) (v : Velocity) (A : ℝ), Function.Even f ∧
    BlowupAt α (T b) f ∧ Maximal α f χ v ∧ Diverges α χ (T b) ∧
    (∀ t ∈ Ico 0 (T b), (∀ x, ‖v t x‖ ≤ A) ∧ speedSqMean (v t) ≤ 2*A^2) ∧
    ∃ h : ∀ S, 0 < S → S < T b → TorusFlow.Regular S v,
      Turn.Tangent b (Turn.flowMatrix v h) (fun t => fderiv ℝ (v t) 0) ∧
      Turn.StretchOrders b (Turn.length v h) ∧
      Shear.Terminal b (Shear.direction v h) v ∧ StripLimit.PhysicalOrders (T b) v ∧
      Turn.Fast b (fun t => fderiv ℝ (v t) 0) (Turn.length v h)

abbrev Seed (W : ℕ → Schauder.Window) (α b first c C : ℝ) :=
  Trials W α b first c C → Wave → Smooth → Prop

abbrev Step (W : ℕ → Schauder.Window) (α b first c C : ℝ) :=
  ℕ → Trials W α b first c C → Stage b → Wave → Smooth → Prop

def Complete (ha : 1 < α) (hu : α < 2) (B D : ℝ) (n : ℕ)
    (p : ℕ → Entry (Trials W α b first c C) b) (x : Trials W α b first c C) : Prop :=
  FiniteHistory.physical ha hu n B x (T b) ∧
  (∀ t ∈ Icc 0 (T b), controlled b first D n (rowLengths p x)
    (strip ha hu.le B (T_pos b) n x) t) ∧
  EqOn ((p n).y x).M (matrix ha hu.le B (T_pos b) n x n) (Icc 0 (T b))

theorem of_complete (ha : 1 < α) (hu : α < 2)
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
      TangentSingularity α b := by
  filter_upwards [eventually_gt_atTop 0,Turn.recovered_tangent ha hu hd hc hC ht ht' h₀ h₀']
    with b hb htangent W first D B x s r p hl hf hD hcap ho hx h
  let g := fun n => datum n (x n)
  let y := fun n => rowLengths (p n) (x n)
  let θ := fun n => Clock.transported ha hu.le (B n) (g n)
  let u := fun n => Clock.physicalVelocity ha hu.le (B n) (g n)
  have hs (n : ℕ) : Solves α (g n).val (T b) (θ n) (u n) := (h n).1.2
  have hy (n : ℕ) : Growth b c (budget d c₀ C) n (y n) := (ho n).growth_at hl (x n)
  have hC' := budget_pos (d := d) (c₀ := c₀) hC
  obtain ⟨he,hi,hp,hj⟩ := StripLimit.recovered_estimates ha hu hb hf hc hC' hD hcap
    (B := B) (z := x) hy (fun n i ih => (hx n i ih).2)
    (fun n => (h n).1) (fun n => (h n).2.1)
  have hM (n : ℕ) (t : ℝ) (hr : t ∈ Icc 0 (T b)) :
      ((p n n).y (x n)).M t = fderiv ℝ (u n t) 0 := by
    rw [(h n).2.2 hr,matrix_speed ha hu.le (B n) (T_pos b) n (x n) n hr,
      ← total ha hu.le (B n) (T_pos b) n (x n) hr]
  have he' := terminal_energy ha hu hb hc hs (fun n =>
    (((ho n).2.1 n le_rfl).2 (x n)).final.trans_eq
      (congrArg (fun M => ‖M‖) (hM n _ (right_mem_Icc.mpr (T_pos b).le))))
  have hb' := (shorter hb (zero_lt_one.trans ha) hc hC' hf hy hp).bounded hs he
  obtain ⟨f,φ,hφ,hlim,hbl,χ,v,hm,hdiv,hv⟩ :=
    SmoothLimit.extract_centered ha hu.le hi hs hb' he'
  obtain ⟨D',hD',hj'⟩ := StripLimit.common_scale hj
  have hvel := (StripLimit.velocity_series ha hu hb hf he hy hD' hj').uniform hu.le hs he
  have hbound : ∃ A : ℝ, ∀ t ∈ Ico 0 (T b), ∀ z, ‖v t z‖ ≤ A :=
    ⟨_,fun t htt z => le_of_tendsto ((hv t htt).2 z).norm
      (Eventually.of_forall fun n => hvel (φ n) t htt z)⟩
  obtain ⟨A,hA⟩ := hbound
  have hv' := Shear.regular_of_lifetime hm hbl.2.2.1
  refine ⟨center f.val,χ,v,A,?_,hbl,hm,hdiv,?_,hv',?_⟩
  · have heval (z : Point) : Tendsto (fun n => (g (φ n)).val z) atTop (𝓝 (f.val z)) :=
      (Schauder.continuous_value z).continuousAt.tendsto.comp hlim
    intro z
    have heven : f.val (-z) = f.val z := tendsto_nhds_unique (heval (-z))
      ((heval z).congr' (Eventually.of_forall fun n => (datum_even (φ n) (x (φ n)) z).symm))
    exact congrArg (· - mean f.val) heven
  · intro t htt
    obtain ⟨S,hts,hst⟩ := exists_between htt.2
    have hsol := hm.solves S (htt.1.trans_lt hts)
      (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr hst).trans_eq hbl.2.2.1.symm)
    exact ⟨hA _ htt,SmoothTrace.speed_le
      (EnergyUnique.velocity_slice hsol ⟨htt.1,hts.le⟩).continuous (hA _ htt)⟩
  have hzero (n : ℕ) (t : ℝ) (hr : t ∈ Icc 0 (T b)) : u n t 0 = 0 := by
    change Clock.physicalVelocity ha hu.le (B n) (datum n (x n)) t 0 = 0
    rw [total ha hu.le (B n) (T_pos b) n (x n) hr]
    exact speed_zero ha hu (B n) (T_pos b) n (x n) n hr
  exact htangent (X := fun _ => Trials W α b first c C)
    (E := fun _ => Trials W α b first c C → Smooth)
    (init := fun n => seedRule W (s (φ n))) (step := fun n => stepRule W (r (φ n)))
    (N := φ) (o := p ∘ φ) (x := x ∘ φ) (g := g ∘ φ) (θ := θ ∘ φ) (u := u ∘ φ)
    hl hφ.tendsto_atTop (fun n => ho (φ n)) (fun n => hs (φ n)) hlim
    (fun n => hzero (φ n)) (fun n => hM (φ n)) hm hbl.2.2.1

/-- In the first test we need ordinary scaled fourth derivatives only.
In the second, the measured matrix of the last stage alone must agree. -/
def Tests (ha : 1 < α) (hu : α < 2) (B D : ℝ) (n : ℕ)
    (p : ℕ → Entry (Trials W α b first c C) b) (x : Trials W α b first c C) : Prop :=
  ∀ S ∈ Ioc 0 (T b), FiniteHistory.physical ha hu n B x S →
    (∀ t ∈ Icc 0 S, controlled b first D n (rowLengths p x)
      (strip ha hu.le B (T_pos b) n x) t) ∧
    (S = T b → EqOn ((p n).y x).M (matrix ha hu.le B (T_pos b) n x n) (Icc 0 S))

def Choices (ha : 1 < α) (hu : α < 2) (d : WaveBounds)
    (b first c C D τ c₀ : ℝ) (W : ℕ → Schauder.Window) : Prop :=
  ∀ n, ∃ᶠ B : ℝ in atTop, ∃ (s : Seed W α b first c C) (r : Step W α b first c C),
    firstChoice (seedRule W s) d b τ ∧
    (∀ i, i+1 ≤ n → nextChoice (stepRule W r) d α c C τ c₀ i) ∧
    ∀ p : ℕ → Entry (Trials W α b first c C) b, phased W s r d α c C τ c₀ n p →
      ∀ x, agrees n p x → Tests ha hu B D n p x

theorem choose_row (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hD : 0 < D) (hC : 1 ≤ C) (hc' : c ≤ 1) (hroom : room α b c)
    (hd : d.good) (ht : 0 ≤ τ) (ht' : τ ≤ 1) (h₀ : 0 < c₀)
    (hl : laws d α b c C τ c₀) (hW : ∀ i, (W i).profiles.Nonempty)
    (steps : Choices ha hu d b first c C D τ c₀ W) (n : ℕ) :
    ∃ (B : ℝ) (s : Seed W α b first c C) (r : Step W α b first c C)
      (p : ℕ → Entry (Trials W α b first c C) b) (x : Trials W α b first c C),
      phased W s r d α c C τ c₀ n p ∧ agrees n p x ∧ Complete ha hu B D n p x := by
  let lo := LayerScale.lower α b first C
  let hi := LayerScale.upper α b first c
  obtain ⟨A,hA,h₁⟩ := datum_bounded (W := W) (lo := lo) (hi := hi) n
    (threshold b first (budget d c₀ C) D lo hi n)
  obtain ⟨B,⟨s,r,hs,hr,hp⟩,hB⟩ := ((steps n).and_eventually (eventually_ge_atTop A)).exists
  have hα := zero_lt_one.trans ha
  obtain ⟨p,ho⟩ := exists_chain hd hα ht ht' h₀ hl hs hr
  obtain ⟨F,hF,ha',hfix⟩ := makeUpdate hα hb hC hroom ho
  obtain ⟨x,hx⟩ := Schauder.trial_fixed_point hW (lower_le_upper hα hc' hC) F hF ha'
  have hx' := hfix x hx
  have hy := ho.growth_at hl x
  have htest := hp p ho x hx'
  refine ⟨B,s,r,p,x,ho,hx',?_⟩
  have hfull : FiniteHistory.physical ha hu n B x (T b) := by
    have hstep (S : ℝ) (hS : S ∈ Ioc 0 (T b)) (h : FiniteHistory.physical ha hu n B x S) :
        Clock.h4 (Clock.transported ha hu.le B (datum n x) S) < B := by
      have htS : S ∈ Icc 0 (T b) := ⟨hS.1.le,hS.2⟩
      have hv := (htest S hS h).1 S (right_mem_Icc.mpr hS.1.le)
      exact (h4_bound hD hf hy htS hv (a := Schauder.amplitude x)
        (lo := lo) (hi := hi) (fun i => (x.2 i).property)
        (fun i => strip_regular ha hu.le B (T_pos b) n x i htS)
        (Clock.state ha hu.le B (datum n x) S)
        (superposition ha hu.le B (T_pos b) n x htS)).trans_lt (hA.trans_le hB)
    obtain ⟨_,he,_,hs⟩ := Clock.bootstrap ha hu.le B (T_pos b) ((h₁ x).trans_le hB)
      (fun S hS he hp _ => hstep S hS ⟨he,hp⟩)
    exact ⟨he,hs⟩
  obtain ⟨hv,hm⟩ := htest _ (right_mem_Ioc.mpr (T_pos b)) hfull
  exact ⟨hfull,hv,hm rfl⟩

theorem from_choices (ha : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hc' : c ≤ 1) (hC : 1 ≤ C)
    (ht : 0 < τ) (ht' : τ ≤ Stretch.window d.hi)
    (h₀ : 0 < c₀) (h₀' : c₀ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ {first D : ℝ} {K : ℕ → ℝ},
      laws d α b c C τ c₀ → 0 < first → first ≤ 1 → (∀ m, 1 ≤ K m) → 0 < D →
      Choices ha hu d b first c C D τ c₀ (box b first K) → TangentSingularity α b := by
  filter_upwards [eventually_gt_atTop 0,eventual_room (zero_lt_one.trans ha) hc,
    of_complete ha hu hd hc hC ht ht' h₀ h₀'] with b hb hroom htangent first D K hl hf hf' hK hD h
  have hτ : τ ≤ 1 := ht'.trans ((min_le_left _ _).trans (by norm_num))
  choose B s r p x h using choose_row ha hu hb hf hD hC hc' hroom hd ht.le hτ h₀ hl
    (box_nonempty hf hf' hK b) h
  exact htangent (B := B) (x := x) (s := s) (r := r) (p := p) hl hf hD (box_caps hf hf' hK)
    (fun n => (h n).1) (fun n => (h n).2.1) (fun n => (h n).2.2)

end GsqgSingular.Causal.Observed.Diagonal
