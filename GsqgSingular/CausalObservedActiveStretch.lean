/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedOrders
public import GsqgSingular.CausalObservedTerminal
public import Mathlib.Topology.Algebra.Group.Order

@[expose] public section

/-!
# Stretch exponents for the physical flow
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Turn

open SmoothStability TorusFlow MovingFrame Scales FrameChain

variable {α S b K κ c C τ c₀ : ℝ} {θ : Path} {u v : Velocity}
  {χ : Path} {f : Smooth} {d : WaveBounds}

def flowMatrix (v : Velocity) (h : ∀ S, 0 < S → S < T b → Regular S v) (t : ℝ) : Mat :=
  if ht : t ∈ Ico 0 (T b) then
    let S := (t + T b)/2
    have hs : t < S := by unfold S; linarith [ht.2]
    have hp := ht.1.trans_lt hs
    have hs' : S < T b := by unfold S; linarith [ht.2]
    let hv := h S hp hs'
    fderiv ℝ (flow hv (TorusFlow.start hv) ⟨t,ht.1,hs.le⟩) 0
  else 0

def length (v : Velocity) (h : ∀ S, 0 < S → S < T b → Regular S v) (t : ℝ) :=
  FrameExistence.length (flowMatrix v h t (1,0))

theorem direction_eq (v : Velocity) (h : ∀ S, 0 < S → S < T b → Regular S v) (t : ℝ) :
    Shear.direction v h t = FrameExistence.axis (flowMatrix v h t (1,0)) := by
  by_cases ht : t ∈ Ico 0 (T b)
  · rw [Shear.direction,flowMatrix,dite_eq_left ht,dite_eq_left ht]
  simp [Shear.direction,flowMatrix,ht,FrameExistence.axis]

theorem columnAt_continuous (ha : 1 < α) (hu : α ≤ 2) (hS : 0 < S) (t : Icc 0 S) :
    Continuous (columnAt (α := α) hS t) := by
  let a : Icc 0 S := ⟨0,left_mem_Icc.mpr hS.le⟩
  have hc := family_flow (fun f => of_solves (solves f)) (active_family ha hu S)
    (continuous_const (y := a)) (continuous_const (y := t))
  exact (hc.deriv.continuous.comp (continuous_id.prodMk (continuous_const (y := (0:Point))))).clm_apply
    continuous_const

theorem columnAt_eq (ha : 1 < α) (hu : α ≤ 2) (hS : 0 < S) (t : Icc 0 S) (f : domain α S)
    (h : Solves α f.val.val S θ u) :
    columnAt hS t f =
      fderiv ℝ (flow (of_solves h) (TorusFlow.start (of_solves h)) t) 0 (1,0) :=
  congrArg (fun F : Point ≃ Point => fderiv ℝ F 0 (1,0))
    (flow_congr _ (of_solves h) (Stability.unique_closed ha hu (solves f) h).2
      (TorusFlow.start (of_solves h)) t)

theorem columnAt_frame (ha : 1 < α) (hu : α ≤ 2) (hS : 0 < S) (hST : S ≤ T b)
    (t : Icc 0 S) (f : domain α S) (h : Solves α f.val.val (T b) θ u)
    (y : Stage b) (h₀ : ∀ r ∈ Icc 0 S, u r 0 = 0)
    (hM : ∀ r ∈ Icc 0 S, y.M r = fderiv ℝ (u r) 0) :
    FrameExistence.length (columnAt hS t f) = y.F.g t := by
  have h' := Lifetime.restrict h hS hST
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hST
  have hX : Trajectory S u (fun _ => 0) := by
    intro r hr
    rw [h₀ _ hr]
    exact hasDerivWithinAt_const _ _ _
  have hY : FlowJacobian.Variation S u (fun _ => 0) (fun r => y.F.g r • y.F.e r) := by
    intro r hr
    rw [← hM _ hr]
    exact (y.F.first_column (hsub hr)).mono hsub
  have he := FlowJacobian.forward_variation h' hX hY t
  rw [y.F.g_zero,y.F.e_zero,one_smul] at he
  rw [columnAt_eq ha hu hS t f h',he]
  exact y.F.column_length (hsub t.property)

theorem length_tendsto (ha : 1 < α) (hu : α ≤ 2) {g : ℕ → Smooth}
    {θ : ℕ → Path} {u : ℕ → Velocity} {y : ℕ → Stage b}
    (hf : ∀ S, 0 < S → S < T b → Solves α f.val S χ v)
    (hg : Tendsto g atTop (𝓝 f)) (h : ∀ n, Solves α (g n).val (T b) (θ n) (u n))
    (h₀ : ∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0)
    (hM : ∀ n r, r ∈ Icc 0 (T b) → (y n).M r = fderiv ℝ (u n r) 0)
    (hv : ∀ S, 0 < S → S < T b → Regular S v)
    (t : ℝ) (ht : t ∈ Ico 0 (T b)) :
    Tendsto (fun n => (y n).F.g t) atTop (𝓝 (length v hv t)) ∧ 0 < length v hv t := by
  let S := (t + T b)/2
  have hs : t < S := by unfold S; linarith [ht.2]
  have hp := ht.1.trans_lt hs
  have hs' : S < T b := by unfold S; linarith [ht.2]
  let z : Icc 0 S := ⟨t,ht.1,hs.le⟩
  let f' : domain α S := ⟨f,χ,v,hf S hp hs'⟩
  let g' : ℕ → domain α S := fun n => ⟨g n,θ n,u n,Lifetime.restrict (h n) hp hs'.le⟩
  have hg' : Tendsto g' atTop (𝓝 f') := tendsto_subtype_rng.mpr hg
  have hcol : length v hv t = FrameExistence.length (columnAt hp z f') := by
    rw [length,flowMatrix,dite_eq_left ht,columnAt_eq ha hu hp z f' (hf S hp hs')]
  rw [hcol]
  have hD := columnAt_continuous ha hu hp z
  have hL : Continuous (fun f : domain α S => FrameExistence.length (columnAt hp z f)) := by
    unfold FrameExistence.length dot
    exact ((hD.fst.mul hD.fst).add (hD.snd.mul hD.snd)).sqrt
  have hsub : Icc 0 S ⊆ Icc 0 (T b) := Icc_subset_Icc_right hs'.le
  exact ⟨(hL.continuousAt.tendsto.comp hg').congr
    (fun n => columnAt_frame ha hu hp hs'.le z (g' n) (h n) (y n)
      (fun r hr => h₀ n r (hsub hr)) (fun r hr => hM n r (hsub hr))),
    FrameExistence.length_pos (columnAt_ne hp z f')⟩

def ratio (b : ℝ) (g : ℝ → ℝ) (t : ℝ) :=
  Real.log (Real.log (g t)) / clockLog (T b-t)

def StretchOrders (b : ℝ) (g : ℝ → ℝ) : Prop :=
  Tendsto g (𝓝[<] (T b)) atTop ∧
  liminf (ratio b g) (𝓝[<] (T b)) = 12/25 ∧ limsup (ratio b g) (𝓝[<] (T b)) = 3/5

theorem remaining_map (T : ℝ) : map (fun t => T-t) (𝓝[<] T) = 𝓝[>] (0:ℝ) := by
  have h : map (Neg.neg : ℝ → ℝ) (𝓝[<] T) = 𝓝[>] (-T) := Filter.neg_nhdsLT
  rw [show (fun t => T - t) = (T + ·) ∘ Neg.neg by funext t; simp [sub_eq_add_neg],
    ← map_map,h,map_add_left_nhdsGT,add_neg_cancel]

theorem LengthWindows.physical {g : ℝ → ℝ} (h : LengthWindows b c C g)
    (hb : 0 < b) (hc : 0 < c) (hC : 0 < C) (hp : ∀ t ∈ Ico 0 (T b), 0 < g t) :
    StretchOrders b g := by
  have ht : Tendsto (fun t => T b-t) (𝓝[<] (T b)) (𝓝[>] (0:ℝ)) := (remaining_map _).le
  have he : ratio b g = stretchRatio b g ∘ (fun t => T b-t) := by
    funext t
    simp only [ratio,Function.comp_apply,stretchRatio,sub_sub_cancel]
  refine ⟨?_,?_,?_⟩
  · refine (Real.tendsto_exp_atTop.comp ((h.grows hb hc).comp ht)).congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (T_pos b)] with t ht
    simp only [Function.comp_apply,sub_sub_cancel,Real.exp_log (hp t ⟨ht.1.le,ht.2⟩)]
  · rw [he,liminf_comp,remaining_map]
    exact h.liminf hb hc hC
  · rw [he,limsup_comp,remaining_map]
    exact h.limsup hb hc hC

theorem active_stretch (ha : 1 < α) (hu : α ≤ 2)
    (hb : 42 ≤ b) (hc : 0 < c) (hC : 0 < C) (hτ : 0 < τ)
    {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity}
    {Y : ℕ → ℕ → Stage b} {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) (h : ∀ n, Steps b K κ (N n) (Y n))
    (hm : ∀ n, ∀ i ≤ N n, (Y n i).admissible c C τ i)
    (hh : ∀ n, HalfSteps b (N n) (Y n))
    (hg : Tendsto g atTop (𝓝 f)) (hs : ∀ n, Solves α (g n).val (T b) (θ n) (u n))
    (h₀ : ∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0)
    (hM : ∀ n r, r ∈ Icc 0 (T b) → (Y n (N n)).M r = fderiv ℝ (u n r) 0)
    (hf : Maximal α (center f.val) χ v) (hl : lifetime α (center f.val) = ENNReal.ofReal (T b)) :
    StretchOrders b (length v (Shear.regular_of_lifetime hf hl)) := by
  have hcol := length_tendsto (y := fun n => Y n (N n)) ha hu (Shear.remove_mean hf hl)
    hg hs h₀ hM (Shear.regular_of_lifetime hf hl)
  have hw := stretch_windows hb hc hC hτ hN h hm hh
    (fun t ht => (hcol t ht).1) (fun t ht => (hcol t ht).2)
  exact hw.physical (by linarith) (by positivity) (by positivity) (fun t ht => (hcol t ht).2)

theorem recovered_stretch (hα : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] {E : ℕ → Type}
      {init : ∀ n, (X n → Wave) → E n → Prop}
      {step : ∀ n, ℕ → (X n → Stage b) → (X n → Wave) → E n → Prop}
      {N : ℕ → ℕ} {o : ∀ n, ℕ → Output (X n) (E n) b} {x : ∀ n, X n}
      {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity} {f : Smooth} {χ : Path} {v : Velocity},
      laws d α b c C τ c₀ → Tendsto N atTop atTop →
      (∀ n, chain (init n) (step n) d α c C τ c₀ (N n) (o n)) →
      (∀ n, Solves α (g n).val (T b) (θ n) (u n)) →
      Tendsto g atTop (𝓝 f) →
      (∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0) →
      (∀ n r, r ∈ Icc 0 (T b) → ((o n (N n)).y (x n)).M r = fderiv ℝ (u n r) 0) →
      ∀ (hm : Maximal α (center f.val) χ v) (hl : lifetime α (center f.val) = ENNReal.ofReal (T b)),
        StretchOrders b (length v (Shear.regular_of_lifetime hm hl)) := by
  have ha := zero_lt_one.trans hα
  have hτ₁ : τ ≤ 1 := hτ'.trans ((min_le_left _ _).trans (by norm_num))
  obtain ⟨K,κ,_,_,hsteps⟩ := steps hd hc hC ha hu hτ hτ' hc₀ hc₀'
  filter_upwards [hsteps,eventually_ge_atTop 42]
    with b hs hb X inst E init step N o x g θ u f χ v hlaws hN ho h hg h₀ hM hm hl
  let Y := fun n i => (o n i).y (x n)
  exact active_stretch (Y := Y) hα hu.le hb hc (zero_lt_one.trans_le hC) hτ hN
    (fun n => hs (ho n) (x n)) (fun n i hi => ((ho n).2.1 i hi).2 (x n))
    (fun n => half_steps hd hτ.le hτ₁ hc₀ hlaws (ho n) (x n)) hg h h₀ hM hm hl

end GsqgSingular.Causal.Observed.Turn
