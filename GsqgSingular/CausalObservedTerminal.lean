/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedActiveShear

@[expose] public section

/-!
# Terminal direction theorem for finite recovered chains

The finite parameters, auxiliary spaces and number of strips may all
vary with the approximation index. The estimates become uniform before
the approximations are chosen. The final direction is computed from
the centered solution itself.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Shear

open MovingFrame Scales FrameChain TorusFlow SmoothStability

variable {α b c C τ c₀ : ℝ} {d : WaveBounds} {χ : Path} {v : Velocity} {f : Smooth}

def direction (v : Velocity) (h : ∀ S, 0 < S → S < T b → Regular S v) (t : ℝ) : Point :=
  if ht : t ∈ Ico 0 (T b) then
    let S := (t + T b)/2
    have hs : t < S := by unfold S; linarith [ht.2]
    have hp := ht.1.trans_lt hs
    have hs' : S < T b := by unfold S; linarith [ht.2]
    let hv := h S hp hs'
    FrameExistence.axis (fderiv ℝ (flow hv (TorusFlow.start hv) ⟨t,ht.1,hs.le⟩) 0 (1,0))
  else 0

theorem active_eq_direction (hα : 1 < α) (hu : α ≤ 2)
    (hf : ∀ S, 0 < S → S < T b → Solves α f.val S χ v)
    (hv : ∀ S, 0 < S → S < T b → Regular S v) :
    Turn.activeDirection f (b := b) (α := α) (fun S hp ht => ⟨χ,v,hf S hp ht⟩) =
      direction (b := b) v hv := by
  funext t
  by_cases ht : t ∈ Ico 0 (T b)
  · let S := (t+T b)/2
    have hs : t < S := by unfold S; linarith [ht.2]
    have hp := ht.1.trans_lt hs
    have hs' : S < T b := by unfold S; linarith [ht.2]
    simp only [Turn.activeDirection,direction,dite_eq_left ht]
    exact Turn.axisAt_eq hα hu hp ⟨t,ht.1,hs.le⟩ ⟨f,χ,v,hf S hp hs'⟩ (hf S hp hs')
  simp only [Turn.activeDirection,direction,dite_eq_right ht]

theorem regular_of_lifetime (hm : Maximal α (center f.val) χ v)
    (hl : lifetime α (center f.val) = ENNReal.ofReal (T b)) :
    ∀ S, 0 < S → S < T b → Regular S v :=
  fun S hp ht => of_solves (hm.solves S hp
    (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr ht).trans_eq hl.symm))

theorem remove_mean (hm : Maximal α (center f.val) χ v)
    (hl : lifetime α (center f.val) = ENNReal.ofReal (T b)) :
    ∀ S, 0 < S → S < T b → Solves α f.val S (fun t x => χ t x - -mean f.val) v := by
  intro S hp ht
  have h := Shift.solves_sub_const (hm.solves S hp
    (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr ht).trans_eq hl.symm)) (-mean f.val)
  rw [show (fun x => center f.val x - -mean f.val) = f.val by funext x; simp [center]] at h
  exact h

theorem recovered (hα : 1 < α) (hu : α < 2)
    (hd : d.good) (hc : 0 < c) (hC : 1 ≤ C)
    (hτ : 0 < τ) (hτ' : τ ≤ Stretch.window d.hi)
    (hc₀ : 0 < c₀) (hc₀' : c₀ ≤ 1) :
    ∀ᶠ b : ℝ in atTop, ∀ {X : ℕ → Type} [∀ n, TopologicalSpace (X n)] {E : ℕ → Type}
      {init : ∀ n, (X n → Wave) → E n → Prop}
      {step : ∀ n, ℕ → (X n → Stage b) → (X n → Wave) → E n → Prop}
      {N : ℕ → ℕ} {o : ∀ n, ℕ → Output (X n) (E n) b} {x : ∀ n, X n}
      {g : ℕ → Smooth} {θ : ℕ → Path} {u : ℕ → Velocity} {f : Smooth} {χ : Path} {v : Velocity},
      Tendsto N atTop atTop →
      (∀ n, chain (init n) (step n) d α c C τ c₀ (N n) (o n)) →
      (∀ n, Solves α (g n).val (T b) (θ n) (u n)) →
      Tendsto g atTop (𝓝 f) →
      (∀ n r, r ∈ Icc 0 (T b) → u n r 0 = 0) →
      (∀ n r, r ∈ Icc 0 (T b) → ((o n (N n)).y (x n)).M r = fderiv ℝ (u n r) 0) →
      ∀ (hm : Maximal α (center f.val) χ v) (hl : lifetime α (center f.val) = ENNReal.ofReal (T b)),
        Terminal b (direction v (regular_of_lifetime hm hl)) v := by
  have ha := zero_lt_one.trans hα
  obtain ⟨K,κ,hK,hk,hsteps⟩ := Turn.steps hd hc hC ha hu hτ hτ' hc₀ hc₀'
  filter_upwards [hsteps,increments hd hc hC ha hu hτ hτ' hc₀ hc₀',eventually_ge_atTop 8]
    with b hsteps hinc hb X inst E init step N o x g θ u f χ v hN ho h hg h₀ hM hm hl
  let Y := fun n i => (o n i).y (x n)
  have hr := remove_mean hm hl
  rw [← active_eq_direction hα hu.le hr (regular_of_lifetime hm hl)]
  exact actual (Y := Y) hα hu hb (bound_pos hd) hK hk (half_pos (half_pos hd.1))
    (zero_lt_one.trans_le hC) hN (fun n i hi => ((ho n).2.1 i hi).2 (x n))
    (fun n => hinc (ho n) (x n)) (fun n => hsteps (ho n) (x n)) h hg h₀ hM hr

end GsqgSingular.Causal.Observed.Shear
