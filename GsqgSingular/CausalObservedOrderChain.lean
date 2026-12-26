/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.CausalObservedOrder
public import GsqgSingular.CausalObservedTerminal

@[expose] public section

/-!
# Physical orders from finite chains

This route only requires recovery of the derivative at one point. It
does not require local plateau or area information once the matrix has
been recovered.
-/

noncomputable section
open Set Filter
open scoped Topology
namespace GsqgSingular.Causal.Observed.Shear

open MovingFrame Scales FrameChain LayerScale SmoothStability

variable {α b c C D a τ B c₀ : ℝ} {d : WaveBounds}
  {Y : ℕ → ℕ → Stage b} {N : ℕ → ℕ} {f : Smooth} {g : ℕ → Smooth}
  {θ : ℕ → Path} {u : ℕ → Velocity} {χ : Path} {v : Velocity}

theorem physical (hb : 40 ≤ b)
    (hα : 1 < α) (hu : α < 2) (hc : 0 < c) (hC : 0 < C) (hτ : 0 < τ)
    (ha : 0 < a) (hD : 0 < D) (hN : Tendsto N atTop atTop)
    (hG : ∀ n, Growth b c B (N n) (lengths (Y n)))
    (hm : ∀ n, ∀ i ≤ N n, (Y n i).admissible c C τ i)
    (hi : ∀ n, ∀ t ∈ Icc 0 (T b), Increments b α a D (N n) (Y n) t)
    (h : ∀ n, Solves α (g n).val (T b) (θ n) (u n))
    (hg : Tendsto g atTop (𝓝 f))
    (hM : ∀ n r, r ∈ Icc 0 (T b) → (Y n (N n)).M r = fderiv ℝ (u n r) 0)
    (hf : Maximal α (center f.val) χ v) (hl : lifetime α (center f.val) = ENNReal.ofReal (T b)) :
    StripLimit.Orders α (T b) χ ∧ StripLimit.PhysicalOrders (T b) v := by
  have hs (S) (hp : 0 < S) (ht : S < T b) :=
    hf.solves S hp (((ENNReal.ofReal_lt_ofReal_iff (T_pos b)).mpr ht).trans_eq hl.symm)
  have hobs : StripLimit.Orders α (T b) χ := by
    apply order_of_limit (Z := StripLimit.observation α (T b) χ) hb
      (zero_lt_one.trans hα) hc hC hτ ha hD hN hG hm hi
    intro s hs'
    let t := T b-s
    have ht : t ∈ Ico 0 (T b) := ⟨sub_nonneg.mpr hs'.2,sub_lt_self _ hs'.1⟩
    obtain ⟨S,htS,hS⟩ := exists_between ht.2
    have hsol := hs S (ht.1.trans_lt htS) hS
    have ht' : t ∈ Icc 0 S := ⟨ht.1,htS.le⟩
    have hv : Continuous (v t) := (hsol.velocitySmooth.continuousOn.comp_continuous
      (continuous_const.prodMk continuous_id) (fun _ => ⟨ht',trivial⟩))
    have heq : StripLimit.observation α (T b) χ s = curl (fderiv ℝ (v t) 0) :=
      GsqgSingular.Terminal.Z_eq_rotation hα hu.le (Lifetime.slice hsol ht') hv (hsol.law _ ht')
    rw [heq]
    refine (continuous_curl.continuousAt.tendsto.comp (gradient_tendsto hα hu.le h hg
      (remove_mean hf hl) t ht)).congr fun n => ?_
    exact congrArg curl (hM n t ⟨ht.1,ht.2.le⟩).symm
  exact ⟨hobs,hobs.physical hα hu.le (T_pos b) hs⟩

theorem recovered_orders (hα : 1 < α) (hu : α < 2)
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
      (∀ n r, r ∈ Icc 0 (T b) → ((o n (N n)).y (x n)).M r = fderiv ℝ (u n r) 0) →
      Maximal α (center f.val) χ v → lifetime α (center f.val) = ENNReal.ofReal (T b) →
        StripLimit.Orders α (T b) χ ∧ StripLimit.PhysicalOrders (T b) v := by
  have ha := zero_lt_one.trans hα
  filter_upwards [increments hd hc hC ha hu hτ hτ' hc₀ hc₀',eventually_ge_atTop 40]
    with b hinc hb X inst E init step N o x g θ u f χ v hlaws hN ho h hg hM hm hl
  let Y := fun n i => (o n i).y (x n)
  exact physical (Y := Y) hb hα hu hc (zero_lt_one.trans_le hC) hτ
    (half_pos (half_pos hd.1)) (bound_pos hd) hN (fun n => (ho n).growth_at hlaws (x n))
    (fun n i hi => ((ho n).2.1 i hi).2 (x n)) (fun n => hinc (ho n) (x n)) h hg hM hm hl

end GsqgSingular.Causal.Observed.Shear
