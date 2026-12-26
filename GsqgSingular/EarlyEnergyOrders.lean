/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyFamily
public import GsqgSingular.EarlyEnergyJoining

@[expose] public section

/-!
# One assignment at every available order

At a given size only finitely many orders of bounds on the data may
be available. The characteristic solution is selected at the lowest
required order and upgraded without changing any of its values.
The threshold sequence can include any prescribed delays.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff Topology
namespace GsqgSingular.EarlyEnergy

variable {C₀ c₁ : ℝ}

/-- At a fixed higher order, the two prepared fields are constructed
again from the same physical inputs and coincide definitionally with
the original fields. -/
theorem prepared_upgrade (a : Parameters) (i : ℕ) (D V : ℝ) (hC₀ : 1 ≤ C₀)
    (hc : a.c ≤ c₁) (hB : 2003+4*a.C ≤ a.B) (hV : 3 ≤ a.V) :
    ∀ᶠ l : ℝ in atTop, ∀ {X : Type*} [TopologicalSpace X],
    ∀ j : ℕ, ∀ d : FrameData (a.tune j) a.H a.lo a.hi l,
      ∀ A : ℝ → PreparedOld.Input a.α C₀ l, ContinuousOn A (Icc 0 d.S) →
      ∀ θ : X → Path, PreparedYoung.Source c₁ l d.T θ →
      ∀ (x : X) (Wb : Path) (g : Field) (W : Path),
      let p := (a.adjust D V).tune i
      let s := d.packet A (θ x) Wb
      s.Slow p l d.S → Stream.Joining p l d.S Wb g →
      s.Solution (a.tune j) l d.S g W →
      (d.reindex i D V).Prepared A (θ x) ∧
      s.Solution p l d.S g W ∧ s.EarlyBounds p l d.S W i := by
  let p := (a.adjust D V).tune i
  filter_upwards [FrameData.preparation_uniform (p := p) (hi := a.hi)
    a.strain a.positive hC₀ hc hB (hV.trans (le_max_left _ _)), upgrade a i D V]
    with l h hu
  intro X _ j d A hA θ hθ x Wb g W p' s hb hg hw
  let e := d.reindex i D V
  have hd := h e A hA θ hθ x
  exact ⟨hd,hu e Wb (Old.field p a.H A e.lam) (Young.field p l (θ x)) g W j
    (hd.physical hb hg) hw⟩

/-- The order sequence is independent of the trial, clock, solution,
and time slice. -/
theorem order_thresholds {B : ℕ → ℝ → Prop} (h : ∀ i, ∀ᶠ l : ℝ in atTop, B i l)
    (r : ℕ → ℝ) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ i, r i ≤ u i) ∧ ∀ i l, u i ≤ l → B i l := by
  choose b hb using fun i => eventually_atTop.mp (h i)
  let f (i : ℕ) := |max (b i) (r i)|
  let u (i : ℕ) := ∑ k ∈ Finset.range (i+1), f k
  have hu (i : ℕ) : max (b i) (r i) ≤ u i :=
    (le_abs_self _).trans (Finset.single_le_sum (f := f) (fun _ _ => abs_nonneg _)
      (Finset.mem_range.mpr (Nat.lt_succ_self i)))
  refine ⟨u,?_,fun i => (le_max_right _ _).trans (hu i), fun i l hi =>
    hb i l ((le_max_left _ _).trans ((hu i).trans hi))⟩
  intro i j hij
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.succ_le_succ hij))
    (fun _ _ _ => abs_nonneg _)

theorem all_orders (a : Parameters) (j : ℕ) (D V r : ℕ → ℝ)
    (hC₀ : 1 ≤ C₀) (hc : a.c ≤ c₁) (hB : 2003+4*a.C ≤ a.B) (hV : 3 ≤ a.V) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ i, r i ≤ u i) ∧
    ∀ᶠ l : ℝ in atTop, ∀ {X : Type*} [TopologicalSpace X] [FirstCountableTopology X],
      ∀ {T P : ℝ} (b : Family (a.tune j) a.H a.lo a.hi l T P X),
      ∀ A : X → ℝ → PreparedOld.Input a.α C₀ l,
      Continuous (fun z : X × Icc 0 T => A z.1 z.2) →
      ∀ θ : X → Path, PreparedYoung.Source c₁ l T θ →
      ∀ (Wb : X → Path) (g : X → Field), b.Normalized Wb →
      Continuous (fun z : X × Point => g z.1 z.2) →
      (∀ x, ((b.frame x).packet (A x) (θ x) (Wb x)).Slow (a.tune j) l (b.S x)) →
      (∀ x, Stream.Joining (a.tune j) l (b.S x) (Wb x) (g x)) →
      ∃ W : X → Path, b.Normalized W ∧ EarlyProfile.LocallyUniform b.S W ∧
      ∀ x, let d := b.frame x
           let s := d.packet (A x) (θ x) (Wb x)
           d.Prepared (A x) (θ x) ∧
           s.Solution (a.tune j) l d.S (g x) (W x) ∧
           s.EarlyBounds (a.tune j) l d.S (W x) j ∧
           ∀ i, u i ≤ l →
             let p := (a.adjust (D i) (V i)).tune i
             s.Slow p l d.S → Stream.Joining p l d.S (Wb x) (g x) →
             (d.reindex i (D i) (V i)).Prepared (A x) (θ x) ∧
             s.Solution p l d.S (g x) (W x) ∧ s.EarlyBounds p l d.S (W x) i := by
  obtain ⟨u,hmono,hr,hu⟩ := order_thresholds (fun i =>
    prepared_upgrade a i (D i) (V i) hC₀ hc hB hV) r
  refine ⟨u,hmono,hr,?_⟩
  filter_upwards [assignment a j hC₀ hc hB hV] with l h
  intro X _ _ T P b A hA θ hθ Wb g hWb hg hb hj
  obtain ⟨W,hw,hdata⟩ := h b A hA θ hθ Wb g hWb hg hb hj
  refine ⟨W,hw,EarlyProfile.locallyUniform_of_continuous hw,?_⟩
  intro x
  obtain ⟨hp,hsol,hest⟩ := hdata x
  refine ⟨hp,hsol,hest,?_⟩
  intro i hi
  exact fun h₁ h₂ => hu i l hi j (b.frame x) (A x) (b.physical_cont hA x)
    θ hθ x (Wb x) (g x) (W x) h₁ h₂ hsol

end GsqgSingular.EarlyEnergy
