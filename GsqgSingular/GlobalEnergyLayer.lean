/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyProtected
public import GsqgSingular.GlobalEnergyGlue

@[expose] public section

/-!
# One-layer recovery in the original unforced equation

The exterior fields of indices below j are older layers. F j is the
sum of all younger fields, with zero allowed for the last layer. The
characteristics of the actual solution transport every initial field.
The constant in the theorem is chosen before any truncation or scales.
The hypotheses still require a comparison field with a small residual
and the stated support separation throughout the interval.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy
open Scales UniformDecay

variable {α : ℝ}

theorem layer_recovery (hα : 1 < α) (hu : α < 2) :
    ∃ C : ℝ, 0 < C ∧
    ∀ {S z b c β m : ℝ} {j : ℕ} {F : ℕ → Field} {a : ℕ → ℝ}
      {f g : Field} {θ : Path} {u : Velocity} {G r : Path}
      {d : ℝ → ℕ → ℝ} {L : ℝ → ℝ} {O : ℝ → Cut.Rotation} {U : ℝ → ℕ → Set Point}
      (h : Solves α f S θ u),
      let I := Finset.range (j+1)
      let q := TorusFlow.passive (TorusFlow.of_solves h) g
      let A := fun t k => TorusFlow.passive (TorusFlow.of_solves h) (F k) t
      let δ := fun t => d t j
      SmoothPeriodic g → (∀ k ∈ I, SmoothPeriodic (F k)) →
      (∀ x, f x = ((∑ k ∈ I, F k x) + a j * g x) - z) →
      0 ≤ a j → C ≤ c → 40 ≤ b → prefactor α Cut.shape c ≤ b →
      0 ≤ β → β+5 ≤ m → S ≤ T b →
      FiniteTime.ClassicalPath S G (time S G) →
      ContinuousOn δ (Icc 0 S) → (∀ t ∈ Icc 0 S, ∀ k ≤ j, 0 < d t k) →
      (∀ t ∈ Icc 0 S, δ t ≤ 1) →
      (∀ t ∈ Ioo 0 S, FinReg 6 (r t)) →
      (∀ t ∈ Ioo 0 S, 0 < L t) →
      (∀ t ∈ Ioo 0 S, ∀ y, PV.radius (O t y) = PV.radius y) →
      (∀ t ∈ Ioo 0 S, ∀ k < j, δ t ≤ d t k / 4) →
      (∀ t ∈ Ioo 0 S, ∀ k ≤ j, factor α (a k) (d t k) ≤ 4 * H b k) →
      (∀ k < j, ∀ x, |F k x| ≤ a k) → (∀ x, |F j x| ≤ 2 * a j) →
      (∀ t ∈ Ioo 0 S, ∀ k < j, EqOn (A t k) (fun _ => a k) (U t k)) →
      (∀ t ∈ Ioo 0 S, ∀ k < j, ∀ x ∈ tsupport (q t) ∪ tsupport (G t),
        ∀ y ∉ U t k, d t k / 10 ≤ PV.radius (y-x)) →
      (∀ t ∈ Ioo 0 S, IsOpen (U t j)) →
      (∀ t ∈ Ioo 0 S, EqOn (q t) (G t) (U t j)) →
      (∀ t ∈ Ioo 0 S, ∀ x ∉ U t j, ∀ y ∈ tsupport (A t j),
        δ t / 4 ≤ PV.radius (y-x)) →
      (∀ t ∈ Icc 0 S, SupBound (δ t) 7 (G t) (Q b j ^ β)) →
      (∀ t ∈ Ioo 0 S, ∀ x, time S G t x + fderiv ℝ (G t) x
        ((u t - a j • PV.Convolution.squareVelocity α (L t) (O t) (q t) +
          a j • PV.Convolution.squareVelocity α (L t) (O t) (G t)) x) = r t x) →
      (∀ t ∈ Ioo 0 S, ∃ s, HasDerivAt δ s t ∧ |s / δ t| ≤ c * H b j) →
      size (δ 0) (g - G 0) ≤ Real.exp (-40 * Q b j ^ m) →
      (∀ t ∈ Icc 0 S, size (δ t) (r t) ≤ Real.exp (-40 * Q b j ^ m)) →
      ∀ t ∈ Icc 0 S,
        size (δ t) (q t - G t) ≤ Real.exp (-20 * Q b j ^ m) ∧
        (∀ w : Word, w.length ≤ 4 → ∀ x, |jet (δ t) w (q t) x| < Q b j ^ (β+3) / 2) ∧
        (∀ B : Cut.Rotation, (∀ y, PV.radius (B y) = PV.radius y) →
          ∀ x : Point, ∀ W : Field, ContDiff ℝ (4:ℕ) W →
          ∀ w : Word, w.length ≤ 4 →
            |jet 1 w (frame (δ t) B (G t) - W) x| ≤ Real.exp (-100 * Q b j ^ m) →
            |jet 1 w (frame (δ t) B (q t) - W) x| ≤ Real.exp (-19 * Q b j ^ m)) ∧
        (∀ i : ℕ, j = i+1 → ∀ B : Cut.Rotation, (∀ y, PV.radius (B y) = PV.radius y) →
          ∀ W : Field, ContDiff ℝ (4:ℕ) W →
          (∀ x ∈ box (testRadius α b i), |frame (δ t) B (G t) x - W x| ≤
            Real.exp (-100 * Q b j ^ m)) →
          √(∫ x in box (testRadius α b i), (frame (δ t) B (q t) x - W x)^2) <
            Real.exp (-(Q b j ^ m)) / 2) := by
  obtain ⟨C,hC,hp⟩ := passive_recovery (ι := ℕ) hα hu
  refine ⟨128*C,by positivity,?_⟩
  intro S z b c β m j F a f g θ u G r d L O U h I q A δ hreg hF hdata ha hc hb hs hβ hm
    hdur hG hd hδ h₁ hr hL hO hsep hν hA hy hplat hdist hU he hys hbnd hres hg hinit hrsmall t ht
  have hc' : 0 ≤ c := le_trans (by positivity) hc
  have hδ' (v) (hv : v ∈ Icc 0 S) : 0 < δ v := hδ v hv j le_rfl
  have hj : j ∈ I := Finset.mem_range.mpr (Nat.lt_succ_self j)
  have hi (s : ℝ) (hh : s ∈ Ioo 0 S) :=
    exterior_inputs (q := q s) (G := G s) (A := A s) (U := U s) hu.le hb hC.le hc
      (hδ s (Ioo_subset_Icc_self hh)) (hsep s hh) (hν s hh) hA hy (hplat s hh)
      (hdist s hh) (hU s hh) (he s hh)
      ((TorusFlow.passive_regular (TorusFlow.of_solves h) h.velocitySmooth
        (hF j hj)).slice (Ioo_subset_Icc_self hh)).1.continuous (hys s hh)
  obtain ⟨hsize,hjets,_⟩ := hp (I := I) (F := F) (d := δ) (O := O) (L := L)
    (ρ := fun s => exteriorRadius j (d s)) (μ := fun _ k => 64 * H b k)
    h hreg hF hdata ha hc' hb hs hβ hm hdur hG hd hδ' h₁ hr hL hO
    (fun s hh => (hi s hh).1) (fun s hh => (hi s hh).2.1)
    (fun s hh => (hi s hh).2.2.1) (fun s hh => (hi s hh).2.2.2.1)
    (fun s hh => (hi s hh).2.2.2.2) hbnd hres (fun s hh => hν s hh j le_rfl)
    hg hinit hrsmall t ht
  have hq := TorusFlow.passive_regular (TorusFlow.of_solves h) h.velocitySmooth hreg
  have hGt := (hG.1 _ ht).mono (by decide : 6 ≤ 7)
  have hm' : 2 ≤ m := by linarith
  refine ⟨hsize,hjets,?_,?_⟩
  · intro B hB x W hW w hw hglue
    exact glued_error (hq.slice ht) hGt hW (hδ' t ht) (h₁ t ht)
      (large_budget hb hm' j) hsize hB hw hglue
  · intro i hi' B hB W hW hglue
    rw [hi'] at hsize hglue ⊢
    exact glued_integrated hα hu hb hm' i (hq.slice ht) hGt hW (hδ' t ht) (h₁ t ht)
      hB hsize hglue

end GsqgSingular.GlobalEnergy
