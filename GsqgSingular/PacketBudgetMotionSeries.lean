/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotionOrders
public import GsqgSingular.PacketBudgetUniformSeries

@[expose] public section

/-!
# One cascade and summable errors for every fixed derivative order

The carrier and motion on every layer are selected before the order
is requested. Each positive jet order and pair of time weights may
require discarding a finite prefix. The remaining choice of physical
errors works simultaneously for all real powers of the next Q and
all choices of the initial segments.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Set
open LateIteration (Tracked)
open LateGraph (Motion)
open Propagator (StripProfile signedProfile)
set_option synthInstance.maxHeartbeats 190000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000

variable {α H C c : ℝ} {p : ℕ}

theorem physical_series (ha : 1 < α) (hu : α < 2) (hp : 1 ≤ p)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : c ∈ Ioc (0:ℝ) 1) :
    let E := 2 * exponent α + 3
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (s : Band.Scales (α-1) R ε)
      (δ V c₀ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < δ ∧ 0 < V ∧ 0 < c₀ ∧ (∀ k, ∀ z ∈ Carrier.pairs p, 0 ≤ D k z) ∧
      ∃ (b : ℝ) (ω : ℕ → ℝ) (f : ℕ → ℝ → ℂ) (Z : ℕ → Carrier.Coeff)
        (A : ∀ i : ℕ, Motion (nextScale (Scales.L b i)) E),
        0 < b ∧ (∀ i : ℕ,
          let l := Scales.L b i
          ω i ∈ Icc δ R ∧
          Carrier.WaveAt α ε R R 1 (nextScale l) V c₀ φ w.bump p D C₂ C₁ CQ (ω i) (f i) (Z i) ∧
          (A i).f = ω i ∧ (A i).c₀ = c ∧
          (∃ x y, (submotion (A i) α x).s = (A i).s ∧
            (submotion (A i) α x).s < (submotion (A i) α y).s)) ∧
        ∀ (m : ℕ) (hm : 0 < m),
          ∃ (Q : ℝ) (hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q),
          ∀ n j : ℕ, ∃ N : ℕ,
            let M := fun i => submotion (A (i+N)) α
            ∃ U : ∀ i : ℕ, ∀ x, LayerWork ((M i x).clock α n j) (Scales.L b (i+N)) H C ε m,
              (∀ i, Tracked (Icc (A (i+N)).s 0) (U i) ∧
                ∃ hZ : ∀ a k, Carrier.Regular ε (Z (i+N) a k),
                  ∀ x, IsResidual w hm hQ H C p hZ (M i x) n j (U i x)) ∧
              ∀ σ : ℝ, ∃ g : ℕ → ℝ, Summable g ∧ (∀ i, 0 ≤ g i) ∧
                ∀ i x, q (Scales.L b (i+N)) ^ σ *
                  ((M i x).clock α n j).Y (LateGraph.observation w s m) (U i x) ≤ g i := by
  intro E
  obtain ⟨R,ε,φ,w,s,δ,V,c₀,D,C₂,C₁,CQ,hδ,hV,hc₀,hD,b,ω,f,Z,A,hb,hw,htest⟩ :=
    physical_orders ha hu hp hH hC hc
  let B : Ici b := ⟨b,le_rfl⟩
  refine ⟨R,ε,φ,w,s,δ,V,c₀,D,C₂,C₁,CQ,hδ,hV,hc₀,hD,b,ω B,f B,Z B,A B,hb,hw B,?_⟩
  intro m hm
  obtain ⟨Q,hQ,ht⟩ := htest m hm
  refine ⟨Q,hQ,?_⟩
  intro n j
  obtain ⟨_,_,N,h⟩ := ht n 0 1 zero_lt_one
  choose hZ hU using fun i : ℕ => h B (i+N) (.inr (Nat.le_add_left N i))
  choose U hu using fun i => (hU i j).exists
  refine ⟨N,U,fun i => ⟨(hu i).1,hZ i,fun x => ((hu i).2 x).1⟩,?_⟩
  intro σ
  obtain ⟨_,_,J,h'⟩ := ht n (-σ-1) 1 zero_lt_one
  obtain ⟨g,hg,hg₀,hg₁⟩ := series_majorant hb N J σ
  refine ⟨g,hg,hg₀,?_⟩
  intro i x
  refine hg₁ i _ ?_ ?_
  · simpa only [Real.rpow_zero,one_mul] using ((hu i).2 x).2
  intro hi
  obtain ⟨_,hV⟩ := h' B (i+N) (.inr hi)
  obtain ⟨V,hV,_⟩ := hV j
  have he : U i x = V x := residual_unique ((hu i).2 x).1.2.2 (hV.2 x).1.2.2
  rw [he]
  simpa only [one_mul] using (hV.2 x).2
end GsqgSingular.PacketBudget
