/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetWaveTests
public import GsqgSingular.ScalesLimit

@[expose] public section

/-!
# Selecting the same carrier at every fixed jet order

The domain of the choice is exactly the tail on which solutions exist.
The degree p is prescribed before selecting the sequence. Each fixed
jet order has a further tail, with the same functions on its overlap.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open StripTimes Filter Set
open PV.Convolution (taper)
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000

variable {α ε R H C c : ℝ} {φ : ℝ → ℝ} {p : ℕ}

theorem uniform_tail {b₀ : ℝ} (hb₀ : 0 < b₀) {P : ℝ → Prop} (h : ∀ᶠ l in atTop, P l) :
    ∃ B ≥ b₀, ∃ N : ℕ, ∀ (b : Ici b₀) (i : ℕ), B ≤ b.val ∨ N ≤ i → P (Scales.L b.val i) := by
  obtain ⟨A,hA⟩ := eventually_atTop.mp h
  obtain ⟨B,hB⟩ := eventually_atTop.mp (Scales.eventually_all_L h)
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((Scales.tendsto_L hb₀).eventually_ge_atTop A)
  refine ⟨max B b₀,le_max_right _ _,N,?_⟩
  intro b i hi
  rcases hi with hbig | htail
  · exact hB b.val ((le_max_left _ _).trans hbig) i
  · refine hA _ ((hN i htail).trans ?_)
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left b.property (by positivity))

theorem band_family (s : Band.Scales (α-1) R ε) (hφ : Band.Bump ε φ)
    (hp : 1 ≤ p) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : 0 < c) :
    let E := 2 * exponent α + 3
    ∃ (δ V c₀ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < δ ∧ 0 < V ∧ 0 < c₀ ∧ (∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) ∧
      ∀ᶠ l : ℝ in atTop, ∃ (ω : ℝ) (f : ℝ → ℂ) (Z : Carrier.Coeff),
        ω ∈ Icc δ R ∧
        Carrier.WaveAt α ε R R 1 (nextScale l) V c₀ φ hφ p D C₂ C₁ CQ ω f Z ∧
        EveryClock l α ε H C E c ω 1 p φ Z ∧ ClockWitness l α ε H C c ω 1 p φ Z := by
  intro E
  have ha : 0 < α := by linarith only [s.exponent.1]
  have hu : α < 2 := by linarith only [s.exponent.2]
  have hE : 0 < E := by unfold E; linarith only [exponent_large ha hu]
  let := hφ.probability
  obtain ⟨hδ,hd,V,c₀,D,C₂,C₁,CQ,hV,hc₀,hD,hw⟩ :=
    carrier_moving s hφ hp (by decide : 0 < 1) hH hC hc hE
  have ht := TimeChange.Triangular.clock_exists ha hu
    (le_refl (exponent α)) hδ hd hc
  refine ⟨_,V,c₀,D,C₂,C₁,CQ,hδ,hV,hc₀,hD,?_⟩
  filter_upwards [hw,ht,tendsto_next.eventually_ge_atTop 1] with l h hh hL
  obtain ⟨ω,f,Z,hω,hsol,he⟩ := h
  obtain ⟨a,ha',hjoin,huniq,hsmall,hlate⟩ := hh ω hω
  exact ⟨ω,f,Z,hω,hsol,he,a,ha',hjoin,huniq,hsmall,hlate,
    he.realize hc (hδ.trans_le hω.1) hL hlate⟩

universe u

theorem fixed_carriers (s : Band.Scales (α-1) R ε) (hφ : Band.Bump ε φ)
    (hp : 1 ≤ p) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : 0 < c) :
    let E := 2 * exponent α + 3
    ∃ (δ V c₀ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < δ ∧ 0 < V ∧ 0 < c₀ ∧ (∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) ∧
      ∃ (b₀ : ℝ) (ω : Ici b₀ → ℕ → ℝ) (f : Ici b₀ → ℕ → ℝ → ℂ)
        (Z : Ici b₀ → ℕ → Carrier.Coeff),
        0 < b₀ ∧ (∀ (b : Ici b₀) (i : ℕ),
          let l := Scales.L b.val i
          ω b i ∈ Icc δ R ∧
          Carrier.WaveAt α ε R R 1 (nextScale l) V c₀ φ hφ p D C₂ C₁ CQ (ω b i) (f b i) (Z b i) ∧
          EveryClock l α ε H C E c (ω b i) 1 p φ (Z b i) ∧
          ClockWitness l α ε H C c (ω b i) 1 p φ (Z b i)) ∧
        ∀ m : ℕ, 0 < m → ∃ B ≥ b₀, ∃ N : ℕ, ∀ (b : Ici b₀) (i : ℕ),
          B ≤ b.val ∨ N ≤ i →
          let l := Scales.L b.val i
          EveryClock l α ε H C E c (ω b i) m p φ (Z b i) ∧
          TrackedAt.{u} l α ε H C E c (ω b i) m p φ taper (Z b i) := by
  intro E
  have ha : 0 < α := by linarith only [s.exponent.1]
  have hu : α < 2 := by linarith only [s.exponent.2]
  have hE : 0 < E := by unfold E; linarith only [exponent_large ha hu]
  obtain ⟨δ,V,c₀,D,C₂,C₁,CQ,hδ,hV,hc₀,hD,hw⟩ := band_family s hφ hp hH hC hc
  obtain ⟨b₀,hb⟩ := eventually_atTop.mp ((eventually_gt_atTop 0).and (Scales.eventually_all_L hw))
  have hb₀ := (hb b₀ le_rfl).1
  choose ω f Z hZ using fun (b : Ici b₀) (i : ℕ) => (hb b.val b.property).2 i
  refine ⟨δ,V,c₀,D,C₂,C₁,CQ,hδ,hV,hc₀,hD,b₀,ω,f,Z,hb₀,hZ,?_⟩
  intro m hm
  obtain ⟨B,hB,N,ht⟩ := uniform_tail hb₀ (wave_tests.{u} s hφ hp hm hH hC hc hE hD V c₀ R 1 C₂ C₁ CQ)
  exact ⟨B,hB,N,fun b i hi => ht b i hi (ω b i) (f b i) (Z b i) (hZ b i).2.1⟩

end GsqgSingular.PacketBudget
