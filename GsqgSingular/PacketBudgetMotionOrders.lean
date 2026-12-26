/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMotionTests
public import GsqgSingular.PacketBudgetFamily

@[expose] public section

/-!
# A common sequence for all fixed jet orders

One frequency, one finite coefficient table, and one physical clock
are chosen at each scale before any request for a jet order or a
decay exponent. Each fixed order holds on every layer for a large
base, and on every sufficiently late layer for the original base.
No estimate uniform in the jet order is claimed.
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

variable {α H C c : ℝ} {p : ℕ}

theorem physical_orders (ha : 1 < α) (hu : α < 2) (hp : 1 ≤ p)
    (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : c ∈ Ioc (0:ℝ) 1) :
    let E := 2 * exponent α + 3
    ∃ (R ε : ℝ) (φ : ℝ → ℝ) (w : StripProfile α ε φ) (s : Band.Scales (α-1) R ε)
      (δ V c₀ : ℝ) (D : coefficientData) (C₂ C₁ CQ : ℕ → ℕ → ℝ),
      0 < δ ∧ 0 < V ∧ 0 < c₀ ∧ (∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) ∧
      ∃ (b₀ : ℝ) (ω : Ici b₀ → ℕ → ℝ) (f : Ici b₀ → ℕ → ℝ → ℂ)
        (Z : Ici b₀ → ℕ → Carrier.Coeff)
        (A : ∀ (b : Ici b₀) (i : ℕ), Motion (nextScale (Scales.L b.val i)) E),
        0 < b₀ ∧ (∀ (b : Ici b₀) (i : ℕ),
          let l := Scales.L b.val i
          let M := submotion (A b i) α
          ω b i ∈ Icc δ R ∧
          Carrier.WaveAt α ε R R 1 (nextScale l) V c₀ φ w.bump p D C₂ C₁ CQ (ω b i) (f b i) (Z b i) ∧
          (A b i).f = ω b i ∧ (A b i).c₀ = c ∧
          (∃ x y, (M x).s = (A b i).s ∧ (M x).s < (M y).s)) ∧
        ∀ (m : ℕ) (hm : 0 < m),
          ∃ (Q : ℝ) (hQ : GraphKernel.ProfileJet ε m (signedProfile φ) Q),
          ∀ (n : ℕ) (σ η : ℝ), 0 < η → ∃ B ≥ b₀, ∃ N : ℕ,
            ∀ (b : Ici b₀) (i : ℕ), B ≤ b.val ∨ N ≤ i →
            let l := Scales.L b.val i
            let M := submotion (A b i) α
            ∃ hZ : ∀ a k, Carrier.Regular ε (Z b i a k),
              ∀ j : ℕ,
                ∃! U : ∀ x, LayerWork ((M x).clock α n j) l H C ε m,
                  Tracked (Icc (A b i).s 0) U ∧
                  ∀ x, IsResidual w hm hQ H C p hZ (M x) n j (U x) ∧
                    ((M x).clock α n j).Y (LateGraph.observation w s m) (U x) ≤ η * q l ^ σ := by
  intro E
  obtain ⟨R,ε,hε,h⟩ := Band.scales_exist (show α-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  obtain ⟨φ,hφ⟩ := Band.bump_exists hε
  have s := h ε hε le_rfl
  let w : StripProfile α ε φ := ⟨ha,hu,hφ,s.pos,s.thin⟩
  obtain ⟨δ,V,c₀,D,C₂,C₁,CQ,hδ,hV,hc₀,hD,b₀,ω,f,Z,hb₀,hw,htest⟩ :=
    fixed_carriers.{0} s hφ hp hH hC hc.1
  have hm (b : Ici b₀) (i : ℕ) :
      ∃ A : Motion (nextScale (Scales.L b.val i)) E, A.f = ω b i ∧ A.c₀ = c := by
    obtain ⟨_,_,he,hwit⟩ := hw b i
    obtain ⟨A,hf,hc',_⟩ := hwit.motion he hc
    exact ⟨A,hf,hc'⟩
  choose A hf hc' using hm
  refine ⟨R,ε,φ,w,s,δ,V,c₀,D,C₂,C₁,CQ,hδ,hV,hc₀,hD,b₀,ω,f,Z,A,hb₀,?_,?_⟩
  · intro b i
    obtain ⟨x,hx,hy⟩ := exists_between (A b i).law.start
    exact ⟨(hw b i).1,(hw b i).2.1,hf b i,hc' b i,
      ⟨(A b i).s,le_rfl,(A b i).law.start⟩,⟨x,hx.le,hy⟩,rfl,hx⟩
  intro m hm'
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet hφ m
  refine ⟨Q,hQ,?_⟩
  intro n σ η hη
  obtain ⟨B₁,h₁,N₁,ht⟩ := htest m hm'
  obtain ⟨B₂,_,N₂,hr⟩ := uniform_tail hb₀
    (residual_tests w hm' hQ hH hC s.Rpos hc.1 hδ E hp hD V c₀ R 1 C₂ C₁ CQ)
  obtain ⟨B₃,_,N₃,hy⟩ := uniform_tail hb₀ (source_room m (WeightedStep.earlyExp E n) σ hη)
  refine ⟨max B₁ (max B₂ B₃),h₁.trans (le_max_left _ _),max N₁ (max N₂ N₃),?_⟩
  intro b i hi
  have hh : (B₁ ≤ b.val ∨ N₁ ≤ i) ∧ (B₂ ≤ b.val ∨ N₂ ≤ i) ∧ (B₃ ≤ b.val ∨ N₃ ≤ i) := by
    rcases hi with h | h
    · obtain ⟨a,b⟩ := max_le_iff.mp h
      exact ⟨.inl a,.inl (max_le_iff.mp b).1,.inl (max_le_iff.mp b).2⟩
    · obtain ⟨a,b⟩ := max_le_iff.mp h
      exact ⟨.inr a,.inr (max_le_iff.mp b).1,.inr (max_le_iff.mp b).2⟩
  obtain ⟨hZ,hi⟩ := hr b i hh.2.1 (ω b i) (f b i) (Z b i) (hw b i).1 (hw b i).2.1
  exact ⟨hZ,hi.on_cuts (ht b i hh.1).2 (A b i) (hf b i) (hc' b i).symm.le s n
    (hy b i hh.2.2)⟩
end GsqgSingular.PacketBudget
