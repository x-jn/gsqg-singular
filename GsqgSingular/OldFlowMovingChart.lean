/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowCrossing
public import GsqgSingular.OldFlowData
public import GsqgSingular.OldFieldMeasured
public import GsqgSingular.GraphLevelIdentity

@[expose] public section

/-!
# From the physical moving graph to the comparison input

One test uses the complete physical clock and the actual spatial phase
of the graph. It supplies every restricted prefix with the same data.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter Real MovingFrame Scales FrameChain
open StripTimes (q nextScale epsilon)
open TimeChange (Late freq clock)
open StretchClock (Ready)
open GraphLevel (Event signedDensity Admissible scalarPath bands)
open GraphKernel (firstWave)
open PacketBudget (radius)
open OldField (strip)
set_option maxRecDepth 4096

variable {α b c C τ c₀ f e D A κ U E : ℝ} {d : WaveBounds} {i : ℕ}
    {φ : ℝ → ℝ} {p : Stage b} {W : Path}

/-- The final observation always uses the same physical graph, even if
the prefix stops before the switch. -/
theorem NextGraph.restrict {s S : ℝ} (h : NextGraph α S e U κ c₀ f φ p i W)
    (hle : s ≤ S) : NextGraph α s e U κ c₀ f φ p i W := by
  obtain ⟨μ,u,h₁,h₂,h₃,h₄,h₅,h₆⟩ := h
  refine ⟨μ,u,h₁,h₂,h₃,fun t ht => h₄ t (Icc_subset_Icc_right hle ht),?_,
    fun t ht => h₆ t (Icc_subset_Icc_right hle ht)⟩
  intro t ht
  exact h₅ t ⟨ht.1,ht.2.trans_le (min_le_min le_rfl hle)⟩

set_option maxHeartbeats 600000 in
theorem moving_chart (ha : 1 < α) (hu : α < 2) (hD : 0 ≤ D) (E : ℝ) :
    ∀ᶠ b : ℝ in atTop, ∀ (i : ℕ) (p : Stage b)
      {a C c₀ f μ e κ U V : ℝ} {B B' φ : ℝ → ℝ} {u : ℝ → ℂ}
      {Z : Event → ℝ} {W : Path},
      let l := L b i
      let ν := p.speed α i
      let lam := TimeChange.freq f (T b) p.F.g
      let S := FirstScale.duration c₀ f (L b (i+1))
      let s := clock (T b) ν
      let r := fun t => Stretch.wave (L b (i+1))⁻¹ f (s t)
      Ready a (T b) S (H b (i+1)) ν →
      Late a (T b) α C l (Q b (i+1)) S f p.F.g B B' ν V →
      Band.SmoothWave e φ (α-1) f μ u → Band.JetBound e u 1 U →
      (∀ y ∈ Band.I e, κ ≤ (u y).re) →
      EarlyProfile.Admissible (T b) W →
      (∀ t ∈ Icc 0 (T b), ∀ z : Point, |z.2| ≤ 3/4 → W t z = 1) →
      Admissible e (Icc a (T b)) (signedDensity φ) Z →
      EqOn W (scalarPath (signedDensity φ) lam Z) (Icc a (T b)) →
      (∀ t ∈ Icc 0 (T b), s t ≤ -S →
        ∀ z : Point, |z.1| ≤ PacketBudget.radius α 20 l → |W t z-strip φ z| ≤ E*epsilon l^2) →
      (∀ t ∈ Icc a (T b), s t ∈ Icc (-S) 0 → ∀ X : ℝ, |X| ≤ PacketBudget.radius α 20 l →
        ∀ y ∈ bands e, |Z ((t,lam t*X),y) - r t*firstWave u (lam t*X,y)| ≤
          D*(nextScale l^(-75:ℝ)*r t+epsilon l^2)) →
      NextGraph α (T b) e U κ c₀ f φ p i W := by
  filter_upwards [OldField.measured ha hu hD E] with b h
  intro i p a C c₀ f μ e κ U V B B' φ u Z W l ν lam S s r hr hl hmode hj hu' hW hc hZ
    heq hpre hpost
  refine ⟨μ,u,hmode,hj,hu',?_⟩
  exact @h i a (T b) S (T b) (H b (i+1)) C f f V e ν p.F.g B B' φ u W Z
    le_rfl hr hl hW hc hZ heq hpre hpost

end GsqgSingular.OldFlow
end
