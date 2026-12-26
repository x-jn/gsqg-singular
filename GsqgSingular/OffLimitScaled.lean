/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitRows
public import GsqgSingular.OffContinuous

@[expose] public section

/-! # The fixed subsequence with the physical strip scales -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open SmoothStability SmoothLimit StripLimit Scales LayerScale

set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

/-- The same subsequence converges in value uniformly on the entire
closed cylinder and in every spatial order on compact sets away from
the lattice. The scalar and speed bounds are consequences of the
width-scaled estimates through order two. -/
theorem scaled_rows {α b c C first M : ℝ} {g : Rows} {q : Profile}
    {θ : ℕ → Path} {u : ℕ → Velocity} {f : ℕ → Smooth}
    {φ : ℕ → ℕ} {p : Smooth} {χ : Path} {v : Velocity} {z : Field} {A B : ℝ → ℝ}
    (ha : 1 < α) (hu : α < 2) (hb : 0 < b) (hf : 0 < first)
    (hs : ∀ n, Solves α (f n).val (T b) (θ n) (u n))
    (he : Expansion (T b) (amplitudes α b first g) q θ)
    (hg : ∀ n, Growth b c C n (g n))
    (hj : ∀ m ≤ 2, ScaledJets b first g q (Icc 0 (T b)) m)
    (hφ : StrictMono φ) (hp : Tendsto (f ∘ φ) atTop (𝓝 p))
    (o : StrictPeak.Outcome α (T b) (center p.val) χ v z M A B)
    (h₀ : LocalBounds (T b) θ)
    (h₁ : LocalBounds (T b) (fun n t x => (u n t x).1))
    (h₂ : LocalBounds (T b) (fun n t x => (u n t x).2)) :
    let F : ℕ → Path := fun n t x => θ (φ n) t x - mean p.val
    let G := closeScalar (T b) χ z
    TendstoUniformlyOn (fun n => (F n).uncurry) G.uncurry atTop
      (Icc 0 (T b) ×ˢ (univ : Set Point)) ∧
    TendstoUniformlyOn (fun n => (u (φ n)).uncurry) v.uncurry atTop
      (Icc 0 (T b) ×ˢ (univ : Set Point)) ∧
    ∀ K : Set Point, IsCompact K → K ⊆ (range lattice)ᶜ → ∀ m : ℕ,
      TendstoUniformlyOn (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (F n w.1) w.2)
        (fun w : ℝ × Point => iteratedFDeriv ℝ m (G w.1) w.2)
        atTop (Icc 0 (T b) ×ˢ K) ∧
      TendstoUniformlyOn (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (u (φ n) w.1) w.2)
        (fun w : ℝ × Point => iteratedFDeriv ℝ m (v w.1) w.2)
        atTop (Icc 0 (T b) ×ˢ K) := by
  obtain ⟨D,hD,hj'⟩ := common_scale hj
  have hs₀ := (scalar_series ha hu hb hf he hg hD hj').uniform he
  have hv := velocity_series ha hu hb hf he hg hD hj'
  have hM := hv.uniform hu.le hs he
  have hβ : (1/2:ℝ) ∈ Ioo 0 1 := by constructor <;> norm_num
  have hH := hv.holder hu.le hs he _ hβ
  obtain ⟨hF,hV⟩ := selected_values ha hu.le hs hp o hs₀ hM hβ.1 hH
  exact ⟨hF.uniform,hV.uniform,fun _ hK hk m =>
    selected_derivatives ha hu.le hs hp o hs₀ hM hβ.1 hH
      ((h₀.along hφ).sub_const (mean p.val)) (h₁.along hφ) (h₂.along hφ) hK hk m⟩

end GsqgSingular.OffCenter
