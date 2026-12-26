/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffGeometry
public import GsqgSingular.OffRows

@[expose] public section

/-! # Geometry and unscaled bounds for recovered profiles -/

noncomputable section
open Set
namespace GsqgSingular.OffCenter

open SmoothLimit Scales LayerScale FrameChain TrialUpdate

variable {α b first c C c' C' : ℝ} {W : ℕ → Schauder.Window}
    {x : ℕ → Trials W α b first c C}
    {q : StripLimit.Profile} {u : ℕ → Velocity} {g : Rows}

/-- The passive profiles in the recovered rows are precisely the strips
for which the plateau and nesting conditions have been proved. -/
theorem Recovered.separation (h : Recovered x q u g) (hf : 0 < first) (hb : 40 ≤ b)
    (hg : ∀ n, Growth b c' C' n (g n)) : Separation (T b) q := by
  obtain ⟨ha,hu,B,Y,hf',_,hr,rfl,rfl,_,_,hn,hp⟩ := h
  exact nested_separation (ha := ha) (hu := hu) (x := x) (B := B) (Y := Y)
    hf hf' hb hr hg hn hp

/-- A fixed strip has a uniform bound on its ordinary derivatives up to
a specified order whenever the corresponding scaled estimate holds. -/
theorem fixed_jets {m : ℕ} (hf : 0 < first) (hg : ∀ n, Growth b c' C' n (g n))
    (hj : ScaledJets b first g q (Icc 0 (T b)) m) (i : ℕ) :
    ∃ K > 0, ∀ n, i ≤ n → ∀ t ∈ Icc 0 (T b), ∀ v : List Bool, v.length ≤ m →
      ∀ y ∈ cell, |differential v (q n i t) y| ≤ K := by
  obtain ⟨D,hD,h⟩ := hj
  obtain ⟨d,hd,hl⟩ := width_floor hf hg i
  refine ⟨D * Q b i ^ D / d ^ m,div_pos (mul_pos hD
    (Real.rpow_pos_of_pos (Q_pos b i) _)) (pow_pos hd m),?_⟩
  intro n hi t ht v hv y hy
  rw [le_div_iff₀ (pow_pos hd m),mul_comm]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd.le (hl n hi t ht) m)
    (abs_nonneg _)).trans (h n i hi t ht v hv y hy)

end GsqgSingular.OffCenter
