/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelLatticeOperator
public import GsqgSingular.GraphLevelLatticeEvolution

@[expose] public section

/-!
# Identifying the physical linear potential at each clock time

The series contains every integer frequency, including the constant.
The multiplication by the shear is applied to the original graph.
-/

noncomputable section
open Set
open scoped ENNReal
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open Propagator (StripProfile signedProfile)
open Hyperplane (Schedule)

variable {α ε a d Q : ℝ} {φ : ℝ → ℝ} {m : ℕ}
    {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    (w : StripProfile α ε φ) (S : Schedule a 0 d)

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 650000

theorem value_at (z : Jet (domain ε) m) (y : domain ε) :
    value 0 z y = coord (domain ε) m 0 z y := by
  rw [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)]
  rfl

theorem sum_value (u : Space G K W (domain ε) m) (s : Window a) (x : ℝ) (y : domain ε) :
    HasSum (fun i => phase G i x * value 0 (coeff u i s) y)
      (value 0 (synth G K W (domain ε) m x s u) y) := by
  have h := (coordCLM (domain ε) m 0 y).hasSum (synth_hasSum u x s)
  simpa only [Function.comp_apply,wave,coordCLM_apply,map_smul,smul_apply,
    smul_eq_mul,value_at] using h

def frozenPotential (α : ℝ) (φ : ℝ → ℝ) (S : Schedule a 0 d)
    (u : Space G K W (domain ε) m) (s : Window a) (x y : ℝ) :=
  (∑' i, phase G i x *
    GraphKernel.frozen α φ (S.lam s * G.freq i) (value 0 (coeff u i s)) y).re

theorem sum_frozen (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (u : Space G K W (domain ε) m) (s : Window a) (x : ℝ) (y : domain ε) :
    HasSum (fun i => phase G i x *
      GraphKernel.frozen α φ (S.lam s * G.freq i) (value 0 (coeff u i s)) y)
      (value 0 (synth G K W (domain ε) m x s (linear w S hp u)) y +
        ↑(S.shear s * y.val) * value 0 (synth G K W (domain ε) m x s u) y) := by
  have h := (sum_value (linear w S hp u) s x y).add
    ((sum_value u s x y).mul_left (↑(S.shear s * y.val) : ℂ))
  refine h.congr_fun fun i => ?_
  simp only [linear_coeff]
  rw [value_at (mode w _ _ _ _),mode_apply]
  ring

theorem graph_linear (ha : a ≤ 0) (hp : GraphKernel.ProfileJet ε m (signedProfile φ) Q)
    (u : Space G K W (domain ε) m) (s : Window a) (x : ℝ) (y : domain ε) :
    graph ha (linear w S hp u) ((s,x),y) = frozenPotential α φ S u s x y -
      S.shear s * y.val * graph ha u ((s,x),y) := by
  rw [graph_eq,graph_eq,frozenPotential,(sum_frozen w S hp u s x y).tsum_eq,Complex.add_re,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,add_sub_cancel_right]

theorem graph_add (ha : a ≤ 0) (u F : Space G K W (domain ε) m) (s : Window a) (x y : ℝ) :
    graph ha (u+F) ((s,x),y) = graph ha u ((s,x),y) + graph ha F ((s,x),y) := by
  rw [graph_eq,graph_eq,graph_eq,map_add,value_add,Pi.add_apply,Complex.add_re]

theorem graph_smul (ha : a ≤ 0) (u : Space G K W (domain ε) m) (c : ℝ) (s : Window a)
    (x : ℝ) (y : domain ε) :
    graph ha ((c:ℂ) • u) ((s,x),y) = c * graph ha u ((s,x),y) := by
  rw [graph_eq,graph_eq,map_smul,value_at,value_at,map_smul,smul_apply,smul_eq_mul,
    Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]

theorem graph_congr (ha : a ≤ 0) {V : Weights (Window a)} {J : ℝ≥0∞}
    {u : Space G K W (domain ε) m} {v : Space G J V (domain ε) m} {s : Window a}
    (he : ∀ i, coeff u i s = coeff v i s) (x y : ℝ) :
    graph ha u ((s,x),y) = graph ha v ((s,x),y) := by
  rw [graph_eq,graph_eq,← (synth_hasSum u x s).tsum_eq,← (synth_hasSum v x s).tsum_eq]
  simp only [wave,he]

end GsqgSingular.GraphLevel.Lattice
