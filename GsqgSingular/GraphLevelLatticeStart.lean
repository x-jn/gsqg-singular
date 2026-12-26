/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelConvergence
public import GsqgSingular.GraphLevelLatticeInitial
public import GsqgSingular.GraphLevelLatticeRegular

@[expose] public section

/-!
# Smooth convergence of the selected initial data

The selection itself only has to be continuous in its working norm.
Uniform bounds on the higher initial jets recover every spatial order.
-/

noncomputable section
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.GraphLevel.Lattice
open Horizontal Horizontal.Capped Horizontal.VerticalJet

variable {a ε B R : ℝ} {m n k : ℕ} {G : Grid} {K : ℝ≥0∞} {W : Weights (Window a)}
    {X : Type*} [TopologicalSpace X] {u : X → Space G K W (domain ε) m}

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 500000

theorem values_continuous (ha : a ≤ 0) (hu : Continuous u)
    (i : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ b in 𝓝 i, ∀ (s : Window a) (x y : ℝ),
      ‖graph ha (u b) ((s,x),y) - graph ha (u i) ((s,x),y)‖ ≤ d := by
  have hc : Continuous (fun b => ‖W.w‖ * ‖u b-u i‖) :=
    continuous_const.mul (hu.sub continuous_const).norm
  have h₀ : ‖W.w‖ * ‖u i-u i‖ < d := by simpa using hd
  filter_upwards [(hc.tendsto i).eventually (gt_mem_nhds h₀)] with b hb
  intro s x y
  have hw : W.w s ≤ ‖W.w‖ := (le_abs_self _).trans
    (show |W.w s| ≤ ‖W.w‖ from W.w.norm_coe_le_norm s)
  have h₁ := graph_value ha (u b-u i) s x y
  rw [graph_eq,map_sub,value_sub,Pi.sub_apply,Complex.sub_re] at h₁
  rw [Real.norm_eq_abs,graph_eq,graph_eq]
  exact h₁.trans ((mul_le_mul_of_nonneg_right hw (norm_nonneg _)).trans (le_of_lt hb))

theorem initial_dependence (ha : a ≤ 0) (he : 0 < ε) (he' : ε ≤ 1/10)
    (hu : Continuous u) (hn : n+1 ≤ k) (hR : 0 ≤ R)
    (hg : ∀ b, ∃ g : ℤ → Jet (domain ε) k, Initial ha (u b) g ∧
      (∀ i, R < |G.freq i| → g i = 0) ∧
      (Summable fun i => ‖g i‖) ∧ ∑' i, ‖g i‖ ≤ B)
    (i : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ b in 𝓝 i, Estimates.Bounded (Estimates.domain ε) n d
      (Estimates.rescale (graph ha (u b)) a 1 - Estimates.rescale (graph ha (u i)) a 1) := by
  refine Estimates.Bounded.continuous (f := fun b => Estimates.rescale (graph ha (u b)) a 1)
    (C := (4*(1+R))^k * B) he ?_ ?_ i d hd
  · intro b
    obtain ⟨g,hg,hf,hs,hb⟩ := hg b
    exact (hg.bounded_support he he' hR hf hs hb).truncate hn
  · intro b r hr
    filter_upwards [values_continuous ha hu b r hr] with c hc
    exact fun z _ => hc ⟨a,left_mem_Icc.mpr ha⟩ (1*z.1) z.2

end GsqgSingular.GraphLevel.Lattice
