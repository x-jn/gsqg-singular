/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstGraphSelect

@[expose] public section

/-!
# Uniqueness and comparison of the selected correction

The comparison concerns the specified linear selection. The estimate
applies to solutions of all its coefficient equations, including
the endpoint conditions.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.FirstGraph.Scale
open Horizontal Horizontal.VerticalJet Propagator WeightedStep GraphLevel GraphLevel.ErrorMode
open Horizontal.Capped (Grid)

variable (p : Scale) {G : Grid} {M : ℕ} {ε : ℝ}
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    {C K r b d e₀ : ℝ}
    {D : Family ε M} (R : D.TorusResponse p.W G.measure)
    (ι : Jet (domain ε) M →L[ℝ] H)
    (hc : 0 ≤ C) (hι : Dominated ι C)
    (hM : (M:ℝ)+1 ≤ p.L) (hT : p.T ≤ p.L^41) (hK : 0 ≤ K)
    {F : p.Modes (domain ε) M} (hf : p.Estimates ι K F)
    (hd : ∀ k f g, F k (f-g) = F k f - F k g)

include hc hι hM hT hK hf hd

theorem compare_modes {z z' u u' : p.Layer G ε M}
    (he : ∀ i, p.mode z i = F (G.freq i) (p.mode u i))
    (he' : ∀ i, p.mode z' i = F (G.freq i) (p.mode u' i)) :
    p.mass ι (z-z') ≤ cost M K 1 * p.bill ι (u-u') := by
  obtain ⟨A,hA,hsub,hB,_⟩ := p.lift ι hc hι hM hT hK hf hd G
  have h₁ : A u = z := p.ext fun i => (hA u i).trans (he i).symm
  have h₂ : A u' = z' := p.ext fun i => (hA u' i).trans (he' i).symm
  rw [← h₁,← h₂,← hsub]
  exact hB _

variable (hr : 8*r < 1) (hb : 0 ≤ b)
    (w e : p.Layer G ε M) (g : p.Layer G ε M → p.Layer G ε M)
    (hw : ‖w‖ + 2 * (p.lowerCost M * b) ≤ r)
    (ht : ∀ u, p.bill ι (p.tangent R w u) ≤ d * p.mass ι u)
    (he₀ : 0 ≤ e₀)
    (hg : ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖g u - g v‖ ≤ e₀ * ‖u-v‖)
    (hstep : cost M K 1 * (d + p.remainderCost D C r b e₀) ≤ 1/4)
    {z z' : p.Layer G ε M}

include hr hb hw ht he₀ hg hstep

theorem compare_approximate {y y' : p.Layer G ε M} (g' : p.Layer G ε M → p.Layer G ε M)
    (hz : p.mass ι z ≤ b) (hz' : p.mass ι z' ≤ b)
    (he : ∀ i, p.mode y i = F (G.freq i) (p.mode (p.source R w e g z) i))
    (he' : ∀ i, p.mode y' i = F (G.freq i) (p.mode (p.source R w e g' z') i)) :
    p.mass ι (z-z') ≤ (4/3) * (p.mass ι (z-y) + p.mass ι (y'-z') +
      cost M K 1 * p.sourceCost M C * ‖g (w+z') - g' (w+z')‖) := by
  have hL := p.compare_modes ι hc hι hM hT hK hf hd he he'
  have hs := p.price_difference R ι hc hι hr hb w e g hw ht he₀ hg hz hz'
  let u := p.source R w e g z
  let v := p.source R w e g z'
  let v' := p.source R w e g' z'
  have hk := cost_nonneg M K 1
  have ha := p.bill_add ι hc hι (u-v) (v-v')
  rw [sub_add_sub_cancel] at ha
  have h₁ := (p.price_bounds ι hc hι (v-v')).2.trans
    (mul_le_mul_of_nonneg_left (p.source_increment R w z' _ _ e) (p.sourceCost_nonneg M hc))
  have hd' := hL.trans
    (mul_le_mul_of_nonneg_left (ha.trans (add_le_add hs h₁)) hk)
  have ht' := mul_le_mul_of_nonneg_right hstep (p.mass_nonneg ι (z-z'))
  have hr₁ := p.mass_add ι hc hι (z-y) (y-y')
  rw [sub_add_sub_cancel] at hr₁
  have hr₂ := p.mass_add ι hc hι (z-y') (y'-z')
  rw [sub_add_sub_cancel] at hr₂
  linarith only [hd',ht',hr₁,hr₂]

theorem compare_selected (g' : p.Layer G ε M → p.Layer G ε M)
    (hz : p.mass ι z ≤ b) (hz' : p.mass ι z' ≤ b)
    (he : ∀ i, p.mode z i = F (G.freq i) (p.mode (p.source R w e g z) i))
    (he' : ∀ i, p.mode z' i = F (G.freq i) (p.mode (p.source R w e g' z') i)) :
    p.mass ι (z-z') ≤ (4/3) * cost M K 1 * p.sourceCost M C * ‖g (w+z') - g' (w+z')‖ := by
  have h := p.compare_approximate R ι hc hι hM hT hK hf hd hr hb w e g hw ht he₀ hg hstep
    g' hz hz' he he'
  have h₀ : p.mass ι (0 : p.Layer G ε M) = 0 := (p.gauge ι hc hι G).zero
  rw [sub_self,sub_self,h₀,zero_add,zero_add] at h
  simpa only [mul_assoc] using h

theorem unique_selected
    (hz : p.mass ι z ≤ b) (hz' : p.mass ι z' ≤ b)
    (he : ∀ i, p.mode z i = F (G.freq i) (p.mode (p.source R w e g z) i))
    (he' : ∀ i, p.mode z' i = F (G.freq i) (p.mode (p.source R w e g z') i)) :
    z = z' := by
  have h := p.compare_selected R ι hc hι hM hT hK hf hd hr hb w e g hw ht he₀ hg hstep
    g hz hz' he he'
  rw [sub_self,norm_zero,mul_zero] at h
  exact (p.gauge ι hc hι G).eq_of_nonpos h


open Filter
open scoped Topology

/-- An approximate family can have a moving exterior map and a
nonzero residual. Convergence in the original strip norm follows from
decay of these two errors, with fixed first-strip parameters. -/
theorem tendsto_approximate {A : Type*} {l : Filter A}
    (u v : A → p.Layer G ε M) (a : A → p.Layer G ε M → p.Layer G ε M)
    (hz : p.mass ι z ≤ b) (hu : ∀ i, p.mass ι (u i) ≤ b)
    (he : ∀ i, p.mode z i = F (G.freq i) (p.mode (p.source R w e g z) i))
    (hv : ∀ j i, p.mode (v j) i =
      F (G.freq i) (p.mode (p.source R w e (a j) (u j)) i))
    (herr : Tendsto (fun j => v j - u j) l (𝓝 0))
    (hext : Tendsto (fun j => g (w + u j) - a j (w + u j)) l (𝓝 0)) :
    Tendsto u l (𝓝 z) := by
  have ht₁ := ((p.gauge ι hc hι G).continuous.tendsto 0).comp herr
  rw [Gauge.zero] at ht₁
  have ht₂ := hext.norm.const_mul (cost M K 1 * p.sourceCost M C)
  rw [norm_zero,mul_zero] at ht₂
  have ht₃ := ((ht₁.add ht₂).const_mul (4/3 : ℝ)).const_mul (p.lowerCost M)
  rw [add_zero,mul_zero,mul_zero] at ht₃
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun j => ?_) ht₃)
  rw [dist_comm,dist_eq_norm]
  have hh := p.compare_approximate R ι hc hι hM hT hK hf hd hr hb w e g hw ht he₀ hg hstep
    (a j) hz (hu j) he (hv j)
  have h₀ : p.mass ι (0 : p.Layer G ε M) = 0 := (p.gauge ι hc hι G).zero
  rw [sub_self,h₀,zero_add] at hh
  exact (p.norm_le ι hc hι _).trans
    (mul_le_mul_of_nonneg_left hh (p.lowerCost_pos _).le)

end GsqgSingular.FirstGraph.Scale
