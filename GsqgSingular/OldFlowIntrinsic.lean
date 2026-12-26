/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowTorus

@[expose] public section

/-!
# Charging arcs in the moving metric

Input on an arc consists of absolute continuity and the forced equation
on the open interval up to a null set. Its exact charge exists, including
at the initial and final times of the physical history.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter MeasureTheory MovingFrame TorusFlow
open GsqgSingular.Quotient (Torus project)
set_option maxRecDepth 4096

variable {U V : Velocity} {k : ℝ → ℝ} {a b B m s t c d l v T₀ S : ℝ}
    {x y r z : Torus} {X E : ℝ → Point} {M D : ℝ → Mat}
    {F : Frame T₀ M} {G : Frame T₀ D}

theorem TorusReach.framed (hU : Regular S U) (hs : S ≤ T₀) (hd : 0 < d)
    (ha : 0 ≤ a) (hb : b ∈ Icc a S) (hX : AbsolutelyContinuousOnInterval X a b)
    (he : ∀ᵐ t, t ∈ Ioo a b → HasDerivAt X (U t (X t) + E t) t) :
    IntervalIntegrable (fun t => normE (E t) / G.δ d t) volume a b ∧
    TorusReach U (G.δ d) a (project (X a)) b (project (X b))
      (∫ t in a..b, normE (E t) / G.δ d t) := by
  have hsub : Icc a b ⊆ Icc 0 S := Icc_subset_Icc ha hb.2
  have hG := hsub.trans (Icc_subset_Icc_right hs)
  have hcont : ContinuousOn X (Icc a b) := hX.continuousOn.mono Icc_subset_uIcc
  have hv : ContinuousOn (fun t => U t (X t)) (Icc a b) :=
    hU.continuous.comp (continuousOn_id.prodMk hcont) fun _ ht => ⟨hsub ht,trivial⟩
  have hk : ContinuousOn (G.δ d) (Icc a b) := fun _ ht =>
    (G.dδ d (hG ht)).continuousWithinAt.mono hG
  have he' : ∀ᵐ t, t ∈ Icc a b → HasDerivAt X (U t (X t) + E t) t := by
    filter_upwards [he,ae_interior a b] with t ht hi hmem
    exact ht (hi hmem)
  have hp := Piece.exact_force hb.1 hX hv he' hk (fun _ ht => G.δ_pos hd (hG ht))
  exact ⟨hp.density,.arc hp⟩

theorem TorusReach.framed_jump (hd : 0 < d) (ht : t ∈ Icc 0 T₀) :
    TorusReach U (G.δ d) t x t y (torusLength (y-x) / G.δ d t) :=
  .charged_jump (G.δ_pos hd ht)

theorem TorusSupports.initial_jump (h : TorusSupports F v l a S U k B)
    (hp : Via U k x t y m s r) (ht : t ≤ S) (hk : 0 < k 0)
    (hB : torusLength z / k 0 + torusLength (x-z) / k 0 + m ≤ B) :
    ∃ q, project q = r ∧ Inside F v l a s q := by
  apply h hp ht
  rw [← add_div] at hB
  exact (add_le_add (div_le_div_of_nonneg_right (torusLength_triangle z x) hk.le) le_rfl).trans hB

theorem TorusSupports.trajectory (h : TorusSupports F v l a S U k B)
    (hV : Regular S V) (hX : Trajectory S V X) (ht : t ∈ Icc 0 S)
    (hc : 0 ≤ c) (hforce : ∀ r ∈ Icc 0 t, normE (V r (X r) - U r (X r)) ≤ k r * c)
    (hinit : torusLength (project (X 0)) / k 0 ≤ B/2) (hcost : t*c ≤ B/2) :
    ∀ s ∈ Icc 0 t, ∃ q, project q = project (X s) ∧ Inside F v l a s q := by
  intro s hs
  have hsub : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hmem : s ∈ Icc 0 S := ⟨hs.1,hs.2.trans ht.2⟩
  have hp := Reach.trajectory hV hX (left_mem_Icc.mpr hV.positive.le) hmem hc
    (fun r hr => hforce r (hsub hr))
  apply h hp.torus.final hmem.2
  rw [sub_zero]
  linarith only [hinit,hcost,mul_le_mul_of_nonneg_right hs.2 hc]

end GsqgSingular.OldFlow
end
