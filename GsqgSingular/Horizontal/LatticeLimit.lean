/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.Horizontal.LatticeCoherence

@[expose] public section

/-!
# Passage to a limit with diverging exponential caps

Pointwise convergence of the jets at each time suffices. The limiting
coefficient paths are assumed continuous. The time giving the largest
weighted norm is chosen independently at each output index.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 750000
open Set Filter
open scoped ENNReal Topology
namespace GsqgSingular.Horizontal.Capped
open VerticalJet

variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    {G : Grid} {W : Weights T} {E : Set ℝ} [CompactSpace E] {m : ℕ}
    {ι : Type*} {l : Filter ι} {K : ι → ℝ≥0∞} {U : ι → Weights T}

theorem eventually_uncapped (hK : Tendsto K l (𝓝 ∞)) (k : ℝ) :
    ∀ᶠ i in l, height (K i) k = |k| := by
  filter_upwards [hK.eventually (Ioi_mem_nhds (show ENNReal.ofReal |k| < ∞ from ENNReal.ofReal_lt_top))] with i hi
  have he := height_mono (le_of_lt (show ENNReal.ofReal |k| < K i from hi)) k
  rw [height_finite (abs_nonneg k), min_self] at he
  exact le_antisymm (height_le _ _) he

theorem A_tendsto {ω : ι → ℝ} {ω₀ : ℝ} {u : ι → Jet E m} {u₀ : Jet E m}
    (hω : Tendsto ω l (𝓝 ω₀)) (hu : Tendsto u l (𝓝 u₀)) (k : ℝ) :
    Tendsto (fun i => A (ω i) k (u i)) l (𝓝 (A ω₀ k u₀)) := by
  unfold A
  refine tendsto_finsetSum _ fun j _ => ?_
  exact ((tendsto_const_nhds.add (hω.mul_const |k|)).pow _).mul
    (((coord E m j).continuous.tendsto _).comp hu).norm

theorem maximum [Nonempty T] (W : Weights T) (k : ℝ) (v : C(T, Jet E m)) :
    ∃ t : T, weight W ∞ k v = W.factor k t * A (W.ω t) k (v t) := by
  obtain ⟨t,_,ht⟩ := isCompact_univ.exists_isMaxOn univ_nonempty
    (W.pack k v).continuous.norm.continuousOn
  refine ⟨t,?_⟩
  have he : weight W ∞ k v = W.envelope k v := by
    rw [weight_eq,height_top,Weights.envelope_eq]
  rw [he, ← Weights.norm_pack_apply]
  exact le_antisymm ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z => ht (mem_univ z))
    (ContinuousMap.norm_coe_le_norm _ _)

/-- Every weight may vary with the approximation. No common lower
bound on the analytic radius is needed. -/
theorem uncap_varying [Nonempty T] [l.NeBot] (hK : Tendsto K l (𝓝 ∞))
    (hω : ∀ t, Tendsto (fun i => (U i).ω t) l (𝓝 (W.ω t)))
    (hρ : ∀ t, Tendsto (fun i => (U i).ρ t) l (𝓝 (W.ρ t)))
    (hw : ∀ t, Tendsto (fun i => (U i).w t) l (𝓝 (W.w t)))
    {B : ℝ} {u : ∀ i, Space G (K i) (U i) E m} {v : ℤ → C(T, Jet E m)}
    (hb : ∀ᶠ i in l, ‖u i‖ ≤ B)
    (hv : ∀ j t, Tendsto (fun i => coeff (u i) j t) l (𝓝 (v j t))) :
    ∃ z : Space G ∞ W E m, coeff z = v ∧ ‖z‖ ≤ B := by
  choose t ht using fun j => maximum W (G.freq j) (v j)
  let f := fun i j => (U i).factor (G.freq j) (t j) *
    A ((U i).ω (t j)) (G.freq j) (coeff (u i) j (t j))
  let g := fun j => weight W ∞ (G.freq j) (v j)
  have hf (j : ℤ) : Tendsto (fun i => f i j) l (𝓝 (g j)) := by
    unfold g
    rw [ht]
    exact (((hρ (t j)).mul_const |G.freq j|).rexp.div (hw (t j)) (W.w_pos (t j)).ne').mul
      (A_tendsto (hω (t j)) (hv j (t j)) _)
  have hs (s : Finset ℤ) : ∑ j ∈ s, g j ≤ B := by
    refine le_of_tendsto (tendsto_finsetSum s fun j _ => hf j) ?_
    have h' : ∀ᶠ i in l, ∀ j ∈ s, height (K i) (G.freq j) = |G.freq j| :=
      (eventually_all_finset s).mpr fun j _ => eventually_uncapped hK _
    filter_upwards [hb,h'] with i hi hk
    refine le_trans ?_ ((sum_le_hasSum s (fun _ _ => weight_nonneg _ _ _ _)
      (hasSum_weight (u i))).trans hi)
    refine Finset.sum_le_sum fun j hj => ?_
    have he := (atFreq (U i) (K i) (G.freq j)).le_envelope (G.freq j) (coeff (u i) j) (t j)
    rw [factor_eq, hk j hj] at he
    exact he
  have ha := summable_of_sum_le (fun _ => weight_nonneg _ _ _ _) hs
  have hfin : Finite G ∞ W v := ha
  exact ⟨hfin.toSpace, hfin.coefficient, hfin.norm.trans_le (ha.tsum_le_of_sum_le hs)⟩

theorem uncap_of_tendsto [Nonempty T] [l.NeBot] (hK : Tendsto K l (𝓝 ∞))
    {B : ℝ} {u : ∀ i, Space G (K i) W E m} {v : ℤ → C(T, Jet E m)}
    (hb : ∀ᶠ i in l, ‖u i‖ ≤ B)
    (hv : ∀ j t, Tendsto (fun i => coeff (u i) j t) l (𝓝 (v j t))) :
    ∃ z : Space G ∞ W E m, coeff z = v ∧ ‖z‖ ≤ B :=
  uncap_varying (U := fun _ => W) hK (fun _ => tendsto_const_nhds)
    (fun _ => tendsto_const_nhds) (fun _ => tendsto_const_nhds) hb hv

end GsqgSingular.Horizontal.Capped
