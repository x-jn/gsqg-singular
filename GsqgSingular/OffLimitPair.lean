/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimit
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

@[expose] public section

/-! # Vector fields and compact subsets of the regular trace -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

variable {T : ℝ} {u : Velocity} {f : Path} {K : Set Point}

/-- The two components are assembled in operator norm, with every order
jointly continuous on the whole closed time interval. -/
def VectorSmooth (T : ℝ) (v : Velocity) : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x ∉ range lattice, ContDiffAt ℝ ∞ (v t) x) ∧
    ∀ m : ℕ, ContinuousOn (fun z : ℝ × Point => iteratedFDeriv ℝ m (v z.1) z.2)
      (Icc 0 T ×ˢ (range lattice)ᶜ)

theorem SpatiallySmooth.pair
    (h₁ : SpatiallySmooth T (fun t x => (u t x).1))
    (h₂ : SpatiallySmooth T (fun t x => (u t x).2)) :
    VectorSmooth T u := by
  refine ⟨fun t ht x hx => (h₁.1 t ht x hx).prodMk (h₂.1 t ht x hx),fun m => ?_⟩
  let D := ContinuousMultilinearMap.prodL ℝ (fun _ : Fin m => Point) ℝ ℝ
  apply (D.continuous.comp_continuousOn ((h₁.2 m).prodMk (h₂.2 m))).congr
  intro z hz
  exact iteratedFDeriv_prodMk (i := m) (h₁.1 z.1 hz.1 z.2 hz.2)
    (h₂.1 z.1 hz.1 z.2 hz.2) (by simp)

/-- Compact uniformity in the punctured lift. The observation set can
contain any number of period cells as long as it avoids their centres. -/
theorem compact_terminal {E : Type*} [MetricSpace E] {g : ℝ → Point → E}
    (hc : ContinuousOn g.uncurry (Icc 0 T ×ˢ (range lattice)ᶜ))
    (hT : 0 < T) (hK : IsCompact K) (h : K ⊆ (range lattice)ᶜ) :
    TendstoUniformlyOn g (g T) (𝓝[<] T) K := by
  have ht := right_mem_Icc.mpr hT.le
  have hk : TendstoUniformlyOn g (g T) (𝓝[Icc 0 T] T) K := by
    rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
      tendstoLocallyUniformlyOn_iff_forall_tendsto]
    intro x hx
    have hr := hc.mono (Set.prod_mono_right h)
    have h₁ : Tendsto g.uncurry (𝓝[Icc 0 T ×ˢ K] (T,x)) (𝓝 (g T x)) :=
      hr (x := (T,x)) ⟨ht,hx⟩
    rw [nhdsWithin_prod_eq] at h₁
    have h₂ : Tendsto (g T) (𝓝[K] x) (𝓝 (g T x)) :=
      (ContinuousOn.uncurry_left T ht hr) x hx
    exact ((h₂.comp tendsto_snd).prodMk_nhds h₁).mono_right (nhds_le_uniformity (g T x))
  exact (hk.tendstoUniformlyOnFilter.mono_left
    (nhdsWithin_le_of_mem (mem_of_superset (Ico_mem_nhdsLT hT) Ico_subset_Icc_self))).tendstoUniformlyOn

theorem SpatiallySmooth.compact (hf : SpatiallySmooth T f) (hT : 0 < T)
    (hK : IsCompact K) (h : K ⊆ (range lattice)ᶜ) (m : ℕ) :
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (f t))
      (iteratedFDeriv ℝ m (f T)) (𝓝[<] T) K :=
  compact_terminal (g := fun t => iteratedFDeriv ℝ m (f t)) (hf.2 m) hT hK h

theorem VectorSmooth.compact (hu : VectorSmooth T u) (hT : 0 < T)
    (hK : IsCompact K) (h : K ⊆ (range lattice)ᶜ) (m : ℕ) :
    TendstoUniformlyOn (fun t => iteratedFDeriv ℝ m (u t))
      (iteratedFDeriv ℝ m (u T)) (𝓝[<] T) K :=
  compact_terminal (g := fun t => iteratedFDeriv ℝ m (u t)) (hu.2 m) hT hK h


private theorem scale_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {S a : ℝ} {g : ℝ → Point → E}
    (ha : 0 < a) (he : a*S = T)
    (hs : ∀ t ∈ Icc 0 T, ∀ x ∉ range lattice, ContDiffAt ℝ ∞ (g t) x)
    {m : ℕ}
    (hc : ContinuousOn (fun z : ℝ × Point => iteratedFDeriv ℝ m (g z.1) z.2)
      (Icc 0 T ×ˢ (range lattice)ᶜ)) :
    ContinuousOn (fun z : ℝ × Point => iteratedFDeriv ℝ m (a • g (a*z.1)) z.2)
      (Icc 0 S ×ˢ (range lattice)ᶜ) := by
  let p := fun z : ℝ × Point => (a*z.1,z.2)
  have hp : Continuous p := (continuous_const.mul continuous_fst).prodMk continuous_snd
  have hm : MapsTo p (Icc 0 S ×ˢ (range lattice)ᶜ) (Icc 0 T ×ˢ (range lattice)ᶜ) := by
    intro z hz
    exact ⟨⟨mul_nonneg ha.le hz.1.1,(mul_le_mul_of_nonneg_left hz.1.2 ha.le).trans_eq he⟩,hz.2⟩
  apply (continuousOn_const (c := a) |>.smul (hc.comp hp.continuousOn hm)).congr
  intro z hz
  exact iteratedFDeriv_const_smul_apply (a := a)
    ((hs _ (hm hz).1 _ hz.2).of_le (by simp : (m : ℕ∞ω) ≤ ∞))

theorem SpatiallySmooth.scale (hf : SpatiallySmooth T f) {S a : ℝ}
    (ha : 0 < a) (he : a*S = T) :
    SpatiallySmooth S (fun t => a • f (a*t)) :=
  ⟨fun _ ht x hx => (hf.1 _ ⟨mul_nonneg ha.le ht.1,
    (mul_le_mul_of_nonneg_left ht.2 ha.le).trans_eq he⟩ x hx).const_smul a,
    fun m => scale_continuous ha he hf.1 (hf.2 m)⟩

theorem VectorSmooth.scale (hu : VectorSmooth T u) {S a : ℝ}
    (ha : 0 < a) (he : a*S = T) :
    VectorSmooth S (fun t => a • u (a*t)) :=
  ⟨fun _ ht x hx => (hu.1 _ ⟨mul_nonneg ha.le ht.1,
    (mul_le_mul_of_nonneg_left ht.2 ha.le).trans_eq he⟩ x hx).const_smul a,
    fun m => scale_continuous ha he hu.1 (hu.2 m)⟩

theorem SpatiallySmooth.congr (hf : SpatiallySmooth T f) {g : Path} (h : EqOn g f (Icc 0 T)) :
    SpatiallySmooth T g := by
  constructor
  · intro t ht x hx
    rw [h ht]
    exact hf.1 t ht x hx
  intro m
  exact (hf.2 m).congr fun z hz => by rw [h hz.1]

end GsqgSingular.OffCenter
