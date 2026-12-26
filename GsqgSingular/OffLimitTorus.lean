/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitSite
public import Mathlib.Topology.LocalAtTarget

@[expose] public section

/-! # Regularity on the punctured angular torus -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open GsqgSingular.Quotient (Torus descend project)

variable {T : ℝ} {E : Type*} [MetricSpace E] {G : ℝ → Point → E}

set_option maxHeartbeats 1000000

/-- No continuity of the half-open choice of representatives is needed.
The product of the identity and the quotient map remains an open
quotient map after restricting it over the punctured cylinder. -/
theorem descend_cylinder (hc : ContinuousOn G.uncurry (Icc 0 T ×ˢ (range lattice)ᶜ))
    (hp : ∀ t ∈ Icc 0 T, Periodic (G t)) :
    ContinuousOn (fun p : ℝ × Torus => descend (G p.1) p.2)
      (Icc 0 T ×ˢ ({0}ᶜ : Set Torus)) := by
  let q : ℝ × Point → ℝ × Torus := Prod.map id project
  let S := Icc (0:ℝ) T ×ˢ ({0}ᶜ : Set Torus)
  have hq : IsOpenQuotientMap q := IsOpenQuotientMap.id.prodMap Quotient.project_quotient
  have he : q ⁻¹' S = Icc (0:ℝ) T ×ˢ (range lattice)ᶜ := by
    ext p
    change (p.1 ∈ Icc 0 T ∧ project p.2 ≠ 0) ↔ (p.1 ∈ Icc 0 T ∧ p.2 ∉ range lattice)
    rw [Ne,Quotient.project_zero_iff]
  have hh : ContinuousOn (fun p : ℝ × Point => descend (G p.1) (project p.2))
      (q ⁻¹' S) := by
    rw [he]
    exact hc.congr fun p h => Quotient.descend_project (hp _ h.1) p.2
  rw [continuousOn_iff_continuous_domRestrict,← (hq.restrictPreimage S).continuous_comp_iff]
  exact hh.domRestrict

/-- The domain is a compact set in the quotient itself and may cross
any seam of the fundamental square. This holds at every time in the
closed interval. -/
theorem uniform_torus (hc : ContinuousOn G.uncurry (Icc 0 T ×ˢ (range lattice)ᶜ))
    (hp : ∀ t ∈ Icc 0 T, Periodic (G t))
    {K : Set Torus} (hK : IsCompact K) (hk : (0:Torus) ∉ K)
    {t : ℝ} (ht : t ∈ Icc 0 T) :
    TendstoUniformlyOn (fun s => descend (G s)) (descend (G t)) (𝓝[Icc 0 T] t) K := by
  have h : K ⊆ ({0}ᶜ : Set Torus) := by
    intro x hx he
    change x = 0 at he
    exact hk (he ▸ hx)
  let H := fun s => descend (G s)
  have hr : ContinuousOn H.uncurry (Icc 0 T ×ˢ K) :=
    (descend_cylinder hc hp).mono (Set.prod_mono_right h)
  rw [← tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK,
    tendstoLocallyUniformlyOn_iff_forall_tendsto]
  intro x hx
  have h₁ : Tendsto H.uncurry (𝓝[Icc 0 T ×ˢ K] (t,x)) (𝓝 (H t x)) :=
    hr (t,x) ⟨ht,hx⟩
  rw [nhdsWithin_prod_eq] at h₁
  have h₂ : Tendsto (H t) (𝓝[K] x) (𝓝 (H t x)) :=
    (ContinuousOn.uncurry_left t ht hr) x hx
  exact ((h₂.comp tendsto_snd).prodMk_nhds h₁).mono_right (nhds_le_uniformity (H t x))

/-- The one periodic orbit has a single singular point on the torus
for both traces. The derivative fields themselves descend and converge
in the multilinear operator norm, uniformly on compacta. -/
theorem torus_locus {α : ℝ} (ha : 1 < α) (hu : α ≤ 2) (hs : SpatialBreakdownAt α T) :
    ∃ (f : Field) (θ : Path) (u : Velocity) (z : Field) (A M : ℝ),
      PointHistory α T f θ u z A M ∧
      (∀ x : Point, (ContDiffAt ℝ ∞ z x ↔ project x ≠ 0) ∧
        (ContDiffAt ℝ ∞ (u T) x ↔ project x ≠ 0)) ∧
      ∀ m : ℕ,
        let G := fun t => iteratedFDeriv ℝ m (if t < T then θ t else z)
        let V := fun t => iteratedFDeriv ℝ m (u t)
        ContinuousOn (fun p : ℝ × Torus => descend (G p.1) p.2)
          (Icc 0 T ×ˢ ({0}ᶜ : Set Torus)) ∧
        ContinuousOn (fun p : ℝ × Torus => descend (V p.1) p.2)
          (Icc 0 T ×ˢ ({0}ᶜ : Set Torus)) ∧
        ∀ K : Set Torus, IsCompact K → (0:Torus) ∉ K → ∀ t ∈ Icc 0 T,
          TendstoUniformlyOn (fun s => descend (G s)) (descend (G t)) (𝓝[Icc 0 T] t) K ∧
          TendstoUniformlyOn (fun s => descend (V s)) (descend (V t)) (𝓝[Icc 0 T] t) K := by
  obtain ⟨f,θ,u,z,A,M,h,hf,hv,hreg,_⟩ := regular_locus ha hu hs
  refine ⟨f,θ,u,z,A,M,h,?_,?_⟩
  · intro x
    rw [Ne,Quotient.project_zero_iff]
    exact ⟨(hreg x).2.2.1,(hreg x).2.2.2.2.2⟩
  obtain ⟨hterminal,_,_,_,_,_,_,_,_,_,_,hsolution,_⟩ := h
  obtain ⟨_,_,_,_,hpz,_,_,hpu,_⟩ := hterminal
  have hp (t : ℝ) (ht : t ∈ Icc 0 T) :
      Periodic (if t < T then θ t else z) ∧ Periodic (u t) := by
    rcases ht.2.eq_or_lt with he|hlt
    · subst t
      rw [ite_eq_right (lt_irrefl T)]
      exact ⟨hpz,hpu⟩
    rw [ite_eq_left hlt]
    obtain ⟨s,hts,hsT⟩ := exists_between hlt
    have hsol := hsolution s ⟨ht.1.trans_lt hts,hsT⟩
    exact ⟨hsol.periodic t ⟨ht.1,hts.le⟩,hsol.velocityPeriodic t ⟨ht.1,hts.le⟩⟩
  intro m
  let G := fun t => iteratedFDeriv ℝ m (if t < T then θ t else z)
  let V := fun t => iteratedFDeriv ℝ m (u t)
  have h₁ : ∀ t ∈ Icc 0 T, Periodic (G t) :=
    fun t ht => Quotient.periodic_iterated (hp t ht).1 m
  have h₂ : ∀ t ∈ Icc 0 T, Periodic (V t) :=
    fun t ht => Quotient.periodic_iterated (hp t ht).2 m
  exact ⟨descend_cylinder (G := G) (hf.2 m) h₁,descend_cylinder (G := V) (hv.2 m) h₂,
    fun K hK hk t ht => ⟨uniform_torus (G := G) (hf.2 m) h₁ hK hk ht,
      uniform_torus (G := V) (hv.2 m) h₂ hK hk ht⟩⟩

end GsqgSingular.OffCenter
