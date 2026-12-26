/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripTrial
public import GsqgSingular.FirstGraphParity
public import GsqgSingular.TrialDomain
public import GsqgSingular.PacketBudgetCarrier

@[expose] public section

/-!
# Exterior forcing on the first propagator scale
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped (Grid)
open Horizontal.KernelData (Hermitian)
open GraphLevel.ErrorMode (project)
open GraphLevel.ErrorMode.Time (Trace)
open TrialUpdate (Trials box packetRate)
open Filter
open scoped Topology

namespace First

variable {X : Type*} [TopologicalSpace X]
    {p : FirstGraph.Scale} {G : Grid} {ε D : ℝ} {m : ℕ}
    {f : X → Path} {g : X → p.Layer G ε m → p.Layer G ε m}

/-- Properties of the map sent to the first-strip corrector. -/
def Estimates (p : FirstGraph.Scale) (G : Grid) (ε D : ℝ) (m : ℕ)
    (f : X → Path) (g : X → p.Layer G ε m → p.Layer G ε m) : Prop :=
  (∀ z u, ‖u‖ ≤ 1/32 → AnalyticAt ℂ (g z) u ∧ ‖g z u‖ ≤ D) ∧
  (∀ z u v, ‖u‖ ≤ 1/32 → ‖v‖ ≤ 1/32 → ‖g z u - g z v‖ ≤ D * ‖u-v‖) ∧
  (∀ z, ∀ d > 0, ∀ᶠ z' in 𝓝 z, ∀ u, ‖u‖ ≤ 1/32 → ‖g z' u - g z u‖ < d) ∧
  (∀ z u, ‖u‖ ≤ 1/32 → u ∈ p.symmetric (-1) G ε m → g z u ∈ p.symmetric 1 G ε m) ∧
  (∀ z u, ‖u‖ ≤ 1/32 → Hermitian u → Hermitian (g z u) ∧
    Trace p.duration.le u (g z u) (f z) ∧ Trace p.duration.le u (project (g z u)) (f z))

namespace Estimates

variable (h : Estimates p G ε D m f g) {r : ℝ} (hr : r ≤ 1/32)

include h hr
theorem bound (z : X) (u : p.Layer G ε m) (hu : ‖u‖ ≤ r) : ‖g z u‖ ≤ D :=
  (h.1 z u (hu.trans hr)).2

theorem lipschitz (z : X) :
    ∀ u v, ‖u‖ ≤ r → ‖v‖ ≤ r → ‖g z u - g z v‖ ≤ D * ‖u-v‖ :=
  fun u v hu hv => h.2.1 z u v (hu.trans hr) (hv.trans hr)

theorem even (z : X) (u : p.Layer G ε m) (hu : ‖u‖ ≤ r)
    (hs : u ∈ p.symmetric (-1) G ε m) : g z u ∈ p.symmetric 1 G ε m :=
  h.2.2.2.1 z u (hu.trans hr) hs

theorem continuous {v : X → p.Layer G ε m} (hv : Continuous v) (h₀ : ∀ z, ‖v z‖ ≤ r) :
    Continuous fun z => g z (v z) := by
  rw [continuous_iff_continuousAt]
  intro z
  have h₁ := (h.1 z _ ((h₀ z).trans hr)).1.continuousAt.comp (hv.continuousAt (x := z))
  rw [Metric.continuousAt_iff'] at h₁ ⊢
  intro d hd
  filter_upwards [h.2.2.1 z _ (half_pos hd),h₁ _ (half_pos hd)] with w hw he
  rw [dist_eq_norm] at he ⊢
  exact (norm_sub_le_norm_sub_add_norm_sub _ (g z (v w)) _).trans_lt
    ((add_lt_add (hw (v w) ((h₀ w).trans hr)) he).trans_eq (add_halves d))

omit hr in
theorem corrector :
    (∀ z u, ‖u‖ ≤ 1/32 → ‖g z u‖ ≤ D) ∧
    (∀ z u v, ‖u‖ ≤ 1/32 → ‖v‖ ≤ 1/32 → ‖g z u - g z v‖ ≤ D * ‖u-v‖) ∧
    (∀ z u, ‖u‖ ≤ 1/32 → u ∈ p.symmetric (-1) G ε m → g z u ∈ p.symmetric 1 G ε m) ∧
    (∀ u, ‖u‖ ≤ 1/32 → Continuous fun z => g z u) :=
  ⟨h.bound le_rfl,h.lipschitz le_rfl,h.even le_rfl,
    fun _ hu => h.continuous le_rfl continuous_const (fun _ => hu)⟩

end Estimates

variable {α c C l₀ : ℝ}

/-- The forcing fits the squared correction radius for any fixed
polynomial price, in particular the one paid by the first solver. -/
theorem power_bound (ha : 1 < α) (hc : 0 < c) (d : ℝ) :
    ∀ᶠ b : ℝ in atTop, Real.exp (-(7 * packetRate α c * Scales.L b 0)) ≤
      (Scales.L b 0 ^ (-d))^2 := by
  have hr := (TrialUpdate.packetRate_bounds (zero_lt_one.trans ha) hc).1
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop := by
    simpa only [Scales.L_zero] using Real.tendsto_exp_atTop
  filter_upwards [hL.eventually (PacketBudget.power_exp_small 1 0 (-d + -d)
    (by positivity : 0 < 7 * packetRate α c) zero_lt_one)] with b h
  simpa only [Real.rpow_zero,one_mul,neg_mul,Real.rpow_add (Scales.L_pos b 0),sq] using h

theorem inhabited {b δ : ℝ} {K : ℕ → ℝ} (ha : 1 < α)
    (hc : c ≤ 1) (hC : 1 ≤ C) (hd : 0 < δ) (hd' : δ ≤ 1) (hK : ∀ m, 1 ≤ K m) :
    Nonempty (Trials (box b δ K) α b δ c C) :=
  ⟨(fun i => (TrialUpdate.box_nonempty hd hd' hK b i).to_subtype.some,
    fun i => ⟨LayerScale.lower α b δ C i,le_rfl,
      LayerScale.lower_le_upper (zero_lt_one.trans ha) hc hC i⟩)⟩


/-- The only size threshold is chosen before the frequency, the cap
sequence and the number of strips. -/
theorem actual (ha : 1 < α) (hu : α < 2) (hc : 0 < c) (hc' : c ≤ 1)
    (hC : 1 ≤ C) (hl : 0 < l₀) (he : 0 < ε) (he' : ε ≤ 1/10) (l₁ : ℝ) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, ∃ hL : 2 ≤ Scales.L b 0, ∀ l, ∀ h : l ∈ Icc l₀ l₁,
      let L := Scales.L b 0
      let N := FirstScale.waveCount α L
      let δ := l/N
      let p := FirstGraph.Scale.first α hL (hl.trans_le h.1)
      ∃ hn : 0 < N, 0 < δ ∧ δ ≤ 1 ∧ δ*N = l ∧
      ∀ K : ℕ → ℝ, (∀ j, 1 ≤ K j) → ∀ (B : ℝ) (n : ℕ),
        let X := Trials (box b δ K) α b δ c C
        let G : Grid := ⟨N,hn⟩
        let f : X → Path := TrialYoung.initialData ha hu.le B n (1/16)
        let D := Real.exp (-(7 * packetRate α c * L))
        Nonempty X ∧ ∃ g, Estimates p G ε D m
          (fun z t => PeriodicYoung.potential α δ (f z t)) g := by
  have hL : Tendsto (fun b => Scales.L b 0) atTop atTop :=
    by simpa only [Scales.L_zero] using Real.tendsto_exp_atTop
  filter_upwards [hL.eventually_ge_atTop 2,scaled ha hu hc hl he he' l₁ C m] with b hb hs
  refine ⟨hb,?_⟩
  intro l h L N δ p
  obtain ⟨hn,h₀,h₁,h₂,hg⟩ := hs l h
  refine ⟨hn,h₀,h₁,h₂,?_⟩
  intro K hK B n X G f D
  obtain ⟨g,ha',hd,hp,ho,ht⟩ :=
    hg p.W p.time_eq p.omega_eq p.rho_le (box b δ K) B n
  refine ⟨inhabited ha hc' hC h₀ h₁ hK,g,ha',hd,hp,?_,ht⟩
  intro z u hu hr
  obtain ⟨h₃,h₄⟩ := (p.odd_iff (G:=G)).mp hr
  exact (p.even_iff (G:=G)).mpr ⟨(ht z u hu h₃).1,fun t => ho z u hu t (h₄ t)⟩

end First
end GsqgSingular.YoungStrip

