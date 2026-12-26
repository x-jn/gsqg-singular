/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.GraphLevelBoundedStep
public import GsqgSingular.GraphLevelPeriodic

@[expose] public section

/-!
# Uniform continuity in the spatial derivative norm

Periodicity passes to derivatives within the bands, including endpoints.
Thus a compact horizontal cell suffices for all spatial derivatives.
-/

noncomputable section
open Set Filter
open scoped Pointwise Topology
namespace GsqgSingular.GraphLevel.Estimates

set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 550000

variable {ε P : ℝ} {m : ℕ} {X : Type*} [TopologicalSpace X]

theorem domain_translate (ε P : ℝ) : ((P,0) : Point) +ᵥ domain ε = domain ε := by
  ext z
  constructor
  · rintro ⟨p,hp,rfl⟩
    exact ⟨trivial,show 0 + p.2 ∈ bands ε by rw [zero_add]; exact hp.2⟩
  · intro hz
    refine ⟨z-((P,0) : Point),⟨trivial,?_⟩,?_⟩
    · change z.2 - 0 ∈ bands ε
      rw [sub_zero]
      exact hz.2
    · change (P,0) + (z-((P,0) : Point)) = z
      rw [add_comm,sub_add_cancel]

theorem iterated_periodic {f : Field}
    (h : ∀ y ∈ bands ε, Function.Periodic (fun x => f (x,y)) P)
    (m : ℕ) {y : ℝ} (hy : y ∈ bands ε) :
    Function.Periodic (fun x => iteratedFDerivWithin ℝ m f (domain ε) (x,y)) P := by
  have he : EqOn (fun z => f (z + (P,0))) f (domain ε) := by
    rintro ⟨x,y⟩ hz
    simpa only [Prod.mk_add_mk,add_zero] using h y hz.2 x
  intro x
  have hd := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (f := f)
    (s := domain ε) m (P,0) (x,y)
  rw [domain_translate,iteratedFDerivWithin_congr he (show (x,y) ∈ domain ε
    from ⟨trivial,hy⟩) m] at hd
  simpa only [Prod.mk_add_mk,add_zero] using hd.symm

abbrev Cell (ε P : ℝ) := Icc (-(P/2)) (P/2) × bands ε

private theorem compact_uniform {Z F : Type*} [TopologicalSpace Z] [CompactSpace Z]
    [PseudoMetricSpace F] (A : C(X × Z,F)) (i : X) (d : ℝ) (hd : 0 < d) :
    ∀ᶠ b in 𝓝 i, ∀ q : Z, dist (A.curry b q) (A.curry i q) ≤ d := by
  have ha : ∀ᶠ b in 𝓝 i, dist (A.curry b) (A.curry i) < d :=
    (Metric.continuousAt_iff' (f := fun b => A.curry b) (b := i)).mp
      A.curry.continuous.continuousAt d hd
  filter_upwards [ha] with b hb
  exact fun q => (ContinuousMap.dist_apply_le_dist (f := A.curry b) (g := A.curry i) q).trans
    (le_of_lt hb)

theorem uniform_jets {Y : Type*} [TopologicalSpace Y] [CompactSpace Y]
    {f : X → Y → Field} (he : 0 < ε) (hp : 0 < P)
    (hf : ∀ i t, ContDiffOn ℝ m (f i t) (domain ε))
    (hper : ∀ i t, ∀ y ∈ bands ε, Function.Periodic (fun x => f i t (x,y)) P)
    (hc : ∀ j ≤ m, Continuous (fun q : X × Y × Cell ε P =>
      iteratedFDerivWithin ℝ j (f q.1 q.2.1) (domain ε) (q.2.2.1,q.2.2.2))) (i : X)
    (d : ℝ) (hd : 0 < d) : ∀ᶠ b in 𝓝 i, ∀ t, Bounded (domain ε) m d (f b t - f i t) := by
  let _ : CompactSpace (bands ε) :=
    isCompact_iff_compactSpace.mp (isCompact_Icc.union isCompact_Icc)
  have h (j : Fin (m+1)) : ∀ᶠ b in 𝓝 i, ∀ t, ∀ z ∈ domain ε,
      ‖iteratedFDerivWithin ℝ j.val (f b t - f i t) (domain ε) z‖ ≤ d := by
    have hj := Nat.le_of_lt_succ j.isLt
    let A := (⟨_,hc j.val hj⟩ : C(X × Y × Cell ε P, _))
    filter_upwards [compact_uniform A i d hd] with b hb
    rintro t ⟨x,y⟩ hz
    let x' : Icc (-(P/2)) (P/2) := ⟨center hp x,abs_le.mp (abs_center hp x)⟩
    have hx (c : X) : A.curry c (t,x',⟨y,hz.2⟩) =
        iteratedFDerivWithin ℝ j.val (f c t) (domain ε) (x,y) := by
      obtain ⟨l,hl⟩ := center_translates hp x
      have ht := (iterated_periodic (hper c t) j.val hz.2).zsmul l (x-l • P)
      rw [sub_add_cancel,hl] at ht
      exact ht.symm
    have hu : UniqueDiffOn ℝ (domain ε) := uniqueDiffOn_univ.prod (unique_bands he)
    have h₀ (c : X) : ContDiffOn ℝ j.val (f c t) (domain ε) :=
      (hf c t).of_le (by exact_mod_cast hj)
    have h₁ := hb (t,x',⟨y,hz.2⟩)
    rw [iteratedFDerivWithin_sub_apply (h₀ b _ hz) (h₀ i _ hz) hu hz]
    rwa [hx,hx,dist_eq_norm] at h₁
  filter_upwards [Filter.eventually_all.mpr h] with b hb
  exact fun t => ⟨(hf b t).sub (hf i t),fun j hj => hb ⟨j,Nat.lt_succ_of_le hj⟩ t⟩

end GsqgSingular.GraphLevel.Estimates
