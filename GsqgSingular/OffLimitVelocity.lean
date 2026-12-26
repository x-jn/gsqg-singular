/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitValues

@[expose] public section

/-! # Uniform convergence of the finite velocities on the closed slab -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open SmoothTrace

variable {α T β M C : ℝ} {θ : ℕ → Path} {u : ℕ → Velocity}
    {g : ℕ → Field} {f : Path} {v : Velocity}

set_option maxHeartbeats 800000

private theorem compact_modes {ι : Type*} {l : Filter ι} [l.NeBot]
    {p : Field} {q : ι → Field} (hβ : 0 < β)
    (hp : Continuous p) (hper : Periodic p)
    (hc : ∀ᶠ i in l, Continuous (q i))
    (hb : ∀ᶠ i in l, Periodic (q i) ∧ (∀ x, ‖q i x‖ ≤ M) ∧
      ∀ x y, dist (q i x) (q i y) ≤ C * dist x y ^ β)
    (hk : ∀ k, Tendsto (fun i => fourier (q i) k) l (𝓝 (fourier p k))) :
    TendstoUniformly q p l := by
  obtain ⟨w,hw,hpw,hq⟩ := uniform_of_fourier hβ hc hb (fun k => ⟨_,hk k⟩)
  have he : w = p := FourierUnique.fourier_injective hw hp hpw hper
    (fun k => tendsto_nhds_unique (fourier_uniform hq hw hc k) (hk k))
  rwa [he] at hq

private theorem closed_velocity (hs : ∀ n, Solves α (g n) T (θ n) (u n))
    (hb : ∀ n, ∀ s ∈ Ico 0 T, ∀ x, ‖u n s x‖ ≤ M)
    (hh : ∀ n, ∀ s ∈ Ico 0 T, ∀ x y, dist (u n s x) (u n s y) ≤ C * dist x y ^ β)
    (n : ℕ) {t : ℝ} (ht : t ∈ Icc 0 T) :
    (∀ x, ‖u n t x‖ ≤ M) ∧
      ∀ x y, dist (u n t x) (u n t y) ≤ C * dist x y ^ β := by
  rcases ht.2.eq_or_lt with he|hlt
  · subst t
    have hi : ∀ᶠ s in 𝓝[<] T, s ∈ Ico 0 T := Ico_mem_nhdsLT (hs n).positive
    have hlim := at_spatial_point (τ := id) (hs n).velocitySmooth.continuousOn ht
      (tendsto_id.mono_left nhdsWithin_le_nhds) (hi.mono fun _ h => Ico_subset_Icc_self h)
    exact ⟨fun x => le_of_tendsto (hlim x).norm (hi.mono fun s h => hb n s h x),
      fun x y => le_of_tendsto ((hlim x).dist (hlim y)) (hi.mono fun s h => hh n s h x y)⟩
  exact ⟨hb n t ⟨ht.1,hlt⟩,hh n t ⟨ht.1,hlt⟩⟩

/-- The multiplier law is applied one Fourier coefficient at a time.
The Hölder modulus is required only in space, for one positive exponent,
and the bounds need only hold strictly before the terminal face. -/
theorem moving_velocity (hs : ∀ n, Solves α (g n) T (θ n) (u n))
    (hβ : 0 < β) (hb : ∀ n, ∀ s ∈ Ico 0 T, ∀ x, ‖u n s x‖ ≤ M)
    (hh : ∀ n, ∀ s ∈ Ico 0 T, ∀ x y, dist (u n s x) (u n s y) ≤ C * dist x y ^ β)
    (hc : ∀ t ∈ Icc 0 T, Continuous (f t))
    (hv : ∀ t ∈ Icc 0 T, Continuous (v t) ∧ Periodic (v t))
    (hl : ∀ t ∈ Icc 0 T, VelocityLaw α (f t) (v t))
    (hp : MovingLimit T θ f) : MovingLimit T u v := by
  intro t ht
  let l : Filter (ℕ × ℝ) := atTop ×ˢ 𝓝[Icc 0 T] t
  have hn : (𝓝[Icc 0 T] t).NeBot := nhdsWithin_neBot_of_mem ht
  have hi : ∀ᶠ p in l, p.2 ∈ Icc 0 T := tendsto_snd.eventually self_mem_nhdsWithin
  let w := fun p : ℕ × ℝ => u p.1 p.2
  have hw : ∀ᶠ p in l, Continuous (w p) ∧ Periodic (w p) ∧
      (∀ x, ‖w p x‖ ≤ M) ∧ ∀ x y, dist (w p x) (w p y) ≤ C * dist x y ^ β :=
    hi.mono fun p h => ⟨(EnergyUnique.velocity_slice (hs p.1) h).continuous,
      (hs p.1).velocityPeriodic _ h,closed_velocity hs hb hh p.1 h⟩
  have hk (k : Mode) : Tendsto (fun p => fourier (θ p.1 p.2) k) l (𝓝 (fourier (f t) k)) :=
    fourier_uniform (hp t ht) (hc t ht)
      (hi.mono fun p h => (Lifetime.slice (hs p.1) h).1.continuous) k
  have h₁ : TendstoUniformly (fun p x => (w p x).1) (fun x => (v t x).1) l := by
    refine compact_modes (C := C) (M := M) hβ (hv t ht).1.fst
      (fun x k => congrArg Prod.fst ((hv t ht).2 x k)) (hw.mono fun _ h => h.1.fst) ?_ ?_
    · filter_upwards [hw] with p h
      exact ⟨fun x k => congrArg Prod.fst (h.2.1 x k),
        fun x => (norm_fst_le _).trans (h.2.2.1 x),
        fun x y => (le_max_left _ (dist (w p x).2 (w p y).2)).trans (h.2.2.2 x y)⟩
    intro k
    rw [(hl t ht k).1]
    exact ((hk k).const_mul _).congr' (hi.mono fun p h => ((hs p.1).law _ h k).1.symm)
  have h₂ : TendstoUniformly (fun p x => (w p x).2) (fun x => (v t x).2) l := by
    refine compact_modes (C := C) (M := M) hβ (hv t ht).1.snd
      (fun x k => congrArg Prod.snd ((hv t ht).2 x k)) (hw.mono fun _ h => h.1.snd) ?_ ?_
    · filter_upwards [hw] with p h
      exact ⟨fun x k => congrArg Prod.snd (h.2.1 x k),
        fun x => (norm_snd_le _).trans (h.2.2.1 x),
        fun x y => (le_max_right (dist (w p x).1 (w p y).1) _).trans (h.2.2.2 x y)⟩
    intro k
    rw [(hl t ht k).2]
    exact ((hk k).const_mul _).congr' (hi.mono fun p h => ((hs p.1).law _ h k).2.symm)
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [Metric.tendstoUniformly_iff.mp h₁ ε hε,
    Metric.tendstoUniformly_iff.mp h₂ ε hε] with p hp₁ hp₂ x
  exact max_lt (hp₁ x) (hp₂ x)

end GsqgSingular.OffCenter
