/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OffLimitVector
public import GsqgSingular.OffLimitVelocity
public import GsqgSingular.StrictPeakLimit

@[expose] public section

/-! # Uniform convergence along the selected subsequence of true solutions -/

noncomputable section
open Filter Set Metric
open scoped ContDiff Topology
namespace GsqgSingular.OffCenter

open SmoothStability SmoothLimit StripLimit

variable {α T β U C M R : ℝ} {A B D : ℝ → ℝ} {J : Set ℝ} {p : Smooth}
    {g : ℕ → Smooth} {φ : ℕ → ℕ} {θ : ℕ → Path} {u : ℕ → Velocity}
    {χ : Path} {v : Velocity} {z : Field}

set_option maxHeartbeats 1600000
set_option maxRecDepth 6500

private theorem preterminal (ha : 1 < α) (hu : α ≤ 2)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hp : Tendsto (g ∘ φ) atTop (𝓝 p))
    (o : StrictPeak.Outcome α T (center p.val) χ v z M A B) {t : ℝ} (ht : t ∈ Ico 0 T) :
    TendstoUniformly (fun n x => θ (φ n) t x - mean p.val) (χ t) atTop := by
  obtain ⟨s,hts,hsT⟩ := exists_between ht.2
  have hs₀ := ht.1.trans_lt hts
  have ht' : t ∈ Icc 0 s := ⟨ht.1,hts.le⟩
  have hsol := o.maximal.solves s hs₀
    (((ENNReal.ofReal_lt_ofReal_iff o.blowup.2.1).mpr hsT).trans_eq o.blowup.2.2.1.symm)
  have h' := Shift.solves_sub_const hsol (-mean p.val)
  rw [show (fun x => center p.val x - -mean p.val) = p.val by
    funext y; simp [center]] at h'
  have hj := fun n => Lifetime.restrict (hs (φ n)) hs₀ hsT.le
  have hlim := (closed_convergence ha hu hp hj h').1
  refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
  filter_upwards [hlim 0 [] ε hε] with n hn x
  obtain ⟨y,hy,k,rfl⟩ := Quotient.exists_cell x
  rw [hsol.periodic t ht' y k,(hj n).periodic t ht' y k,dist_comm,Real.dist_eq]
  have h₁ : |θ (φ n) t y - (χ t y - -mean p.val)| < ε := by
    simpa only [derivative,differential,iteratedDerivWithin_zero] using hn t ht' y hy
  rwa [show θ (φ n) t y - mean p.val - χ t y =
    θ (φ n) t y - (χ t y - -mean p.val) by ring]

/-- The scalar and velocity use one and the same subsequence of actual
closed solutions. The subtracted mean is that of the limiting datum. -/
theorem selected_values (ha : 1 < α) (hu : α ≤ 2)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hp : Tendsto (g ∘ φ) atTop (𝓝 p))
    (o : StrictPeak.Outcome α T (center p.val) χ v z M A B)
    (hb : ∀ n, ScalarBounds T (θ n) J R D)
    (hm : ∀ n, ∀ s ∈ Ico 0 T, ∀ x, ‖u n s x‖ ≤ U)
    (hβ : 0 < β)
    (hh : ∀ n, ∀ s ∈ Ico 0 T, ∀ x y, dist (u n s x) (u n s y) ≤ C * dist x y ^ β) :
    MovingLimit T (fun n t x => θ (φ n) t x - mean p.val) (closeScalar T χ z) ∧
      MovingLimit T (u ∘ φ) v := by
  have hf : MovingLimit T (fun n t x => θ (φ n) t x - mean p.val) (closeScalar T χ z) := by
    refine moving_scalar (fun n => hs (φ n)) (fun n => hb (φ n)) (fun n => hm (φ n))
      (mean p.val) ?_
    intro t ht
    rcases ht.2.eq_or_lt with he | hlt
    · subst t
      rw [show closeScalar T χ z T = z by simp [closeScalar]]
      exact centered_rows ha hu hs hb hm hp o.maximal o.blowup.2.2.1 o.trace
    rw [show closeScalar T χ z t = χ t from ite_eq_left hlt]
    exact preterminal ha hu hs hp o ⟨ht.1,hlt⟩
  have hl (t : ℝ) (ht : t ∈ Icc 0 T) :
      Continuous (closeScalar T χ z t) ∧ VelocityLaw α (closeScalar T χ z t) (v t) := by
    rcases ht.2.eq_or_lt with he | hlt
    · subst t
      rw [show closeScalar T χ z T = z by simp [closeScalar]]
      exact ⟨o.regular.continuous,o.law⟩
    rw [show closeScalar T χ z t = χ t from ite_eq_left hlt]
    obtain ⟨s,hts,hsT⟩ := exists_between hlt
    have hj := o.maximal.solves s (ht.1.trans_lt hts)
      (((ENNReal.ofReal_lt_ofReal_iff o.blowup.2.1).mpr hsT).trans_eq o.blowup.2.2.1.symm)
    exact ⟨(Lifetime.slice hj ⟨ht.1,hts.le⟩).1.continuous,hj.law _ ⟨ht.1,hts.le⟩⟩
  refine ⟨hf,moving_velocity (fun n => Shift.solves_sub_const (hs (φ n)) (mean p.val))
    hβ (fun n => hm (φ n)) (fun n => hh (φ n)) (fun t ht => (hl t ht).1)
    ?_ (fun t ht => (hl t ht).2) hf⟩
  intro t ht
  exact ⟨o.velocity.1.comp_continuous (f := fun x => (t,x))
    (continuous_const.prodMk continuous_id) (fun _ => ⟨ht,trivial⟩),o.velocity.2.1 t ht⟩

/-- All spatial derivatives of the centered scalar and the velocity
converge uniformly on each compact punctured cylinder. -/
theorem selected_derivatives (ha : 1 < α) (hu : α ≤ 2)
    (hs : ∀ n, Solves α (g n).val T (θ n) (u n))
    (hp : Tendsto (g ∘ φ) atTop (𝓝 p))
    (o : StrictPeak.Outcome α T (center p.val) χ v z M A B)
    (hb : ∀ n, ScalarBounds T (θ n) J R D)
    (hm : ∀ n, ∀ s ∈ Ico 0 T, ∀ x, ‖u n s x‖ ≤ U)
    (hβ : 0 < β)
    (hh : ∀ n, ∀ s ∈ Ico 0 T, ∀ x y, dist (u n s x) (u n s y) ≤ C * dist x y ^ β)
    (h₀ : LocalBounds T (fun n t x => θ (φ n) t x - mean p.val))
    (h₁ : LocalBounds T (fun n t x => (u (φ n) t x).1))
    (h₂ : LocalBounds T (fun n t x => (u (φ n) t x).2))
    {K : Set Point} (hK : IsCompact K) (hk : K ⊆ (range lattice)ᶜ) (m : ℕ) :
    TendstoUniformlyOn
      (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (fun x => θ (φ n) w.1 x - mean p.val) w.2)
      (fun w : ℝ × Point => iteratedFDeriv ℝ m (closeScalar T χ z w.1) w.2)
      atTop (Icc 0 T ×ˢ K) ∧
    TendstoUniformlyOn
      (fun n (w : ℝ × Point) => iteratedFDeriv ℝ m (u (φ n) w.1) w.2)
      (fun w : ℝ × Point => iteratedFDeriv ℝ m (v w.1) w.2)
      atTop (Icc 0 T ×ˢ K) := by
  obtain ⟨hθ,hv⟩ := selected_values ha hu hs hp o hb hm hβ hh
  have hj := fun n => Shift.solves_sub_const (hs (φ n)) (mean p.val)
  have hc := hθ.uniform.continuousOn
    (Eventually.frequently (Eventually.of_forall fun n => (hj n).smooth.continuousOn))
  exact ⟨uniform_slab o.blowup.2.1 (fun n => (hj n).smooth) hc hθ.uniform h₀ hK hk m,
    uniform_vector_slab o.blowup.2.1 (fun n => (hj n).velocitySmooth) o.velocity.1
      hv.uniform h₁ h₂ hK hk m⟩

end GsqgSingular.OffCenter
