/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OffMask
public import GsqgSingular.OffPassive
public import GsqgSingular.GlobalEnergyMargin

@[expose] public section

/-! # All derivatives of the exterior drift on each finite prefix -/

noncomputable section
open Set Filter Metric
open scoped Topology ContDiff
namespace GsqgSingular.OffCenter

open Synthesis SmoothLimit
open SmoothStability (Smooth)

variable {α S r M : ℝ} {q : StripLimit.Profile} {a : StripLimit.Amplitude}
  {θ : ℕ → Path} {u : ℕ → Velocity} {f : ℕ → Smooth} {n i : ℕ} {t : ℝ}

set_option maxHeartbeats 1700000
set_option maxRecDepth 6500

/-- Velocity splitting uses the actual law at all frequencies,
including the constant mode. -/
theorem front_velocity (hu : α < 2)
    (hs : ∀ n, Solves α (f n).val S (θ n) (u n)) (he : StripLimit.Expansion S a q θ)
    (hn : i ≤ n) (ht : t ∈ Icc 0 S) :
    u n t = velocity α (front a q i n t) + velocity α (rest a q i θ n t) := by
  have hθ := Lifetime.slice (hs n) ht
  have hfront := front_periodic he hn ht
  have hrest := rest_periodic he hn ht hθ
  trans velocity α (θ n t)
  · exact FourierUnique.velocity_unique (EnergyUnique.velocity_slice (hs n) ht).continuous
      (velocity_smooth hu.le hθ).continuous ((hs n).velocityPeriodic t ht)
      (velocity_periodic α _) ((hs n).law t ht) (velocity_law hu.le hθ)
  exact (congrArg (velocity α) (split_at a q i θ n t)).trans
    (GlobalEnergy.velocity_sum_two hu.le hfront hrest)

/-- The very same truncated kernel is used throughout the time interval
and for every admissible row length. -/
def frontDrift (α r : ℝ) (a : StripLimit.Amplitude) (q : StripLimit.Profile)
    (i : ℕ) (θ : ℕ → Path) (n : ℕ) : Velocity :=
  fun t => smoothExterior α r (rest a q i θ n t)

/-- The only places where the vector field is changed are places where
the transported scalar has zero spatial differential. -/
theorem frontDrift.transport (ha : 1 < α) (hu : α < 2) (hr : 0 < r)
    (hs : ∀ n, Solves α (f n).val S (θ n) (u n)) (he : StripLimit.Expansion S a q θ)
    (hn : i ≤ n) (ht : t ∈ Icc 0 S)
    (hgap : ∀ x, fderiv ℝ (front a q i n t) x ≠ 0 →
      ∀ y ∈ closedBall x (4*r), rest a q i θ n t y = 0)
    (hp : Carried S (u n) (front a q i n)) (x : Point) :
    HasDerivWithinAt (fun s => front a q i n s x)
      (-(fderiv ℝ (front a q i n t) x
        (velocity α (front a q i n t) x + frontDrift α r a q i θ n t x))) (Icc 0 S) t := by
  have ht' := hp.2 t ht x
  by_cases hx : fderiv ℝ (front a q i n t) x = 0
  · rw [hx] at ht' ⊢
    exact ht'
  have hrest := rest_periodic he hn ht (Lifetime.slice (hs n) ht)
  have h₀ := hgap x hx x (mem_closedBall_self (by positivity))
  have heq : frontDrift α r a q i θ n t x = velocity α (rest a q i θ n t) x :=
    (smoothExterior_near ha hu hr hrest (fun y hy => (hgap x hx y hy).trans h₀.symm)).eq_of_nhds
  rw [heq]
  rw [front_velocity hu hs he hn ht,Pi.add_apply] at ht'
  exact ht'

theorem frontDrift.uniform (ha : 1 < α) (hu : α < 2) (hr : 0 < r)
    (hs : ∀ n, Solves α (f n).val S (θ n) (u n)) (he : StripLimit.Expansion S a q θ)
    (i : ℕ) (hb : ∀ n, i ≤ n → ∀ t ∈ Icc 0 S, ∀ z, |rest a q i θ n t z| ≤ M) :
    (∀ n ≥ i, ∀ t ∈ Icc 0 S, ContDiff ℝ ∞ (frontDrift α r a q i θ n t) ∧
      Periodic (frontDrift α r a q i θ n t) ∧
      FourierDeriv.divergence (frontDrift α r a q i θ n t) = 0) ∧
    ∀ m, VectorBound (Ici i) (Icc 0 S) (frontDrift α r a q i θ) m := by
  obtain ⟨C,_,hc⟩ := smoothExterior_gevrey ha hu
  have hall (n : ℕ) (hn : i ≤ n) (t : ℝ) (ht : t ∈ Icc 0 S) :=
    let hp := rest_periodic he hn ht (Lifetime.slice (hs n) ht)
    hc r hr _ hp.2 hp.1.continuous.measurable M (hb n hn t ht)
  refine ⟨?_,?_⟩
  · intro n hn t ht
    obtain ⟨hV,hP,hd,_⟩ := hall n hn t ht
    exact ⟨hV,hP,hd⟩
  intro m
  let D : ℕ → ℝ := fun j => farCost α C r j * M
  obtain ⟨B,hB⟩ := ((Finset.range (m+1)).finite_toSet.image D).bddAbove
  have hbound (w : List Bool) (hw : w.length ≤ m) : D w.length ≤ B :=
    hB ⟨w.length,Finset.mem_range.mpr (Nat.lt_succ_of_le hw),rfl⟩
  refine ⟨⟨B,?_⟩,⟨B,?_⟩⟩
  · intro n hn t ht w hw x _
    obtain ⟨hV,_,_,hd⟩ := hall n hn t ht
    exact (word_le_frechet hV.fst w x).trans ((hd w.length x false).trans (hbound w hw))
  intro n hn t ht w hw x _
  obtain ⟨hV,_,_,hd⟩ := hall n hn t ht
  exact (word_le_frechet hV.snd w x).trans ((hd w.length x true).trans (hbound w hw))

/-- The constants at all orders are uniform in time and row length,
with the single separation radius chosen after the prefix index. -/
theorem advected_front_solenoidal (ha : 1 < α) (hu : α < 2)
    (hs : ∀ n, Solves α (f n).val S (θ n) (u n)) (he : StripLimit.Expansion S a q θ)
    (hgap : Separation S q) (i : ℕ)
    (hpass : ∀ n, Carried S (u n) (front a q i n))
    (hb : ∀ n, i ≤ n → ∀ t ∈ Icc 0 S, ∀ z, |rest a q i θ n t z| ≤ M) :
    ∃ V : ℕ → Velocity,
      (∀ n ∈ Ici i, Advected α S (front a q i n) (V n)) ∧
      (∀ n ∈ Ici i, ∀ t ∈ Icc 0 S, FourierDeriv.divergence (V n t) = 0) ∧
      ∀ m, VectorBound (Ici i) (Icc 0 S) V m := by
  obtain ⟨r,hr,_,hsep⟩ := hgap.split he i
  obtain ⟨hreg,hbound⟩ := frontDrift.uniform ha hu hr hs he i hb
  refine ⟨frontDrift α r a q i θ,?_,fun n hn t ht => (hreg n hn t ht).2.2,hbound⟩
  intro n hn
  refine ⟨(hpass n).1,?_⟩
  intro t ht
  obtain ⟨hV,hP,_⟩ := hreg n hn t ht
  exact ⟨hV,hP,frontDrift.transport ha hu hr hs he hn ht (hsep n hn t ht) (hpass n)⟩

/-- Input to the propagation estimate for the actual finite histories. -/
theorem advected_front (ha : 1 < α) (hu : α < 2)
    (hs : ∀ n, Solves α (f n).val S (θ n) (u n)) (he : StripLimit.Expansion S a q θ)
    (hgap : Separation S q) (i : ℕ)
    (hpass : ∀ n, Carried S (u n) (front a q i n))
    {M : ℝ} (_hm : 0 ≤ M)
    (hb : ∀ n, i ≤ n → ∀ t ∈ Icc 0 S, ∀ z, |rest a q i θ n t z| ≤ M) :
    ∃ V : ℕ → Velocity,
      (∀ n ∈ Ici i, Advected α S (front a q i n) (V n)) ∧
      ∀ m, VectorBound (Ici i) (Icc 0 S) V m := by
  obtain ⟨V,hV,_,hB⟩ := advected_front_solenoidal ha hu hs he hgap i hpass hb
  exact ⟨V,hV,hB⟩

end GsqgSingular.OffCenter
