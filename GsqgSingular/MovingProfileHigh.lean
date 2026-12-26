/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileThreshold
public import GsqgSingular.EarlyEnergyUpgrade

@[expose] public section

/-!
# Higher trial jets for the same early solution

For the estimate at a given order we construct an auxiliary solution
using that order of differentiability of the data. Characteristic
uniqueness identifies this solution with the original one on the
whole early interval. The order and the bound on the slow profile
can change without changing the velocity or the prescribed trace.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile
open EarlyEnergy
open TrialInitial (Bounded High)
open StripMollify (Slice)
open StripTimes (epsilon)

variable {a : Parameters} {j k : ℕ} {l : ℝ} {W Wb : Path} {O Y : Velocity} {g : Field}

abbrev Datum (a : Parameters) (j : ℕ) (l : ℝ) :=
  FrameData (a.tune j) a.H a.lo a.hi l

/-- Thresholds depend on the fixed slow constants and the delay r at
each order. Only data above the corresponding threshold are needed. -/
theorem early_high (a : Parameters) (D V r : ℕ → ℝ) :
    ∃ H : ℕ → ℝ, Monotone H ∧ (∀ k, r k ≤ H k) ∧
      ∀ {j : ℕ} {l : ℝ} (d : Datum a j l) (Wb : Path) (O Y : Velocity)
        (g : Field) (W : Path),
        (d.stream Wb O Y).Solution (a.tune j) l d.S g W →
        (∀ k, H k ≤ l → (d.stream Wb O Y).Physical
          ((a.adjust (D k) (V k)).tune k) l d.S g) →
        High l H (fun k => 2^k*(1+max a.D (D k))) (W 0) := by
  obtain ⟨H,hH,hR,hP⟩ := threshold (fun k => upgrade a k (D k) (V k)) r
  refine ⟨H,hH,hR,?_⟩
  intro j l d Wb O Y g W hw hp
  refine high_derived (D := fun k => max a.D (D k)) hH (fun _ => le_rfl) ?_
  intro k hk
  obtain ⟨_,hu⟩ := hP k l hk (d.reindex k (D k) (V k)) Wb O Y g W j (hp k hk) hw
  have h₀ := left_mem_Icc.mpr d.time.1
  have hlev : k+2 ≤ ((a.adjust (D k) (V k)).tune k).m := by
    have := (a.adjust (D k) (V k)).reserve k
    omega
  have hc := hu.control.uniform _ h₀ k hlev
  have hc' := cb_lower ((hp k hk).slow_cb h₀)
    (show k ≤ ((a.adjust (D k) (V k)).tune k).m+1 by omega)
  exact bounded_sum (f := W 0) (g := Wb 0) hc hc' (fun _ _ => le_rfl)

theorem early_nine (d : Datum a 8 l)
    (hp : (d.stream Wb O Y).Physical (a.tune 8) l d.S g)
    (he : (d.stream Wb O Y).EarlyBounds (a.tune 8) l d.S W 8)
    (D : ℕ → ℝ) :
    Bounded 9 (W 0) (fun k => 2^k*(1+max a.D (D k))) := by
  have h₀ := left_mem_Icc.mpr d.time.1
  have h₁ := he.control.uniform _ h₀ 9 (by change _ ≤ (11:ℕ); omega)
  have h₂ := cb_lower (hp.slow_cb h₀) (show 9 ≤ (a.tune 8).m+1 from by change 9 ≤ (12:ℕ); decide)
  exact initial_bound (f := W 0) (g := Wb 0) (D := a.D) h₁ h₂ le_rfl le_rfl le_rfl
    (fun k _ => mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (le_max_left _ _)) (by positivity))

theorem early_low (d : Datum a 8 l)
    (hp : (d.stream Wb O Y).Physical (a.tune 8) l d.S g)
    (hw : (d.stream Wb O Y).Solution (a.tune 8) l d.S g W)
    (he : (d.stream Wb O Y).EarlyBounds (a.tune 8) l d.S W 8) :
    (∀ t ∈ Icc 0 d.S, Slice (W t)) ∧
      (∀ t ∈ Icc 0 d.S, ContDiff ℝ (4:ℕ) (W t)) ∧
      ∀ t ∈ Icc 0 d.S, ∀ z, ‖fderiv ℝ (W t) z‖ ≤ 2*(1+a.D) := by
  refine ⟨fun _ ht => early_slice hw.range hw.profile hw.even he.margins ht,
    fun _ ht => (hw.profile.1 _ ht).of_le ?_,?_⟩
  · exact_mod_cast (show 4 ≤ (a.tune 8).m+1 from by change 4 ≤ (12:ℕ); decide)
  intro t ht
  exact gradient_sum (f := W t) (g := Wb t) (he.control.uniform _ ht 1 (by change _ ≤ (11:ℕ); omega))
    (cb_lower (hp.slow_cb ht) (show 1 ≤ (a.tune 8).m+1 from by change 1 ≤ (12:ℕ); decide)) le_rfl

end GsqgSingular.MovingProfile
end
