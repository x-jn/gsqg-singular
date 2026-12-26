/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareGlueTrial
public import GsqgSingular.EarlyEnergyJoined

@[expose] public section

/-!
# Realization by the selected slow background and the projected old field
-/

noncomputable section
open Set Real Filter
open scoped ContDiff
namespace GsqgSingular.BareGlue
open Scales FrameChain LayerScale Causal.Observed
open EarlyProfile (Transport Spatial affine background)
open BareTangent (barePath recoveredEstimate)
open EarlyEnergy (Cb Tuning Stream FrameData OnTrial project)
open EarlyEnergy.FrameData (measured sourcePath)
open UniformDecay (time)
open RecoveryEnergy (Matched Plateaus stretch span outerVelocity)
open TrialUpdate (Domain)

variable {p : Tuning} {b c C C₀ C' lo hi first B S t τ e A : ℝ} {i n m l : ℕ}
  {K : ℕ → ℝ} {z : Domain p.α b first c C K} {y : ℕ → Stage b}
  {Y : Domain p.α b first c C K → Stage b}
  {P : C(Domain p.α b first c C K × Icc 0 (T b), PreparedOld.Input p.α C₀ (L b i))}
  {Wb θ : Path} {d : FrameData p C lo hi (L b i)} {φ : ℝ → ℝ}
  {X : ℝ → PreparedOld.Input p.α C₀ (L b i)}
  {v : Stage b} {V : Velocity}

theorem close_old (hl : p.C = l) (h : d.Whole X θ)
    (ht : t ∈ Icc 0 d.T) (hv : ContDiff ℝ ∞ (V t)) (hc : d.Close X V 8 t) :
    old_strip p.α b i l (V t) ((d.packet X θ Wb).O t) := by
  have he := h.comparison (Wb := Wb) ht hv hc
  intro x hx hy
  rw [← EarlyEnergy.FrameData.mass_eq hl b i,Prod.norm_def,Real.norm_eq_abs,
    Real.norm_eq_abs]
  exact max_le ((he.old x hx hy false).bound [] (Nat.zero_le _))
    ((he.old x hx hy true).bound [] (Nat.zero_le _))

theorem fitted_reference (hd : d.Fitted v) (h : (d.packet X θ Wb).Slow p (L b i) d.T) :
    Transport (T b) (reference p.α b i v Wb (d.packet X θ Wb).O) Wb := by
  have hν : (d.packet X θ Wb).ν = v.speed p.α i :=
    funext (hd.rate (A := X) (θ := θ) (Wb := Wb))
  have hh : Transport d.T (affine (TimeChange.longitudinal d.F) (TimeChange.transverse d.F) +
      background p.α (cutoff p.α b i) (d.packet X θ Wb).ν Wb (d.packet X θ Wb).O) Wb :=
    h.slowEq
  rw [hd.chi,hd.shear,hν,hd.time] at hh
  exact hh

theorem fitted_track (hd : d.Fitted v) (h : d.Whole X θ)
    (hs : (d.packet X θ Wb).Slow p (L b i) d.T) (hS : S ≤ T b) (h₀ : 0 < S)
    (hM : ContinuousOn v.M (Icc 0 S)) :
    Track S 6 Wb (time S Wb) := by
  have hO : Spatial d.T 6 (d.packet X θ Wb).O :=
    spatial_mono h.old.physical.old (p.order.trans (Nat.le_succ _))
  have hW : Spatial d.T 7 Wb := spatial_mono hs.slow (by have := p.order; omega)
  rw [hd.time] at hO hW
  exact reference_track p.lower p.upper h₀ hS hM hO hW (fitted_reference hd hs)

theorem bound_at_scale {f : Field} (hf : Cb 40 f A) (h : A ≤ Q b (i+1)) :
    Cb 40 f (Q b (i+1)) :=
  ⟨hf.reg,(Q_pos b (i+1)).le,fun u hu x => (hf.bound u hu x).trans h⟩

theorem projected_old
    (h : OnTrial p.lower p.upper p.C C' B n i m Y P) (hd : d.Fitted (Y z))
    (hm : 8 ≤ m) (hl : p.C = l) (h₀ : d.Whole (project P z) θ)
    (hy : y i = Y z) (hg : Growth b c C' n (lengths y)) (hz : Matched n z y)
    (hi : i < n) (hS : S ≤ T b) (hpl : Plateaus p.lower p.upper B S n z y)
    (hM : EqOn (y i).M (matrix p.lower p.upper.le B (T_pos b) n z i) (Icc 0 S))
    (ht : t ∈ Icc 0 S) :
    old_strip p.α b i l
      ((y i).F.residual (w b i) (outerVelocity p.lower p.upper B n z y i) t)
      ((d.packet (project P z) θ Wb).O t) := by
  have ht' := Icc_subset_Icc_right hS ht
  have ht'' : t ∈ Icc 0 d.T := by rw [hd.time]; exact ht'
  have hc := h.close h₀ hd hm hy hg hz hS hpl hM ht
  have hV : measured p B n z (fun _ => Y z) i = measured p B n z y i := by
    rw [← hy]
    rfl
  rw [hV] at hc
  exact close_old (Wb := Wb) (V := measured p B n z y i) hl h₀ ht''
    (EarlyEnergy.FrameData.measured_smooth p B n z y hi.le ht') hc

set_option maxHeartbeats 1300000 in
theorem eventually_prepared_full (p : Tuning) (hc : 0 < c) (hφ : Band.Bump e φ)
    (he : e ≤ 1/10) (hl : p.C = l) (hl' : 8 ≤ l) (C C' floor A : ℝ) :
    ∀ᶠ b : ℝ in atTop,
      ∀ {C₀ lo hi first B S τ : ℝ} {i n m : ℕ} {K : ℕ → ℝ}
        {z : Domain p.α b first c C K} {y : ℕ → Stage b}
        {Y : Domain p.α b first c C K → Stage b}
        {P : C(Domain p.α b first c C K × Icc 0 (T b), PreparedOld.Input p.α C₀ (L b i))}
        {Wb θ : Path} {d : FrameData p C lo hi (L b i)},
        OnTrial p.lower p.upper p.C C' B n i m Y P → d.Fitted (Y z) → 8 ≤ m →
        d.Whole (project P z) θ → (d.packet (project P z) θ Wb).Slow p (L b i) d.T →
        Wb 0 = (fun x => Band.b φ x.2) → (∀ t ∈ Icc 0 d.T, Cb 40 (Wb t) A) →
        (Y z).admissible c C τ i →
        0 < first → first ≤ 1 → L b 0 ^ (-floor) ≤ first ^ p.α →
        y i = Y z → Growth b c C' n (lengths y) → Matched n z y →
        ∀ (hi : i < n) (hS : S ∈ Ioc 0 (T b)),
        Plateaus p.lower p.upper B S n z y →
        EqOn (y i).M (matrix p.lower p.upper.le B (T_pos b) n z i) (Icc 0 S) →
        recoveredEstimate p.lower p.upper φ l B n z y hi.le hS.1 hS.2 →
        ∀ t ∈ Icc 0 S,
          JetBound (4*frameRadius p.α b i) 12
            ((barePath p.lower p.upper φ l B n z y hi.le hS.1 hS.2 t ∘
              (Y z).F.A (w b i) t) - Wb t) (exp (-15000 * Q b (i+1)^l)) := by
  filter_upwards [eventually_central p.lower p.upper hc hφ he hl' C C' floor,
    OldField.eventually_Q A] with b hmain hA
  intro C₀ lo hi first B S τ i n m K z y Y P Wb θ d h hd hm h₀ hslow hzero hreg had
    hf hf' hfloor hy hg hz hi' hS hpl hM hbare t ht

  have hd' : d.Fitted (y i) := by rw [hy]; exact hd
  have had' : (y i).admissible c C τ i := by rw [hy]; exact had
  have hs' {t : ℝ} (ht : t ∈ Icc 0 S) : t ∈ Icc 0 d.T := by
    rw [hd.time]
    exact Icc_subset_Icc_right hS.2 ht
  have htrack := fitted_track hd' h₀ hslow hS.2 hS.1
    (BareTangent.matrix_regular (hu := p.upper) hS.2 hM)
  rw [← hy]
  exact hmain hbare hf hf' hfloor hg hz hpl hi' had' hM htrack
    (fitted_reference hd' hslow) hzero
    (fun s hs => bound_at_scale (b := b) (i := i) (hreg s (hs' hs)) (hA (i+1)))
    (fun s hs => hslow.slowOne s (hs' hs))
    (fun s hs => hslow.slowZero s (hs' hs))
    (fun _ hs => projected_old (Wb := Wb) h hd hm hl h₀ hy hg hz hi' hS.2 hpl hM hs) t ht

set_option maxHeartbeats 1300000 in
theorem eventually_prepared (p : Tuning) (hc : 0 < c) (hφ : Band.Bump e φ)
    (he : e ≤ 1/10) (hl : p.C = l) (hl' : 8 ≤ l) (C C' floor A : ℝ) :
    ∀ᶠ b : ℝ in atTop,
      ∀ {C₀ lo hi first B S τ : ℝ} {i n m : ℕ} {K : ℕ → ℝ}
        {z : Domain p.α b first c C K} {y : ℕ → Stage b}
        {Y : Domain p.α b first c C K → Stage b}
        {P : C(Domain p.α b first c C K × Icc 0 (T b), PreparedOld.Input p.α C₀ (L b i))}
        {Wb θ : Path} {d : FrameData p C lo hi (L b i)},
        OnTrial p.lower p.upper p.C C' B n i m Y P → d.Fitted (Y z) → 8 ≤ m →
        d.Whole (project P z) θ → (d.packet (project P z) θ Wb).Slow p (L b i) d.T →
        Wb 0 = (fun x => Band.b φ x.2) → (∀ t ∈ Icc 0 d.T, Cb 40 (Wb t) A) →
        (Y z).admissible c C τ i →
        0 < first → first ≤ 1 → L b 0 ^ (-floor) ≤ first ^ p.α →
        y i = Y z → Growth b c C' n (lengths y) → Matched n z y →
        ∀ (hi : i < n) (hS : S ∈ Ioc 0 (T b)),
        Plateaus p.lower p.upper B S n z y →
        EqOn (y i).M (matrix p.lower p.upper.le B (T_pos b) n z i) (Icc 0 S) →
        recoveredEstimate p.lower p.upper φ l B n z y hi.le hS.1 hS.2 →
        ∀ t ∈ Icc 0 S,
          JetBound (3*frameRadius p.α b i) 7
            ((barePath p.lower p.upper φ l B n z y hi.le hS.1 hS.2 t ∘
              (Y z).F.A (w b i) t) - Wb t) (exp (-400 * Q b (i+1)^l)) := by
  filter_upwards [eventually_prepared_full p hc hφ he hl hl' C C' floor A] with b hmain
  intro C₀ lo hi first B S τ i n m K z y Y P Wb θ d h hd hm h₀ hslow hzero hreg had
    hf hf' hfloor hy hg hz hi' hS hpl hM hbare t ht
  exact jets_lower (StripTimes.width_pos p.α (L b i)).le (pow_nonneg (Q_pos b (i+1)).le l)
    (hmain h hd hm h₀ hslow hzero hreg had hf hf' hfloor hy hg hz hi' hS hpl hM hbare t ht)

end GsqgSingular.BareGlue

