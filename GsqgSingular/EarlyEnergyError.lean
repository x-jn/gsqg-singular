/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyControl

@[expose] public section

/-!
# The true equation on the physical box

Comparison with the old exterior velocity is required only in the local
band where the gradient can be nonzero. The error estimates apply to the
one-sided derivatives at both endpoints of the early interval.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.EarlyEnergy
open StripTimes PacketBudget
open GlobalEnergy (Word jet)
open EarlyProfile (Margins cutoff_one)

variable {i : ℕ} {R A B : ℝ} {f : Field}

theorem StripBound.enlarge (hf : StripBound i R A f) (h : A ≤ B) : StripBound i R B f :=
  ⟨hf.width,fun x hx => (hf.point x hx).enlarge h,hf.outer⟩

namespace Stream

structure Exterior (s : Stream) (p : Tuning) (l S : ℝ) (V Y : Velocity) (i : ℕ) : Prop where
  old : ∀ t ∈ Icc 0 S, ∀ x ∈ strip (boxSize p.α l), band x → ∀ j,
    AtPoint i x (coord (V t-s.O t) j) (exp (-50000*p.M l))
  young : ∀ t ∈ Icc 0 S, ∀ x, band x → s.Y t x = Y t x

structure Accurate (s : Stream) (p : Tuning) (l : ℝ) (W : Path)
    (S : ℝ) (V Y : Velocity) (i : ℕ) : Prop where
  derivative : ∀ t ∈ Icc 0 S, ∀ x,
    HasDerivWithinAt (fun r => W r x) (s.dt p l W t x) (Icc 0 S) t
  error : ∀ t ∈ Icc 0 S, StripBound i (boxSize p.α l) (exp (-49000*p.M l))
    (s.residual p l W V Y t)
  total : ∀ t ∈ Icc 0 S, modes i * exp (-49000*p.M l) +
    localSobolev i (boxSize p.α l) (s.residual p l W V Y t) ≤ exp (-250*p.M l)

variable {s : Stream} {p : Tuning} {l S t : ℝ} {W : Path} {V Y : Velocity} {k : Clock}

theorem Control.errorAt (h : s.Control p l W k.T) (hr : p.Ready l)
    (hc : s.Calibrated p l k) (he : s.WithTrace p l W k.T) (hi : i+3 ≤ p.m)
    (hm : p.ErrorReady i l) (hR : 0 < edgeRadius p.α l)
    (ht : t ∈ Icc 0 k.T) (hW : Margins (W t))
    (hV : ∀ x ∈ strip (boxSize p.α l), band x → ∀ j,
      AtPoint i x (coord (V t-s.O t) j) (exp (-50000*p.M l)))
    (hY : ∀ x, band x → s.Y t x = Y t x) :
    StripBound i (boxSize p.α l) (exp (-49000*p.M l)) (s.residual p l W V Y t) := by
  let a := s.sample p l t
  have ha := he.data _ ht
  have hn := hc.nu_one ht ha.nu
  have hwb : Cb (i+1) a.Wb p.D := ha.slow.restrict (by omega)
  have hu : Cb (i+1) ((W-s.Wb) t) 1 := h.uniform _ ht _ (by omega)
  have hl : Cb i a.cut p.L := ha.cutoff.restrict (by omega)
  have hw : W t = a.Wb + (W-s.Wb) t := by
    change W t = s.Wb t + (W t - s.Wb t)
    abel
  refine StripBound.enlarge (A := a.residualCost i p.D p.L) ?_
    (Input.residual_cost (a := a) ha.alpha (zero_le_one.trans (p.M₁ l))
      ha.nu hn p.slow₀ p.cut hm.cost)
  exact Input.residual_bound ha.alpha ha.upper (zero_lt_one.trans_le hr.d₁)
    ha.nu hu hwb hw hW (fun _ => rfl) hY hl
    (fun _ hX => cutoff_one hR hX) (h.local_tail ht hi)
    (box_pos _ _).le hV

theorem Control.accurate (h : s.Control p l W k.T) (hr : p.Ready l)
    (hc : s.Calibrated p l k) (he : s.WithTrace p l W k.T) (hs : s.Regular p l W k.T)
    (hi : i+3 ≤ p.m) (hm : p.ErrorReady i l) (hR : 0 < edgeRadius p.α l)
    (hx : s.Exterior p l k.T V Y i) (hW : ∀ t ∈ Icc 0 k.T, Margins (W t)) :
    s.Accurate p l W k.T V Y i := by
  have h₀ := fun t ht => h.errorAt (V := V) (Y := Y) hr hc he hi hm hR (t := t)
    ht (hW _ ht) (hx.old t ht) (hx.young t ht)
  exact ⟨hs.transport,h₀,fun t ht => (strip_margin (h₀ t ht) (p.M₁ l) hm.width hm.order).2⟩

end Stream

/-- The sum of the suprema of the different spatial jets. -/
def localCb (i : ℕ) (R : ℝ) (f : Field) : ℝ :=
  ∑ w ∈ GlobalEnergy.indices i, ⨆ x : strip R, |jet 1 w f (x : Point)|

theorem StripBound.cb_le (hf : StripBound i R A f) : localCb i R f ≤ modes i * A := by
  have : Nonempty (strip R) := ⟨⟨(0,0),by simpa [strip] using hf.width⟩⟩
  have h : localCb i R f ≤ ∑ _ ∈ GlobalEnergy.indices i, A :=
    Finset.sum_le_sum fun w hw => ciSup_le fun x =>
      (hf.point _ x.property).bound w (GlobalEnergy.indices_length hw)
  rwa [Finset.sum_const,nsmul_eq_mul] at h

theorem Stream.Accurate.combined {s : Stream} {p : Tuning} {l S t : ℝ} {W : Path}
    {V Y : Velocity} (h : s.Accurate p l W S V Y i) (ht : t ∈ Icc 0 S) :
    localCb i (boxSize p.α l) (s.residual p l W V Y t) +
      localSobolev i (boxSize p.α l) (s.residual p l W V Y t) ≤ exp (-250*p.M l) :=
  (add_le_add (h.error _ ht).cb_le le_rfl).trans (h.total _ ht)

end GsqgSingular.EarlyEnergy
