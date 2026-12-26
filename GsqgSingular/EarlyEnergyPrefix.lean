/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyGeometry

@[expose] public section

/-!
# Using the estimate before a causal projection is known to be inactive

The profile and every a priori estimate are obtained from the prepared
fields. At any individual time at which a true exterior field is
available, comparison at that time alone controls the residual for that
field. No hypothesis is needed on future values of the true field.
-/

noncomputable section
open MeasureTheory Set Filter Real
open scoped Topology ContDiff
namespace GsqgSingular.EarlyEnergy
open PacketBudget (boxSize)
open EarlyProfile (Margins frequencyExponent)

namespace Stream

structure ComparisonAt (s : Stream) (p : Tuning) (l t : ℝ) (V Y : Velocity) (i : ℕ) : Prop where
  old : ∀ x ∈ strip (boxSize p.α l), band x → ∀ j,
    AtPoint i x (coord (V t-s.O t) j) (exp (-50000*p.M l))
  young : ∀ x, band x → s.Y t x = Y t x

structure EarlyBounds (s : Stream) (p : Tuning) (l S : ℝ) (W : Path) (i : ℕ) : Prop where
  control : s.Control p l W S
  margins : ∀ t ∈ Icc 0 S, Margins (W t)
  support : ∀ t ∈ Icc 0 S, tsupport ((W-s.Wb) t) ⊆ tube p l
  residual : ∀ t ∈ Icc 0 S, ∀ V Y, s.ComparisonAt p l t V Y i →
    let r := s.residual p l W V Y t
    StripBound i (boxSize p.α l) (exp (-49000*p.M l)) r ∧
    modes i * exp (-49000*p.M l) + localSobolev i (boxSize p.α l) r ≤ exp (-250*p.M l)

variable {s : Stream} {p : Tuning} {l S t : ℝ} {W : Path} {V Y : Velocity} {i : ℕ}

theorem EarlyBounds.combined (h : s.EarlyBounds p l S W i) (ht : t ∈ Icc 0 S)
    (hc : s.ComparisonAt p l t V Y i) :
    let r := s.residual p l W V Y t
    localCb i (boxSize p.α l) r + localSobolev i (boxSize p.α l) r ≤ exp (-250*p.M l) := by
  obtain ⟨hb,hh⟩ := h.residual t ht V Y hc
  exact (add_le_add hb.cb_le le_rfl).trans hh

theorem EarlyBounds.result (h : s.EarlyBounds p l S W i) (he : s.Regular p l W S)
    (hx : s.Exterior p l S V Y i) : s.Result p l S W V Y i := by
  have h₀ := fun t ht => h.residual t ht V Y ⟨hx.old t ht,hx.young t ht⟩
  exact ⟨h.control,⟨he.transport,fun _ ht => (h₀ _ ht).1,fun _ ht => (h₀ _ ht).2⟩,
    h.margins,h.support⟩

theorem ComparisonAt.of_mask {Vsharp : Point → Point}
    (hV : ∀ x ∈ strip (boxSize p.α l), |x.2| ≤ 2 → ContDiffAt ℝ i (V t) x)
    (hsharp : ContDiff ℝ i Vsharp)
    (h : ∀ n ≤ i, ∀ x : Point, |x.1| ≤ boxSize p.α l → |x.2| ≤ 2 →
      ‖iteratedFDeriv ℝ n Vsharp x - iteratedFDeriv ℝ n (V t) x‖ ≤ exp (-50000*p.M l))
    (ho : ∀ y : Point, 70/100 ≤ |y.2| → |y.2| ≤ 130/100 → s.O t y = Vsharp y)
    (hy : ∀ y : Point, 70/100 ≤ |y.2| → |y.2| ≤ 130/100 → s.Y t y = Y t y) :
    s.ComparisonAt p l t V Y i := by
  constructor
  · intro x hx hb j
    have h₂ : |x.2| ≤ 2 := by linarith only [hb.2]
    exact AtPoint.of_mask hb ho (hV x hx h₂) hsharp.contDiffAt
      (fun n hn => h n hn x hx h₂) j
  intro y hb
  exact hy _ (by linarith only [hb.1]) (by linarith only [hb.2])

end Stream

namespace FrameData
variable {p : Tuning} {H lo hi l : ℝ} {W Wb : Path} {O Y V U : Velocity} {g : Field} {i : ℕ}

theorem conditional (d : FrameData p H lo hi l) (h : ScaleReady p H hi l)
    (hlo : 0 < lo) (hL : cutBound p.m ≤ p.L)
    (a : (d.stream Wb O Y).Physical p l d.S g)
    (b : (d.stream Wb O Y).Solution p l d.S g W)
    (j : (d.stream Wb O Y).Geometry p l d.S W)
    (k : Clock) (hk : k.T = d.S) (hc : (d.stream Wb O Y).Calibrated p l k)
    (hi : i+3 ≤ p.m) (hm : p.ErrorReady i l)
    : (d.stream Wb O Y).EarlyBounds p l d.S W i := by
  have ht := d.withTrace h hlo hL a b j
  rw [← hk] at ht b j ⊢
  have hs := ht.control h.ready hc b.toRegular
  have hj (t : ℝ) (ht : t ∈ Icc 0 k.T) :=
    j.slab t ht (fun r hr => hs.step (Icc_subset_Icc_left ht.1 hr))
  have hW := fun t ht => (hj t ht).1
  refine ⟨hs,hW,fun t ht => (hj t ht).2.2,?_⟩
  intro t ht' V U hx
  have he := hs.errorAt (V := V) (Y := U) h.ready hc ht hi hm
    (zero_lt_one.trans_le h.edge) ht' (hW _ ht') hx.old hx.young
  exact ⟨he,(strip_margin he (p.M₁ l) hm.width hm.order).2⟩

theorem on_prefix (hlo : 0 < lo) (hhi : lo ≤ hi) (hH : 1 ≤ H)
    (hG : p.G = ((p.m:ℝ)+1)*(frequencyExponent H hi lo+1))
    (hL : cutBound p.m ≤ p.L) (hi' : i+3 ≤ p.m) :
    ∀ᶠ l : ℝ in atTop, ∀ d : FrameData p H lo hi l, ∀ Wb O Y g W,
      (d.stream Wb O Y).Physical p l d.S g →
      (d.stream Wb O Y).Solution p l d.S g W →
      (d.stream Wb O Y).EarlyBounds p l d.S W i := by
  filter_upwards [clock hlo hhi hH hG,geometry p H hi hlo,scale_ready p H hi,p.error_ready i]
    with l hc hj h hm d Wb O Y g W a b
  obtain ⟨k,hk,hc'⟩ := hc d Wb O Y
  exact d.conditional h hlo hL a b (hj d Wb O Y g W a b) k hk hc' hi' hm

end FrameData

end GsqgSingular.EarlyEnergy
