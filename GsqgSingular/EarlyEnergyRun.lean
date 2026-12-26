/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyTrace
public import GsqgSingular.LateProfilePacket
public import GsqgSingular.LateProfileRow
public import GsqgSingular.LateIterationScale

@[expose] public section

/-!
# Reading the joining trace from a finite run on the Fourier lattice

Each correction is read before the next spatial cutoff. The seed
uses the actual left endpoint of the clock and the smaller amplitude
there. The reference size used in all estimates is the amplitude at
the right endpoint of the early part of that clock.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1300000
open Set Filter
open scoped ENNReal
namespace GsqgSingular.EarlyEnergy.Stream.Joining
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph LateIteration
open GraphLevel (Event bands signedDensity slice scalarPath Admissible)
open LateProfile (Thin halfPeriod)
open LateProfile.Lattice (Realizes)
open PacketBudget (cap mass rounds radius)
open StripTimes (nextScale q)

structure Run (α e C H l : ℝ) (P : Moving) (m p : ℕ) where
  clock : ℝ → ℝ
  scheme : Scheme P (grid H l) (domain e) m (cap_nonneg C l) (radius α 30 l)
  row : Row P (grid H l) (cap C l) (domain e) m
  lead : P.Paths (grid H l) (cap C l) (domain e) m
  tail : ℕ → P.Paths (grid H l) (cap C l) (domain e) m
  coeff : Carrier.Coeff

namespace Run

variable {α e C H c l E t : ℝ} {m p : ℕ} {φ : ℝ → ℝ} {P : Moving}
  {I : Set ℝ} (s : Run α e C H l P m p)

def base : Field := Horizontal.Capped.field s.lead P.left

def step (i : ℕ) : Event → ℝ :=
  LateProfile.Lattice.sheet s.clock (s.scheme.V (s.scheme.run s.row i).f)

def iterate (i : ℕ) : Event → ℝ :=
  LateProfile.Lattice.sheet s.clock (s.scheme.run s.row i).u

def graph (b : Event → ℝ) :=
  LateProfile.Primitive.graph b (s.iterate (rounds (mass C l)))

def tailField : Field :=
  Carrier.traceValue 2 p 0 s.coeff (eta (grid H l) (radius α 30 l) 0) (P.r P.a)

def profile (b : Event → ℝ) (φ lam : ℝ → ℝ) :=
  scalarPath (signedDensity φ) lam (LateProfile.Plane.copy (halfPeriod H l) (s.graph b) b)

structure Reads (I : Set ℝ) (t : ℝ) : Prop where
  time : t ∈ I
  maps : MapsTo s.clock I (Icc P.a 0)
  start : s.clock t = P.a
  cells : ∃ B δ : ℝ, ∀ j ≤ rounds (mass C l),
    CutBound (grid H l) (radius α 30 l) j m (cap C l) P.base B δ
  first : s.row.u = PreparedYoung.Packet.primitive (P.admissible (cap_nonneg C l))
    (radius α 30 l) p s.lead s.tail
  lift : ∀ j ∈ Finset.Icc 2 p, ∀ x, ∀ y : domain e,
    YoungStrip.eval (grid H l) (ENNReal.ofReal (cap C l)) P.W m x P.left y (s.tail j) =
      (P.r P.a : ℂ)^j * Carrier.synth s.coeff j x y
  reflected : Parity 1 s.row.u
  increments : ∀ i < rounds (mass C l), Parity 1 (s.scheme.V (s.scheme.run s.row i).f)

variable {s}

theorem Reads.endpoint (h : s.Reads I t) :
    (⟨s.clock t,h.maps h.time⟩ : P.Time) = P.left :=
  Subtype.ext h.start

theorem Reads.realizes (h : s.Reads I t) (i : ℕ) :
    Realizes (s.scheme.V (s.scheme.run s.row i).f) P.left (slice (s.step i) t) := by
  rw [step,LateProfile.Lattice.slice_sheet (σ := s.clock) (t := t) _ (h.maps h.time),h.endpoint]
  exact LateProfile.Lattice.realizes_field _ _

theorem Reads.seed (h : s.Reads I t) :
    ∀ x, ∀ y ∈ bands e, s.iterate 0 ((t,x),y) =
      eta (grid H l) (radius α 30 l) 0 x * s.base (x,y) + s.tailField (x,y) := by
  obtain ⟨_,_,hc⟩ := h.cells
  have hl : ∀ j ∈ Finset.Icc 2 p, ∀ x, ∀ y : domain e,
      YoungStrip.eval (grid H l) (ENNReal.ofReal (cap C l)) P.W m x
        ⟨s.clock t,h.maps h.time⟩ y (s.tail j) =
      (P.r P.a : ℂ)^j * Carrier.synth s.coeff j x y := by
    rw [h.endpoint]
    exact h.lift
  intro x y hy
  have hs := LateProfile.Lattice.seed (σ := s.clock) (t := t) (u := s.lead)
    (cap_nonneg C l) (h.maps h.time) (hc 0 (Nat.zero_le _)) s.coeff (P.r P.a) hl x hy
  rw [h.endpoint] at hs
  rw [iterate,s.scheme.start,h.first]
  exact hs

theorem Reads.localized (h : s.Reads I t) :
    ∀ τ ∈ I, LateProfile.Primitive.Localized (halfPeriod H l)
      (LateProfile.Primitive.radius (radius α 30 l) 0) (slice (s.iterate 0) τ) e := by
  obtain ⟨_,_,hc⟩ := h.cells
  intro τ hτ
  rw [iterate,s.scheme.start,h.first,period H l]
  exact LateProfile.Lattice.seed_localized (σ := s.clock) (t := τ) (cap_nonneg C l) (h.maps hτ)
    (hc 0 (Nat.zero_le _)) (PacketBudget.radius_pos ..) s.lead p s.tail

theorem Reads.next (h : s.Reads I t) :
    ∀ i < rounds (mass C l), ∀ τ ∈ I, ∀ x, ∀ y ∈ bands e,
      s.iterate (i+1) ((τ,x),y) = s.iterate i ((τ,x),y) +
        eta (grid H l) (radius α 30 l) (i+1) x * s.step i ((τ,x),y) := by
  obtain ⟨_,_,hc⟩ := h.cells
  intro i hi τ hτ x y _
  exact LateProfile.Lattice.step s.scheme s.row s.clock (h.maps hτ) (hc _ hi) x y

def Reads.initial (h : s.Reads I t)
    (b : Event → ℝ) (lam : ℝ → ℝ)
    (hfreq : lam t = q l ^ StripTimes.exponent α) (hi : UniqueDiffOn ℝ I)
    (hsmall : P.re ≤ Real.exp (-c*nextScale l))
    (hZ : Admissible e I (signedDensity φ) (s.graph b))
    (hb : Admissible e I (signedDensity φ) b)
    (hz : Thin e (s.graph b) t) (hb' : Thin e b t)
    (ho : ∀ τ ∈ I, ∀ x, ∀ y ∈ bands e, b ((τ,-x),-y) = -b ((τ,x),y)) :
    Initial α C H c e l φ where
  I := I
  t := t
  lam := lam
  re := P.re
  u := s.iterate
  v := s.step
  b := b
  F := s.base
  D := s.tailField
  amp := P.re_pos.le
  small := hsmall
  frequency := hfreq
  domain := hi
  time := h.time
  packet := hZ
  background := hb
  thin := hz
  thin₀ := hb'
  odd := ho
  localized := h.localized
  symm := fun _ hτ => LateProfile.Lattice.reflect s.clock h.reflected (h.maps hτ)
  period := by
    rw [Stream.Joining.period H l]
    exact fun _ hτ => LateProfile.Lattice.period s.clock s.row.u (h.maps hτ)
  symmStep := fun j hj _ hτ =>
    LateProfile.Lattice.reflect s.clock (h.increments j hj) (h.maps hτ)
  periodStep := by
    rw [Stream.Joining.period H l]
    exact fun j _ _ hτ => LateProfile.Lattice.period s.clock
      (s.scheme.V (s.scheme.run s.row j).f) (h.maps hτ)
  step := h.next
  seed := h.seed

theorem clock_decay (D : Motion (nextScale l) E) (α : ℝ) (b d : ℕ) (hc : c ≤ D.c₀) :
    (D.clock α b d).re ≤ Real.exp (-c*nextScale l) := by
  let P := D.clock α b d
  have hr : P.r₀ ≤ 1 :=
    (one_div_le_one_div_of_le zero_lt_one
      (show 1 ≤ nextScale l ^ (78:ℕ) from one_le_pow₀ D.large)).trans_eq one_div_one
  change P.r₀ * Real.exp (P.h * -P.S) ≤ _
  refine (mul_le_of_le_one_left (Real.exp_pos _).le hr).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_neg,neg_mul]
  exact neg_le_neg ((mul_le_mul_of_nonneg_right hc D.positive.le).trans_eq
    (D.growth_duration α b d).symm)

end Run
end GsqgSingular.EarlyEnergy.Stream.Joining
