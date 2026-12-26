/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyCrossing

@[expose] public section

/-!
# The same joining trace at the base and higher orders

The graph time t and its physical image S are kept separate. The
choice of the threshold at one order depends only on the numerical
bounds at that order. A single graph and the same finite sequence of
updates are used for every available order on each trial row.
-/

noncomputable section
open Set Filter Real
open scoped ContDiff
namespace GsqgSingular.EarlyEnergy.Stream.Joining
open GraphLevel GraphLevel.Estimates
open StripTimes (q nextScale exponent)
open PacketBudget (rounds mass radius)
open PreparedYoung (packetGrid)
open LateProfile (Thin halfPeriod)
open LateProfile.Primitive (graph Reflected HorizontalPeriod)
open LateProfile.Initial (joiningExponent)
open LateGraph (eta)

structure Initial (α C H c e l : ℝ) (φ : ℝ → ℝ) where
  I : Set ℝ
  t : ℝ
  lam : ℝ → ℝ
  re : ℝ
  u : ℕ → Event → ℝ
  v : ℕ → Event → ℝ
  b : Event → ℝ
  F : Field
  D : Field
  amp : 0 ≤ re
  small : re ≤ exp (-c*nextScale l)
  frequency : lam t = q l ^ exponent α
  domain : UniqueDiffOn ℝ I
  time : t ∈ I
  packet : Admissible e I (signedDensity φ) (graph b (u (rounds (mass C l))))
  background : Admissible e I (signedDensity φ) b
  thin : Thin e (graph b (u (rounds (mass C l)))) t
  thin₀ : Thin e b t
  odd : ∀ s ∈ I, ∀ x, ∀ y ∈ bands e, b ((s,-x),-y) = -b ((s,x),y)
  localized : ∀ s ∈ I, LateProfile.Primitive.Localized (halfPeriod H l)
    (LateProfile.Primitive.radius (radius α 30 l) 0) (slice (u 0) s) e
  symm : ∀ s ∈ I, Reflected e s (u 0)
  period : ∀ s ∈ I, HorizontalPeriod (halfPeriod H l) (u 0) s e
  symmStep : ∀ i < rounds (mass C l), ∀ s ∈ I, Reflected e s (v i)
  periodStep : ∀ i < rounds (mass C l), ∀ s ∈ I, HorizontalPeriod (halfPeriod H l) (v i) s e
  step : ∀ i < rounds (mass C l), ∀ s ∈ I, ∀ x, ∀ y ∈ bands e,
    u (i+1) ((s,x),y) = u i ((s,x),y) + eta (packetGrid H l) (radius α 30 l) (i+1) x *
      v i ((s,x),y)
  seed : ∀ x, ∀ y ∈ bands e,
    u 0 ((t,x),y) = eta (packetGrid H l) (radius α 30 l) 0 x * F (x,y) + D (x,y)

variable {α C H c e l A B S : ℝ} {φ : ℝ → ℝ} {Wb : Path} {g : Field} {p : Tuning}

def Initial.full (z : Initial α C H c e l φ) : Field :=
  scalarPath (signedDensity φ) z.lam
    (LateProfile.Plane.copy (halfPeriod H l) (graph z.b (z.u (rounds (mass C l)))) z.b) z.t

def Initial.slow (z : Initial α C H c e l φ) : Field :=
  scalarPath (signedDensity φ) z.lam z.b z.t

structure InitialBounds (z : Initial α C H c e l φ) (m : ℕ) (A B : ℝ) : Prop where
  slow : Bounded (domain e) (m+1) B (rescale z.b z.t (z.lam z.t))
  seed : Bounded (domain e) (m+2) (q l ^ A * z.re) z.F
  steps : ∀ i < rounds (mass C l), Bounded (domain e) (m+2)
    (q l ^ A * z.re * (1/2:ℝ)^i) (slice (z.v i) z.t)
  primitive : ∃ D' : Field, (∀ x, ∀ y ∈ bands e,
      HasDerivAt (fun s => z.D (s,y)) (D' (x,y)) x) ∧
    Bounded (domain e) (m+1) (q l ^ A * z.re) D'

theorem of_initial (h : Provides p e A B l φ)
    (z : Initial p.α p.C H p.c e l φ) (hr : Room p H A l (z.lam z.t))
    (hz : InitialBounds z p.m A B) (hg : z.full = g) (hb : z.slow = Wb S) :
    Stream.Joining p l S Wb g := by
  obtain ⟨D',hD,hD'⟩ := hz.primitive
  rw [← hg]
  exact h (I := z.I) (G := packetGrid H l) (P := halfPeriod H l)
    (Δ := radius p.α 30 l) (L := 1) (t := z.t) (re := z.re)
    (N := rounds (mass p.C l)) (lam := z.lam) (u := z.u) (v := z.v)
    (F := z.F) (D := z.D) (D' := D') (b := z.b)
    hr.half hr.width hr.edge zero_lt_one hr.lower hr.inner z.amp z.small hr.upper
    z.domain z.time z.packet z.background z.thin z.thin₀ z.odd hz.slow z.localized
    z.symm z.period z.symmStep z.periodStep z.step hz.seed hz.steps z.seed
    hD hD' S Wb hb

theorem trace_orders (a : Parameters) (h : Band.Bump e φ) (he : 0 < e)
    (he' : e ≤ 1/10) (A B D V r : ℕ → ℝ)
    (hA : ∀ i, exponent a.α ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hV : ∀ i, joiningExponent (A i) (order i) ≤ V i)
    (hbase : joiningExponent (A 8) 11 ≤ a.V) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ i, r i ≤ u i) ∧
    ∀ᶠ l : ℝ in atTop, ∀ (z : Initial a.α a.C a.H a.c e l φ)
      (S : ℝ) (Wb : Path) (g : Field), z.full = g → z.slow = Wb S →
      InitialBounds z 11 (A 8) (B 8) →
      Stream.Joining (a.tune 8) l S Wb g ∧
      ∀ i, u i ≤ l → InitialBounds z (order i) (A i) (B i) →
        Stream.Joining ((a.adjust (D i) (V i)).tune i) l S Wb g := by
  have hH := zero_le_one.trans a.strain
  obtain ⟨u,hm,hr,hu⟩ := at_join_thresholds a hH h he he' A B D V r hA hB hV
  refine ⟨u,hm,hr,?_⟩
  filter_upwards [at_join (a.tune 8) hH h he he' (hA 8) (hB 8) hbase]
    with l hp z S Wb g hg hb hz
  refine ⟨of_initial hp.1 z (hp.2 _ z.frequency) hz hg hb,?_⟩
  intro i hi hzi
  obtain ⟨ht,hw⟩ := hu i l hi
  exact of_initial ht z (hw _ z.frequency) hzi hg hb

end GsqgSingular.EarlyEnergy.Stream.Joining
