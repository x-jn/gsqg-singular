/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungStage
public import GsqgSingular.LateGraphClock
public import GsqgSingular.PropagatorJetScale
public import GsqgSingular.PacketBudgetSource

@[expose] public section

/-!
# One continuous starting time for the two prepared fields

The terminal frequency is chosen once. The crossing entering the
coefficient estimates is identified by uniqueness with the crossing
entering the prepared source. The inverse clock agrees on the closed
interval, including both endpoints.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.OldField
open Scales FrameChain FirstScale
open StripTimes (q nextScale exponent)
open LateGraph (Moving)
open Propagator (jetRatio jetRatio_bounds)
open PacketBudget (q_scales)
open ClockContinuity (lam vel oldTime)
open PreparedYoung (Joined FullEstimate ClockCertificate)
open TrialUpdate (packetRate)

variable {α c C τ c₀ lo hi f Γ B D Cₘ l b : ℝ} {i : ℕ} {X : Type*}
    [TopologicalSpace X] {y : X → Stage b} {t : X → ℝ}

theorem stage_rate (y : Stage b) (α : ℝ) (i : ℕ) :
    y.speed α i = TimeChange.speed α (q (L b i)*H b i) (T b) y.F.g := by
  rw [Stage.speed,H_succ,q_scales]

/-- The energy and jet constants are arbitrary. All other entries
of the moving interval come from one evolution. -/
def of_evolution {s E : ℝ} {ω₀ β : ℝ → ℝ}
    (h : TimeChange.Evolution s (q l) (duration c₀ f (nextScale l)) f E ω₀ β)
    (hf : 0 < f) (hc : 0 < c₀) (hl : 1 ≤ nextScale l)
    (α : ℝ) (hΓ : 1 ≤ Γ) (hB : 1 ≤ B) (hD : 1 ≤ D) : Moving := by
  have hL := zero_lt_one.trans_le hl
  have hg : 0 < growth f (nextScale l) := div_pos hf (pow_pos hL _)
  have hs : 0 < duration c₀ f (nextScale l) := div_pos (mul_pos hc hL) hg
  exact {
    a := s, Q := q l, S := duration c₀ f (nextScale l), f := f, L := nextScale l
    Γ := Γ, B := B, η := jetRatio α (nextScale l), D := D
    r₀ := 1/nextScale l^78, h := growth f (nextScale l)
    start := (abs_le.mp h.length).1
    early := by linarith only [h.start,hs]
    Qpos := StripTimes.q_pos _, Spos := hs, fpos := hf
    large := hl, energy := hΓ, jet := hB
    step := jetRatio_bounds hl α, source := hD
    rpos := div_pos zero_lt_one (pow_pos hL _), growth := hg.le }

structure MovingMatch (α C c₀ f Γ B D : ℝ) (i : ℕ) (p : Stage b)
    (t : ℝ) (P : Moving) : Prop where
  initial : P.a = TimeChange.clock (T b) (p.speed α i) t
  number : P.Q = q (L b i)
  terminal : P.f = f
  large : P.L = nextScale (L b i)
  span : P.S = duration c₀ f (nextScale (L b i))
  amp : P.r₀ = 1/nextScale (L b i)^78
  slope : P.h = growth f (nextScale (L b i))
  step : P.η = jetRatio α (nextScale (L b i))
  constants : P.Γ = Γ ∧ P.B = B ∧ P.D = D
  early : (∫ s in (0:ℝ)..t, p.speed α i s) ≤ q (L b i)^(-1000:ℝ)
  late : TimeChange.Late t (T b) α C (L b i) (q (L b i))
    (duration c₀ f (nextScale (L b i))) f p.F.g p.ref
    (TimeChange.transverse p.F) (p.speed α i)

theorem moving_at {p : Stage b} {a : ℝ}
    (h : TimeChange.Estimates (T b) (H b i) α c C τ (L b i) (q (L b i))
      (duration c₀ f (nextScale (L b i))) lo hi f p.F p.ref)
    (ht : a ∈ Ioo (T b-τ*(L b i)^40/H b i) (T b))
    (he : TimeChange.freq f (T b) p.F.g a = q (L b i)^exponent α)
    (hf : 0 < f) (hc₀ : 0 < c₀) (hl : 1 ≤ nextScale (L b i))
    (hΓ : 1 ≤ Γ) (hB : 1 ≤ B) (hD : 1 ≤ D) :
    ∃ P : Moving, MovingMatch α C c₀ f Γ B D i p a P := by
  obtain ⟨s,_,_,hu,_,_,hs,hL⟩ := h.joining
  have has := hu a (Ioo_subset_Icc_self ht) he
  subst s
  rw [← stage_rate p α i] at hs hL
  exact ⟨of_evolution hL.coefficients hf hc₀ hl α hΓ hB hD,
    rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,⟨rfl,rfl,rfl⟩,hs,hL⟩

omit [TopologicalSpace X] in
/-- Fixed and moving time intervals give exactly the same physical
point throughout the latter. In particular no endpoint extension is
used when the equation is evaluated. -/
theorem MovingMatch.physical {P : Moving} {x : X}
    (h : MovingMatch α C c₀ f Γ B D i (y x) (t x) P) (s : P.Time) :
    let v := (y x).speed α i
    let R := oldTime α (q (L b i)*H b i) (fun x => (y x).F) t x s
    R = TimeChange.physical (t x) (T b) v s ∧
    R ∈ Icc (t x) (T b) ∧ TimeChange.clock (T b) v R = s := by
  intro v R
  have hs : (s:ℝ) ∈ TimeChange.span (t x) (T b) v :=
    ⟨h.initial.ge.trans s.property.1,s.property.2⟩
  have hl := h.late.rescale
  have hr : R = TimeChange.physical (t x) (T b) v s := by
    unfold R oldTime ClockContinuity.inverse ClockContinuity.extend ClockContinuity.first vel
    rw [← stage_rate (y x) α i,max_eq_left hs.1]
  rw [hr]
  exact ⟨rfl,hl.back hs,hl.right hs⟩

/-- All choices here are simultaneous in the trial parameter. No
continuity assumption about the root of the crossing equation is needed. -/
theorem moving_family (ha : 1 < α) (hu : α < 2)
    (hc : 0 < c) (hC : 1 ≤ C) (ht : 0 < τ) (ht' : τ ≤ 1)
    (hlo : 0 < lo) (hhi : lo ≤ hi) (hc₀ : 0 < c₀) :
    ∀ᶠ b : ℝ in atTop, ∀ (i : ℕ) (f : ℝ), f ∈ Icc lo hi →
      ∀ {X : Type*} [TopologicalSpace X] {y : X → Stage b} {a : X → Path}
        {Cₘ : ℝ} {m : ℕ}, (∀ x, (y x).admissible c C τ i) →
        Joined α f Cₘ c C τ b m i y a →
        ∀ {Γ B D : ℝ}, 1 ≤ Γ → 1 ≤ B → 1 ≤ D →
        let l := L b i
        let F := fun x => (y x).F
        let J := q l * H b i
        ∃ (t : X → ℝ) (P : X → Moving),
          (∀ x, t x ∈ Ioo (T b-τ*l^40/H b i) (T b) ∧ lam f F x (t x) = q l ^ exponent α ∧
            ∀ s ∈ Icc (T b-τ*l^40/H b i) (T b), lam f F x s = q l ^ exponent α → s = t x) ∧
          ClockContinuity.Coefficients α J f (q l) F (fun x => (y x).ref) t ∧
          ClockCertificate α J f l (exponent α) F t ∧
          FullEstimate α J f Cₘ C l m (16*packetRate α c) F t a ∧
          Continuous (fun x => (P x).a) ∧
          (∀ x, (P x).Q = q l) ∧ (∀ x, (P x).f ≤ f) ∧
          ∀ x, MovingMatch α C c₀ f Γ B D i (y x) (t x) (P x) := by
  have hst := TimeChange.st_t (zero_lt_one.trans ha) hu hc hC hlo hhi ht hc₀
  filter_upwards [eventually_ge_atTop 8,eventually_all_L hst,
    eventually_all_L (PacketBudget.tendsto_next.eventually_ge_atTop 1)]
    with b hb hs hl
  intro i f hf X inst y a Cₘ m hy hj Γ B D hΓ hB hD l F J
  obtain ⟨t,h₁,h₂,h₃,h₄⟩ := hj
  choose P hP using fun x =>
    moving_at (p := y x) (hs i f hf (T b) (H b i) (y x).F (y x).ref
      (PreparedYoung.stage_data hb ht.le ht' (hy x))) (h₁ x).1 (h₁ x).2.1
      (hlo.trans_le hf.1) hc₀ (hl i) hΓ hB hD
  refine ⟨t,P,h₁,h₂,h₄,h₃,?_,fun x => (hP x).number,fun x => (hP x).terminal.le,hP⟩
  refine h₂.change.initial.congr fun x => ?_
  simpa only [ClockContinuity.first,vel,stage_rate] using (hP x).initial.symm

end GsqgSingular.OldField
end
