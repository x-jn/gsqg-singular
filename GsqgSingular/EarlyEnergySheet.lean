/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyCarrier
public import GsqgSingular.MovingProfileInitial
public import GsqgSingular.SlowGraphWindow

@[expose] public section

/-!
# The prepared slow sheet in the estimate for the joining profile

Changing the order of the slow graph does not change the physical
sheet. In particular the rescaled slow graph has bound one at each
required order, independently of the trial and of the starting time.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Filter
namespace GsqgSingular.EarlyEnergy.Stream.Joining
open GraphLevel (slice)
open GraphLevel.Estimates (Bounded domain rescale)
open StripTimes (q exponent)
open PacketBudget (rounds mass coefficientData)
open SlowGraph (Profile Prepared)

variable {α C H c e l C₀ Ω : ℝ} {n p : ℕ} {φ : ℝ → ℝ} {T : coefficientData}

theorem sheet (a : Parameters) (P : Profile a.α e n) (hC₀ : 1 ≤ C₀) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {R j} (h : Prepared P a.C a.H C₀ a.lo a.hi R j l)
      (d : FrameData (a.tune 8) a.H a.lo a.hi l) (ht : 0 < d.T)
      {X : ℝ → PreparedOld.Input a.α C₀ l} (hX : ContinuousOn X (Icc 0 d.T)),
    Bounded (domain e) (m+1) 1 (rescale (h.sheet d ht hX) d.S (d.lam d.S)) := by
  filter_upwards [SlowGraph.prepared (P.atOrder (Nat.succ_pos m))
    (zero_lt_one.trans_le a.mass) (zero_le_one.trans a.strain) hC₀ a.positive a.hi 0 (m+1)]
    with l h' R j h d ht X hX
  have he : h.sheet d ht hX = h'.sheet d ht hX := h.same_graph d ht hX h' rfl rfl
  rw [he]
  exact h'.sheet_bound d ht hX le_rfl le_rfl le_rfl d.time

theorem sheet_order (a : Parameters) (P : Profile a.α e n) (hC₀ : 1 ≤ C₀)
    (h : Band.Bump e φ) (hT : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ T b z)
    (Ω A : ℝ) (hA : exponent a.α ≤ A) (m : ℕ) :
    ∀ᶠ l : ℝ in atTop, ∀ {R j} (hb : Prepared P a.C a.H C₀ a.lo a.hi R j l)
      (d : FrameData (a.tune 8) a.H a.lo a.hi l) (ht : 0 < d.T)
      {X : ℝ → PreparedOld.Input a.α C₀ l} (hX : ContinuousOn X (Icc 0 d.T))
      (z : Initial a.α a.C a.H a.c e l φ),
    z.b = hb.sheet d ht hX → z.t = d.S →
    CarrierPart z Ω p T →
    Bounded (domain e) (m+2) (q l ^ A * z.re) z.F →
    (∀ i < rounds (mass a.C l), Bounded (domain e) (m+2)
      (q l ^ A * z.re * (1/2:ℝ)^i) (slice (z.v i) z.t)) →
    InitialBounds z m A 1 := by
  filter_upwards [sheet a P hC₀ m,carrier_jets a h hT Ω hA m]
    with l hs hc R j hb d ht X hX z hsheet htime hz hf hv
  refine hc z hz 1 ⟨?_,hf,hv⟩
  have hfreq : z.lam z.t = d.lam d.S := z.frequency.trans d.join.symm
  rw [hfreq,htime,hsheet]
  exact hs hb d ht hX

def SheetEstimate (a : Parameters) (P : Profile a.α e n) (C₀ : ℝ)
    (φ : ℝ → ℝ) (Ω : ℝ) (p : ℕ) (T : coefficientData) (A u : ℕ → ℝ) (l : ℝ) : Prop :=
    ∀ {R j} (hb : Prepared P a.C a.H C₀ a.lo a.hi R j l)
      (d : FrameData (a.tune 8) a.H a.lo a.hi l) (ht : 0 < d.T)
      {X : ℝ → PreparedOld.Input a.α C₀ l} (hX : ContinuousOn X (Icc 0 d.T))
      (z : Initial a.α a.C a.H a.c e l φ) (U : Path),
    z.b = hb.sheet d ht hX → z.t = d.S → z.lam = d.lam → z.full = U d.S →
    CarrierPart z Ω p T → PairJets z A →
    MovingProfile.InitialInput a e l d.S φ A (fun _ => 1) u (hb.scalar d ht hX) U

/-- The complete initial estimate requires no additional bounds on
the slow graph. Its representing space may be changed at each order. -/
theorem input (a : Parameters) (P : Profile a.α e n) (hC₀ : 1 ≤ C₀)
    (hφ : P.φ = φ) (hT : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ T b z)
    (Ω : ℝ) (A r : ℕ → ℝ) (hA : ∀ k, exponent a.α ≤ A k) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ k, r k ≤ u k) ∧
    ∀ l, SheetEstimate a P C₀ φ Ω p T A u l := by
  have h : Band.Bump e φ := by rw [← hφ]; exact P.bump
  obtain ⟨u,hm,hr,hu⟩ := order_thresholds
    (fun k => sheet_order a P hC₀ h hT Ω (A k) (hA k) (order k)) r
  refine ⟨u,hm,hr,?_⟩
  intro l R j hb d ht X hX z U hsheet htime hlam hg hz hj
  refine ⟨z,hg,?_,fun k hk => hu k l hk hb d ht hX z hsheet htime hz (hj k).1 (hj k).2⟩
  rw [Initial.slow,hb.scalar_eq d ht hX,hsheet,htime,hlam,hφ]

end GsqgSingular.EarlyEnergy.Stream.Joining
