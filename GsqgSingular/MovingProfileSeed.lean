/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.MovingProfileRead

@[expose] public section

/-! # The actual joining bound from the same physical run as the late tests -/

noncomputable section
open Set MeasureTheory
open scoped ENNReal
namespace GsqgSingular.MovingProfile

open Horizontal Horizontal.VerticalJet Horizontal.Capped Propagator
open LateGraph LateIteration
open StripTimes (q nextScale)
open Band (density)
open PacketBudget (cap mass rounds radius coefficientData)
open EarlyEnergy (Parameters project project_cont)
open EarlyEnergy.Stream.Joining (Run Table Leading SheetEstimate)
open TimeChange (clock Change freq)
open Scales FrameChain
open SlowGraph (Profile Prepared continuous_slice)

set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000

variable {a : Parameters} {e R Q K E b τ δ gain c κ C₀ Ω ρ H₁ c₁ R₁ ω Dg Q₀ K₁ : ℝ}
  {φ : ℝ → ℝ} [IsProbabilityMeasure (density φ)]
  {m b₁ b₂ p n j i M k w₀ n₁ : ℕ} {w : StripProfile a.α e φ} {σ : Band.Scales (a.α-1) R e}
  {hm : 0 < w₀} {hp : GraphKernel.ProfileJet e w₀ (signedProfile φ) Q}
  {A B u : ℕ → ℝ} {P₀ : Profile a.α e n} {T₀ : coefficientData}
  {C₂ C₁ CQ : ℕ → ℕ → ℝ} {Z : Carrier.Coeff} {f : ℝ → ℂ} {h : Band.Bump e φ}
  {X : Type} [TopologicalSpace X] {Y : X → Stage b} {θ : X → Path}
  {P : C(X × Icc 0 (T b), PreparedOld.Input a.α C₀ (L b i))}
  {F : RowFamily a b i X}

theorem Timed.seed (ht : Timed a C₀ c τ b m i Y θ P F) (x : X)
    (htime : Change (F.S x) (T b) ((Y x).speed a.α i))
    (he : SheetEstimate a P₀ C₀ φ Ω p T₀ A u (L b i))
    (hφ : P₀.φ = φ) (hT : Table w σ w₀ b₁ b₂ E K hm hp M k A (L b i))
    (bg : Prepared P₀ a.C a.H C₀ a.lo a.hi R₁ j (L b i))
    (D : Motion (nextScale (L b i)) E) (hc : a.c ≤ D.c₀)
    (hD : D.f ∈ Icc (tunedRange w σ).lo (tunedRange w σ).hi)
    {U Y₀ F₀} (p₀ : D.Solver w σ w₀ b₁ b₂ K U Y₀ F₀)
    (s : Run a.α e a.C a.H (L b i) (D.clock a.α b₁ b₂) w₀ p)
    (hs : D.s = clock (T b) ((Y x).speed a.α i) (F.S x))
    (hclock : s.clock = clock (T b) ((Y x).speed a.α i))
    (hS : ∀ g, s.scheme.V g = p₀.pick hm hp (cap_nonneg a.C (L b i)) g)
    (hstd : D.Standard w hm hp b₁ b₂ a.H a.C (Motion.price φ a.α w₀ K) B δ n₁)
    (hr : ∀ z ≤ rounds (mass a.C (L b i)), (s.scheme.run s.row z).Reflects)
    (hrow : s.row.u = PreparedYoung.Packet.primitive
      ((D.clock a.α b₁ b₂).admissible (cap_nonneg a.C (L b i)))
      (radius a.α 30 (L b i)) p s.lead s.tail)
    (hlift : ∀ z ∈ Finset.Icc 2 p, ∀ x', ∀ y : domain e,
      YoungStrip.eval (grid a.H (L b i)) (ENNReal.ofReal (cap a.C (L b i)))
        (D.clock a.α b₁ b₂).W w₀ x' (D.clock a.α b₁ b₂).left y (s.tail z) =
        ((D.clock a.α b₁ b₂).r D.s : ℂ)^z * Carrier.synth s.coeff z x' y)
    (hF : Leading w σ w₀ b₁ b₂ M k D a.H a.C s.base)
    (hβ : 0 ≤ PacketBudget.ballPower a.α w₀)
    (hctrl : Controlled s.scheme (observation w σ w₀) s.row
      (PacketBudget.ballPower a.α w₀) gain)
    (hw : Carrier.WaveAt a.α e R ρ H₁ (nextScale (L b i)) Ω c₁ φ h p T₀ C₂ C₁ CQ ω f Z)
    (hcoeff : s.coeff = Carrier.prim a.α e ω (nextScale (L b i) ^ (-40:ℝ)) φ p Z) :
    let hP := project_cont P
    let Wb := bg.family F (T_pos b) hP x
    let Zb := bg.sheet (F.frame x) (T_pos b) (continuous_slice (p := a.tune 8) (X := EarlyEnergy.project P) hP x)
    let lam := TimeChange.freq F.f (T b) (Y x).F.g
    LateInput a e κ K₁ C₀ c Dg Q₀ F.f (F.S x) φ i (Y x)
      (project P x) (θ x) (s.graph Zb) Zb →
    InitialInput a e (L b i) (F.S x) φ A (fun _ => 1) u Wb (s.profile Zb φ lam) := by
  intro hP Wb Zb lam hlate
  obtain ⟨_,_,_,_,_,_,ha,_,hZ,_⟩ := hlate
  have hx := (ht.1 x).2.2.1.2
  have hread := read D p₀ s htime hs hclock hS hstd hr hrow hlift
  have hthin := (hZ _ (left_mem_Icc.mpr hx.le)).1
  have hinit := he.run hφ hT bg (F.frame x) (T_pos b) (continuous_slice (p := a.tune 8) (X := EarlyEnergy.project P) hP x) hx
    D hc hD p₀ s hread hF hS hβ hctrl hw hcoeff ha hthin
  rw [ht.frequency x] at hinit
  exact hinit

end GsqgSingular.MovingProfile
end
