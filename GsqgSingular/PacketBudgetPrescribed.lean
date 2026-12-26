/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetMoving
public import GsqgSingular.PacketBudgetCarrierLate

@[expose] public section

/-!
# A uniform estimate for any controlled carrier chosen at the terminal frequency

The threshold is fixed before the choice of evolution, shear, terminal
wave or cutoff of the Green kernel. This permits the same carrier to
be used in the cancellation identity and in the extraction estimate.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes Horizontal.VerticalJet
open LateGraph (Moving)
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512

variable {m p : ℕ} {α ε R E c H C : ℝ}
    {φ : ℝ → ℝ} {D : coefficientData}

def MovingCommutator (P : Moving) (l α ε H C : ℝ) (m p : ℕ)
    (φ χ lam : ℝ → ℝ) (Z : Carrier.Coeff) : Prop :=
  let G := LateGraph.grid H l
  let η := LateGraph.eta G (radius α 30 l) 0
  ∃ U : P.Paths G (cap C l) (domain ε) m,
    ‖U‖ ≤ 2 * epsilon l^3 ∧ P.workMass U ≤ 4 * epsilon l^3 ∧
    ∀ (t : P.Time) x (y : domain ε), workValue U x t y =
      (packetError χ (radius α 20 l) α φ (lam t) Z p (P.r t) η x y:ℂ)

set_option maxHeartbeats 650000 in
theorem prescribed_commutator (s : Band.Scales (α-1) R ε) (hφ : Band.Bump ε φ)
    (hm : 0 < m) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : 0 < c) (hE : 0 < E)
    (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) :
    ∀ᶠ l : ℝ in atTop, ∀ (P : Moving) (lam B : ℝ → ℝ),
      TimeChange.Evolution P.a (q l) P.S P.f E lam B →
      P.f ≤ R → P.r₀ ≤ start l → c * nextScale l ≤ P.h * P.S →
      ∀ Z : Carrier.Coeff, Carrier.Region α ε P.f φ →
      (∀ j k, Carrier.Regular ε (Z j k)) → (∀ j, Z j 0 = 0) →
      (∀ u x y, (Carrier.displacement p Z u (x,y) : ℂ) = Carrier.polynomial p Z u x y) →
      Carrier.Controlled p ε (nextScale l ^ (-40:ℝ)) Z D →
      ∀ χ : ℝ → ℝ, Measurable χ → (∀ s, |χ s| ≤ 1) →
        (∀ s, |s| ≤ 1/2 → χ s = 1) → (∀ s, χ s ≠ 0 → |s| ≤ 1) →
        MovingCommutator P l α ε H C m p φ χ lam Z := by
  have ha : 1 < α := by linarith only [s.exponent.1]
  have hu : α < 2 := by linarith only [s.exponent.2]
  have hρ : 0 < R/16 := div_pos s.Rpos (by norm_num)
  have hΓ : 0 < (⌈E⌉₊:ℝ) := by exact_mod_cast (Nat.ceil_pos.mpr hE)
  have hΩ : 1 ≤ R+1 := le_add_of_nonneg_left s.Rpos.le
  obtain ⟨F,c₁,hF,_,ht⟩ := LateGraph.pk_cut ha hu hH hC hρ
  have hw := controlled_windows s hφ hm m hc hΓ hΩ (hF (m+m+1)).le hρ.le hD
  filter_upwards [ht,hw] with l hcut he P lam B h hf hr hg Z hR hZ hz hreal hsize χ hχ hb h₀ h₁
  let G := LateGraph.grid H l
  let Δ := radius α 30 l
  let : Nonempty P.Time := Moving.time_nonempty P
  have hK : 0 ≤ cap C l := sq_nonneg _
  obtain ⟨hs,hb₀,hf₀,hb₁,hη⟩ := cut_zero hK hρ.le (hF _).le
    (hcut (m+m+1) 0 (Nat.zero_le _))
  exact moving_work (err := fun σ r x y =>
    (packetError χ (radius α 20 l) α φ σ Z p r (LateGraph.eta G Δ 0) x y:ℂ))
    P h hf hr hg s.pos s.thin hK
    (he P.f Z hR hZ hz hreal hsize G (cap C l)
      (LateGraph.etaCoeff G Δ 0) (LateGraph.eta G Δ 0) χ hK hχ hb h₀ h₁ hs hb₀ hf₀ hb₁ hη P.Time)

end GsqgSingular.PacketBudget
