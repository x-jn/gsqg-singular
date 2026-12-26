/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetParametric
public import GsqgSingular.PacketBudgetCarrierMoving

@[expose] public section

/-!
# Continuously matched cutoff errors for a fixed terminal carrier

The same window, vertical data and frequency apply on the entire
parameter space. Both errors are controlled and continuous in the
extended lattice norm.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet Filter Set StripTimes
open LateGraph (Moving)
open Propagator (extendLeft)
open FirstScale (growth)
open scoped Topology
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1250000

variable {m p : ℕ} {α ε R E c H C : ℝ}
    {φ : ℝ → ℝ} {D : coefficientData}

def TrackedAt (l α ε H C E c ω : ℝ) (m p : ℕ) (φ χ : ℝ → ℝ) (Z : Carrier.Coeff) : Prop :=
  ∀ {F : Type*} [TopologicalSpace F] (a : ℝ) (P : F → Moving) (lam B : F → ℝ → ℝ),
    (∀ x, TimeChange.Evolution (P x).a (q l) (P x).S (P x).f E (lam x) (B x)) →
    (∀ x, (P x).f = ω) → (∀ x, (P x).r₀ = start l) →
    (∀ x, (P x).h = growth ω (nextScale l)) →
    (∀ x, c * nextScale l ≤ (P x).h * (P x).S) →
    (∀ x, a ≤ (P x).a) →
    (∀ x, TendstoUniformlyOn (fun y => extendLeft (P y).a (lam y))
      (extendLeft (P x).a (lam x)) (𝓝 x) (Icc a 0)) →
    (∀ x, TendstoUniformlyOn (fun y => extendLeft (P y).a (B y))
      (extendLeft (P x).a (B x)) (𝓝 x) (Icc a 0)) →
    let G := LateGraph.grid H l
    let η := LateGraph.eta G (radius α 30 l) 0
    TrackedWork P a G (cap C l) ε m lam
      (fun s b x y => (packetError χ (radius α 20 l) α φ s Z p b η x y:ℂ)) (epsilon l^3) ∧
    TrackedWork P a G (cap C l) ε m lam
      (fun s b => trailingError χ (radius α 20 l) α φ s Z p b η) (epsilon l^3)

theorem prescribed_tracked (s : Band.Scales (α-1) R ε) (hφ : Band.Bump ε φ)
    (hp : 1 ≤ p) (hm : 0 < m) (hH : 0 ≤ H) (hC : 0 ≤ C) (hc : 0 < c) (hE : 0 < E)
    (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) :
    ∀ᶠ l : ℝ in atTop, ∀ (ω : ℝ) (Z : Carrier.Coeff), ω ≤ R →
      Carrier.Region α ε ω φ → (∀ j k, Carrier.Regular ε (Z j k)) → (∀ j, Z j 0 = 0) →
      (∀ u x y, (Carrier.displacement p Z u (x,y) : ℂ) = Carrier.polynomial p Z u x y) →
      Carrier.Controlled p ε (nextScale l ^ (-40:ℝ)) Z D →
      ∀ χ : ℝ → ℝ, GraphKernel.Window χ → TrackedAt l α ε H C E c ω m p φ χ Z := by
  have ha : 1 < α := by linarith only [s.exponent.1]
  have hu : α < 2 := by linarith only [s.exponent.2]
  have hρ : 0 < R/16 := div_pos s.Rpos (by norm_num)
  have hΓ : 0 < (⌈E⌉₊:ℝ) := by exact_mod_cast (Nat.ceil_pos.mpr hE)
  have hΩ : 1 ≤ R+1 := le_add_of_nonneg_left s.Rpos.le
  obtain ⟨N,_,hF,_,ht⟩ := LateGraph.pk_cut ha hu hH hC hρ
  have hw := controlled_windows s hφ hm m hc hΓ hΩ (hF (m+m+1)).le hρ.le hD
  have hw' := trailing_windows hp s hφ hm m hc hΓ hΩ (hF (m+m+1)).le hρ.le hD
  filter_upwards [tendsto_next.eventually_ge_atTop 1,ht,hw,hw'] with l hL hcut he he'
  intro ω Z hω hR hZ hz hreal hsize χ hχ F _ a P lam B h hf hr hh hg hstart hsc hbc
  have hK : 0 ≤ cap C l := sq_nonneg _
  let G := LateGraph.grid H l
  let Δ := radius α 30 l
  obtain ⟨hs,hb₀,hf₀,hb₁,hη⟩ := cut_zero hK hρ.le (hF _).le
    (hcut (m+m+1) 0 (Nat.zero_le _))
  have hχ₁ : ∀ s, χ s ≠ 0 → |s| ≤ 1 :=
    fun _ hn => le_of_not_gt fun hy => hn (hχ.zero _ hy.le)
  have hf' (x) := (hf x).le.trans hω
  have hh' (x) : (P x).h ≤ R := by
    rw [hh,growth]
    exact (div_le_iff₀ (pow_pos (zero_lt_one.trans_le hL) 40)).mpr
      (hω.trans (le_mul_of_one_le_right s.Rpos.le (one_le_pow₀ hL)))
  have hhc : Continuous fun x => (P x).h :=
    continuous_const (y := growth ω (nextScale l)) |>.congr fun x => (hh x).symm
  constructor
  · apply select_tracked s.pos s.thin hL s.Rpos hK h hf' hr hh' hg hstart hhc hsc hbc
    exact he ω Z hR hZ hz hreal hsize G (cap C l)
      (LateGraph.etaCoeff G Δ 0) (LateGraph.eta G Δ 0) χ hK hχ.smooth.continuous.measurable
      hχ.bound hχ.one hχ₁ hs hb₀ hf₀ hb₁ hη
  · apply select_tracked s.pos s.thin hL s.Rpos hK h hf' hr hh' hg hstart hhc hsc hbc
    exact he' ω Z hR hZ hz hreal hsize G (cap C l)
      (LateGraph.etaCoeff G Δ 0) (LateGraph.eta G Δ 0) χ hK hχ.smooth.continuous.measurable
      hχ.bound hχ.one hχ₁ hs hb₀ hf₀ hb₁ hη

end GsqgSingular.PacketBudget
