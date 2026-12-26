/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyCarrier

@[expose] public section

/-!
# Uniform jets of the initial graph difference at a fixed scale

Keeping the order-dependent constant explicit permits the same
starting scale at every order. The high-order assumptions concern
only the carrier, the linear trace and the selected increments.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 145000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1200000
open Set Filter
namespace GsqgSingular.LateProfile.Fixed
open EarlyEnergy EarlyEnergy.Stream
open GraphLevel GraphLevel.Estimates
open StripTimes (q q_pos q_ge_one nextScale)
open PacketBudget (rounds mass radius coefficientData tendsto_next)
open PreparedYoung (packetGrid)
open LateGraph (eta)

variable {a : Parameters} {e l Ω : ℝ} {φ : ℝ → ℝ} {p : ℕ}
    {T : coefficientData} {A : ℕ → ℝ}

def ready (a : Parameters) (l : ℝ) : Prop :=
  1 ≤ nextScale l ∧ Real.exp (-a.c*nextScale l) ≤ nextScale l ^ (-40:ℝ) ∧
  Joining.Room (a.tune 8) a.H (StripTimes.exponent a.α) l (q l ^ StripTimes.exponent a.α)

theorem eventually_ready (a : Parameters) : ∀ᶠ l in atTop, ready a l := by
  filter_upwards [Joining.room (a.tune 8) (zero_le_one.trans a.strain)
    (le_refl (StripTimes.exponent a.α)),tendsto_next.eventually_ge_atTop 1,
    tendsto_next.eventually (PacketBudget.power_exp_small 1 0 (-40) a.decay zero_lt_one)]
    with l hr hL hμ
  simp only [Real.rpow_zero,one_mul] at hμ
  exact ⟨hL,hμ,hr _ rfl⟩

abbrev Trace (a : Parameters) (e l : ℝ) (φ : ℝ → ℝ) :=
  Joining.Initial a.α a.C a.H a.c e l φ

def raw (z : Trace a e l φ) : Event → ℝ :=
  Primitive.graph z.b (z.u (rounds (mass a.C l)))

def core (a : Parameters) (l : ℝ) :=
  Primitive.radius (radius a.α 30 l) (rounds (mass a.C l))

theorem room (h : ready a l) :
    core a l < halfPeriod a.H l := by
  have hw := zero_lt_one.trans_le h.2.2.width
  exact (Primitive.radius_le_edge hw _).trans_lt h.2.2.edge

theorem overlap (h : ready a l) (z : Trace a e l φ) :
    Plane.Overlap e z.I (core a l) (halfPeriod a.H l) (raw (a := a) z) z.b := by
  have hh := h.2.2
  exact (Primitive.symmetry_support hh.half (zero_lt_one.trans_le hh.width)
    hh.edge z.localized z.symm z.period z.symmStep z.periodStep z.odd z.step).2.1

theorem graph_bound (he : 0 < e) (h : Band.Bump e φ)
    (hT : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ T b z)
    (a : Parameters) (A : ℕ → ℝ) (Ω : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {l : ℝ}, ready a l → ∀ z : Trace a e l φ,
      Joining.CarrierPart z Ω p T → Joining.PairJets z A →
      Bounded (domain e) (m+1) (C * (q l ^ max 0 (A m) * z.re))
        (slice (raw (a := a) z) z.t - slice z.b z.t) := by
  obtain ⟨B,hB,hcut⟩ := Window.cutoff_bound (m+2)
  obtain ⟨Q,hQ⟩ := GraphKernel.signed_profileJet h (m+2)
  let D := 2^(m+1) * Carrier.primitiveTraceCost p (m+1) Ω a.α Q B T
  let U := max 1 D
  have hU : 1 ≤ U := le_max_left _ _
  have hU' := zero_le_one.trans hU
  have hB' := zero_le_one.trans hB
  refine ⟨Initial.cost (m+1) B * U,
    mul_nonneg (Initial.cost_nonneg _ hB') hU',?_⟩
  intro l hh z hc hj
  obtain ⟨ω,r,f,Z,hZ,h₀,h₁,hω,hΩ,hsize,h₂,hre,hD⟩ := hc
  let Δ := radius a.α 30 l
  let G := packetGrid a.H l
  let N := rounds (mass a.C l)
  let η : ℕ → ℝ → ℝ := eta G Δ
  have hΔ : 1 ≤ Δ := hh.2.2.width
  have hcell (i) (hi : i ≤ N) : Primitive.radius Δ i < G.period/2 :=
    ((Primitive.radius_mono (zero_lt_one.trans_le hΔ) hi).trans_lt (room hh)).trans_eq hh.2.2.half
  have hη (i : ℕ) (hi : i ≤ N) :
      Bounded (domain e) (m+2) B (fun z => η i z.1) := by
    obtain ⟨hη,hjets⟩ := hcut (G := G) hΔ (hcell i hi)
    exact Window.horizontal_bound he hη hjets
  obtain ⟨hs,hs'⟩ := hcut (G := G) hΔ (hcell 0 (Nat.zero_le _))
  have hcut' : Carrier.Cutoff (η 0) (m+2) B := ⟨hs,fun i hi x => hs' i hi x⟩
  have hpos := Real.rpow_pos_of_pos (zero_lt_one.trans_le hh.1) (-40)
  have hle := Real.rpow_le_one_of_one_le_of_nonpos hh.1 (by norm_num : (-40:ℝ) ≤ 0)
  obtain ⟨hd,hreg⟩ := Initial.localized_bound hZ h₀ h₁ hω hΩ hpos hle hT hsize
    h₂ (hre.trans (z.small.trans hh.2.1)) hQ hcut'
  let L := q l ^ max 0 (A m) * z.re
  have hm : m+2 ≤ order m + 2 := Nat.add_le_add_right
    ((Nat.le_add_right m 3).trans (le_max_right _ _)) 2
  have hL : z.re ≤ L :=
    le_mul_of_one_le_left z.amp (Real.one_le_rpow (q_ge_one _) (le_max_left _ _))
  have hL' := z.amp.trans hL
  have hv : q l ^ A m * z.re ≤ U * L :=
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow_of_exponent_le (q_ge_one l) (le_max_right 0 (A m))) z.amp).trans
      (le_mul_of_one_le_left hL' hU)
  have h₃ := mul_le_mul (show D ≤ U from le_max_right _ _) (hre.trans hL) h₂ hU'
  dsimp only [D] at h₃
  rw [mul_assoc (2^(m+1):ℝ)] at h₃
  obtain ⟨hF,hv'⟩ := hj m
  rw [mul_assoc]
  refine Initial.graph_trace (u := z.u) (v := z.v) (t := z.t) (R := z.D)
    he (mul_nonneg hU' hL') hB' hη ((hF.truncate hm).enlarge hv)
    (fun i hi => ((hv' i hi).truncate hm).enlarge
      (mul_le_mul_of_nonneg_right hv (by positivity))) z.seed
    (fun i hi => z.step i hi z.t z.time) ?_ (hreg.enlarge h₃) z.b
  intro x y hy
  rw [funext (fun s => hD s y hy)]
  exact hd x y

end GsqgSingular.LateProfile.Fixed
