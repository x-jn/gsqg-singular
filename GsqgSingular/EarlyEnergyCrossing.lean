/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.EarlyEnergyLate
public import GsqgSingular.PreparedYoungScale

@[expose] public section

/-!
# Width, period and frequency at the early joining time

The entire primitive correction fits into the central period and
inside the early support radius, with lower frequency bound one.
These checks hold before the finite trial and its clock are chosen.
-/

noncomputable section
open Set Filter Real
namespace GsqgSingular.EarlyEnergy.Stream.Joining
open StripTimes (q q_ge_one exponent)
open PacketBudget (rounds radius mass)
open PreparedYoung (packetGrid)
open LateProfile (halfPeriod)
open LateProfile.Initial (joiningExponent)

variable {p : Tuning} {H A B e l lam : ℝ} {φ : ℝ → ℝ}

theorem period (H l : ℝ) : halfPeriod H l = (packetGrid H l).period/2 := by
  change π * PacketBudget.cells H l = 2*π*(PacketBudget.cells H l:ℝ)/2
  ring

structure Room (p : Tuning) (H A l lam : ℝ) : Prop where
  half : halfPeriod H l = (packetGrid H l).period/2
  width : 1 ≤ radius p.α 30 l
  edge : LateProfile.Primitive.edge (radius p.α 30 l) (rounds (p.M l)) < halfPeriod H l
  lower : 1 ≤ lam
  inner : LateProfile.Primitive.radius (radius p.α 30 l) (rounds (p.M l)) < 1*p.R l
  upper : |lam| ≤ q l ^ A

theorem room (p : Tuning) (hH : 0 ≤ H) (hA : exponent p.α ≤ A) :
    ∀ᶠ l : ℝ in atTop, ∀ lam : ℝ, lam = q l ^ exponent p.α → Room p H A l lam := by
  have hC := zero_le_one.trans p.mass
  filter_upwards [PacketBudget.cell_step p.lower p.upper hH hC,
    LateProfile.packet_room p.lower p.upper hH hC zero_lt_one A 0]
    with l hΔ hb lam hlam
  have h₁ : 1 ≤ lam := by
    rw [hlam]
    have hα := zero_lt_one.trans p.lower
    exact Real.one_le_rpow (q_ge_one l) (by unfold exponent; positivity)
  have h₂ : |lam| ≤ q l ^ A := by
    rw [abs_of_pos (zero_lt_one.trans_le h₁),hlam]
    exact Real.rpow_le_rpow_of_exponent_le (q_ge_one l) hA
  obtain ⟨_,_,_,_,_,_,_,he,hr⟩ :=
    hb (N := rounds (p.M l)) (Δ := radius p.α 30 l) (d := p.d l) (R := p.R l)
      (P := halfPeriod H l) rfl rfl rfl rfl le_rfl h₂
  exact ⟨period _ _,hΔ.1,he,h₁,hr,h₂⟩


theorem at_join (p : Tuning) (hH : 0 ≤ H) (h : Band.Bump e φ) (he : 0 < e)
    (he' : e ≤ 1/10) (hA : exponent p.α ≤ A) (hB : 0 ≤ B)
    (hV : joiningExponent A p.m ≤ p.V) :
    ∀ᶠ l : ℝ in atTop, Provides p e A B l φ ∧
      ∀ lam : ℝ, lam = q l ^ exponent p.α → Room p H A l lam := by
  have ha := zero_lt_one.trans p.lower
  have hA' : 0 ≤ A := le_trans (by unfold exponent; positivity) hA
  exact (late p h he he' hA' hB hV).and (room p hH hA)

theorem at_join_thresholds (a : Parameters) (hH : 0 ≤ H) (h : Band.Bump e φ)
    (he : 0 < e) (he' : e ≤ 1/10) (A B D V r : ℕ → ℝ)
    (hA : ∀ i, exponent a.α ≤ A i) (hB : ∀ i, 0 ≤ B i)
    (hV : ∀ i, joiningExponent (A i) (order i) ≤ V i) :
    ∃ u : ℕ → ℝ, Monotone u ∧ (∀ i, r i ≤ u i) ∧
      ∀ i l, u i ≤ l →
        let p := (a.adjust (D i) (V i)).tune i
        Provides p e (A i) (B i) l φ ∧
        ∀ lam : ℝ, lam = q l ^ exponent a.α → Room p H (A i) l lam :=
  order_thresholds (fun i => at_join ((a.adjust (D i) (V i)).tune i)
    hH h he he' (hA i) (hB i) ((hV i).trans (le_max_right _ _))) r

end GsqgSingular.EarlyEnergy.Stream.Joining
