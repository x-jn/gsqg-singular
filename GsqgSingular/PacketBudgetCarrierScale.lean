/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrierExtraction

@[expose] public section

/-!
# The scale test instantiated with the carrier's exact coefficient mass

On the early clock the horizontal scale may be as large as Q to
a prescribed positive power. On the late clock the scale is bounded.
The power used for both losses is fixed before taking the strip scale
to infinity. The amplitude threshold contains the whole early interval,
including its endpoint.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Filter StripTimes

variable {p m a : ℕ} {α ε c Ω A B Q : ℝ} {D : coefficientData}

theorem scale_power {q A Ω U : ℝ} (hQ : 0 < q) (hΩ : 1 ≤ Ω) (h : Ω ≤ q^A)
    (hu : 0 ≤ U) (hq : U ≤ q) (m : ℕ) :
    Ω^(m+1) * U ≤ q ^ (A * ((m+1:ℕ):ℝ) + 1) := by
  rw [Real.rpow_add hQ,Real.rpow_one,Real.rpow_mul hQ.le,Real.rpow_natCast]
  exact mul_le_mul (pow_le_pow_left₀ (zero_le_one.trans hΩ) h _) hq hu (by positivity)

theorem carrier_room (ha : 1 < α) (hu : α < 2) (hc : 0 < c)
    (hA : 0 < A) (hΩ : 1 ≤ Ω) (hB : 0 ≤ B) (hQ : 0 ≤ Q)
    (hD : ∀ b, ∀ z ∈ Carrier.pairs p, 0 ≤ D b z) (a m : ℕ) (ρ : ℝ) :
    ∀ᶠ l : ℝ in atTop,
      let d := radius α 20 l
      let Δ := radius α 30 l
      let μ := nextScale l ^ (-40:ℝ)
      8 ≤ d ∧ 1 ≤ Δ ∧ 0 < μ ∧ μ ≤ 1 ∧
      ∀ W Γ : ℝ, ((W = edge c l ∧ Γ = q l ^ A) ∨ (W = start l ∧ Γ = Ω)) →
        let M := packetMass p a m ρ Γ B D
        1 ≤ Γ ∧ W ≤ μ ∧ W*M ≤ 1/8 ∧
        d/Δ * (Γ^(m+1) * kernelScale α m Q * 2^m * M * markedMoment m) ≤ epsilon l^3 := by
  let P := A * ((m+1:ℕ):ℝ) + 1
  let M₀ := packetMass p a m ρ Ω B D
  have hp : 0 < P := by unfold P; positivity
  have hh := commutator_threshold ha hu hc hp m P M₀
  filter_upwards [hh,radius_large (zero_lt_one.trans ha) hu (by norm_num : (1:ℝ) ≤ 20)
      (by norm_num : (0:ℝ)<1/8) 0,
    edge_bounds hc (by linarith : c < (2*c+2)/2),
    tendsto_next.eventually_ge_atTop 1,
    tendsto_q.eventually ((tendsto_rpow_atTop hA).eventually_ge_atTop Ω),
    tendsto_q.eventually_ge_atTop (packetMass p a m ρ 1 B D),
    tendsto_q.eventually_ge_atTop (kernelScale α m Q)] with l ht hd he hL hq hb hR
  intro d Δ μ
  rw [Real.rpow_zero] at hd
  have hμ : 0 < μ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL) _
  have hs : start l ≤ μ := Real.rpow_le_rpow_of_exponent_le hL (by norm_num : (-78:ℝ) ≤ -40)
  refine ⟨by unfold d; linarith only [hd],ht.2.1,hμ,
    Real.rpow_le_one_of_one_le_of_nonpos hL (by norm_num),?_⟩
  intro W Γ hw M
  have hΓ : 1 ≤ Γ ∧ Γ ≤ q l ^ A := by
    rcases hw with ⟨_,rfl⟩|⟨_,rfl⟩
    · exact ⟨hΩ.trans hq,le_rfl⟩
    · exact ⟨hΩ,hq⟩
  have hW : 0 ≤ W ∧ W ≤ μ := by
    rcases hw with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact ⟨he.1.le,he.2.1.trans hs⟩
    · exact ⟨he.1.le.trans he.2.1,hs⟩
  have hm : 0 ≤ M := packetMass_nonneg a m ρ hΓ.1 hB hD
  have hM : M ≤ q l ^ P := by
    unfold M
    rw [packetMass_scale]
    exact scale_power (q_pos l) hΓ.1 hΓ.2 (packetMass_nonneg a m ρ le_rfl hB hD) hb m
  have hk := scale_power (q_pos l) hΓ.1 hΓ.2 (scale_nonneg ha hu m hQ) hR m
  refine ⟨hΓ.1,hW.2,ht.2.2 W M _ hW.1 hm ?_ hk⟩
  rcases hw with ⟨he₀,_⟩|⟨he₀,hg⟩
  · exact Or.inl ⟨he₀.le,hM⟩
  · exact Or.inr ⟨he₀.le,le_of_eq (by unfold M M₀; rw [hg])⟩

end GsqgSingular.PacketBudget
