/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungPrice
public import GsqgSingular.PreparedYoungStrong

@[expose] public section

/-!
# Localized carrier estimates

Every differentiated mask pays its true first moment. Constants may
depend on the fixed degree and the cutoff but are independent of the
frequency lattice and the starting time.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 950000
open Set Real Filter
open scoped ENNReal
namespace GsqgSingular.PreparedYoung.Packet
open Horizontal Horizontal.VerticalJet Horizontal.Capped
open LateGraph (Moving CutBound)
open StripTimes (epsilon q nextScale)
open PacketBudget (radius radius_pos)

variable {G : Grid} {P : Moving} {E : Set ℝ} [CompactSpace E] {m i p : ℕ}
    {K Δ B c N C D : ℝ}

section
variable {u v : P.Paths G K E m} {Z V : ℕ → P.Paths G K E m}

def remCost (p : ℕ) (B N C D : ℝ) :=
  B*N + (∑ j ∈ Finset.Icc 2 p, (B * log 2)^j * C) +
    ∑ j ∈ Finset.Icc 2 p, (j:ℝ) * (B * ((B * log 2)^(j-1)*D))

theorem differentiated_cost {F : P.Time → ℝ} (hK : 0 ≤ K)
    (hb : CutBound G Δ 0 m K P.base B c) (hΔ : 0 < Δ) (hu : Moment C F u) :
    Moment (B*C) (fun t => F t/Δ) (dx (P.admissible hK) Δ u) := by
  have ht := (hu.dx (P.admissible hK) hb).scale (D:=Δ) (H:=fun t => F t/Δ)
    hΔ.le (fun t => (mul_div_cancel₀ (F t) hΔ.ne').ge)
  rwa [← mul_assoc,mul_div_cancel₀ _ hΔ.ne'] at ht


theorem derivative_cost (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hΔ : 0 < Δ) (hv : ∀ j ∈ Finset.Icc 2 p, Moment D (square P 40) (V j)) :
    Moment (∑ j ∈ Finset.Icc 2 p, (j:ℝ) * (B * ((B * log 2)^(j-1)*D)))
      (fun t => square P 40 t / Δ) (derivativePart (P.admissible hK) Δ p V) := by
  unfold derivativePart
  refine Moment.sum fun j hj => ?_
  have hp := (hv j hj).layer (P.admissible hK) hb (j-1)
  simpa only [Complex.norm_natCast] using (differentiated_cost hK hb hΔ hp).smul (j:ℂ)

theorem rem_cost (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hΔ : 0 < Δ) (hv : Moment N (linear P i) v)
    (hz : ∀ j ∈ Finset.Icc 2 p, Moment C (square P 2) (Z j))
    (hw : ∀ j ∈ Finset.Icc 2 p, Moment D (square P 40) (V j)) :
    Moment (remCost p B N C D) (remSize P i Δ) (remainder (P.admissible hK) Δ p v Z V) := by
  have h₀ := differentiated_cost hK hb hΔ hv
  have h₁ := Moment.series (P.admissible hK) hb hz
  have h₂ := derivative_cost hK hb hΔ hw
  unfold remCost remainder
  refine ((h₀.mono le_rfl ?_).add (h₁.mono le_rfl ?_)).add (h₂.mono le_rfl ?_)
  · intro t
    exact le_trans (le_add_of_nonneg_right (square_pos _ _ _).le)
      (le_add_of_nonneg_right (div_nonneg (square_pos ..).le hΔ.le))
  · intro t
    exact le_trans (le_add_of_nonneg_left (div_nonneg (linear_pos ..).le hΔ.le))
      (le_add_of_nonneg_right (div_nonneg (square_pos ..).le hΔ.le))

  · intro t
    exact le_add_of_nonneg_left (add_nonneg
      (div_nonneg (linear_pos P i t).le hΔ.le) (square_pos P 2 t).le)

theorem initial_cost (hK : 0 ≤ K) (hb : CutBound G Δ 0 m K P.base B c)
    (hΔ : 1 ≤ Δ) (hr : P.r₀ ≤ P.L^(-78:ℝ)) (hp : P.Q^i ≤ exp (P.h * P.S))
    (hu : Moment N (linear P i) u) (hv : Moment N (linear P i) v)
    (hz : ∀ j ∈ Finset.Icc 2 p, Moment C (square P 2) (Z j))
    (hw : ∀ j ∈ Finset.Icc 2 p, Moment D (square P 40) (V j)) :
    Moment (B * log 2 * N + 3 * remCost p B N C D) (fun _ => P.r₀)
      (initial (P.admissible hK) Δ p u v Z V) := by
  rw [decompose]
  have h₀ := (hu.win (P.admissible hK) hb).mono le_rfl (linear_bound hp)
  have h₁ := (rem_cost hK hb (zero_lt_one.trans_le hΔ) hv hz hw).scale
    (D:=3) (H:=fun _ => P.r₀) (by norm_num) (rem_bound hr hp hΔ)
  exact h₀.add h₁

theorem ordinary_project {W : Weights P.Time} {u₀ : P.Paths G K E (m+1)}
    {w : Paths G K W E m} {F : P.Time → ℝ} (h : Moment C F u₀)
    (hK : 0 ≤ K) (hρ : ∀ t, W.ρ t ≤ P.radius t) (hω : ∀ t, W.ω t ≤ 1)
    (hw : ∀ t, W.w t = 1) (he : ∀ i, Horizontal.Capped.coeff w i = Horizontal.Capped.coeff (project u₀) i)
    (hD : 0 ≤ D) (hf : ∀ t, F t ≤ D) : ‖w‖ ≤ C * D := by

  have h' : Moment C F (project u₀) := by
    obtain ⟨g,hs,hg,hc,hu⟩ := h
    refine ⟨g,hs,hg,hc,fun j t => le_trans ?_ (hu j t)⟩
    rw [project_coeff]
    refine mul_le_mul ?_ ?_ (norm_nonneg _) (PacketBudget.gridWeight_pos ..).le
    · unfold PacketBudget.gridWeight PacketBudget.multiplier
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (le_add_of_nonneg_right (abs_nonneg _)) (Nat.le_succ m))
        (exp_pos _).le
    exact (ContinuousLinearMap.le_opNorm _ _).trans ((mul_le_mul_of_nonneg_right
      (norm_derivativeCLM_le ..) (norm_nonneg _)).trans_eq (one_mul _))
  exact h'.ordinary hK hρ hω hw he hD hf

end

variable {Ω l A ε : ℝ} {S : P.Stretch}
    {v : P.Paths G K (domain ε) (m+1)}
    {Z V : ℕ → P.Paths G K (domain ε) (m+1)}

theorem rem_strong (hK : 0 ≤ K) (hb : CutBound G Δ 0 (m+1) K P.base B c)
    (hΔ : 0 < Δ) (hr : P.r₀ ≤ P.L^(-78:ℝ)) (hp : P.Q^i ≤ exp (P.h * P.S))
    (hΩ : 1 ≤ Ω) (hcost : q l ^ A / Δ ≤ epsilon l ^ 3)
    (he : q l ^ A * exp (-(P.h * P.S)) ≤ epsilon l ^ 3) (he' : epsilon l ≤ 1)
    (hA : ∀ t, max 1 (S.lam t) ≤ q l ^ A)
    (hl : ∀ t : P.Time, (t:ℝ) ∈ P.J → S.lam t ≤ Ω)
    (hv : Moment N (linear P i) v)
    (hz : ∀ j ∈ Finset.Icc 2 p, Moment C (square P 2) (Z j))
    (hw : ∀ j ∈ Finset.Icc 2 p, Moment D (square P 40) (V j)) :

    Strong P S (((m+1:ℝ)*(Ω+3))*remCost p B N C D) (highSize P l)
      (project (remainder (P.admissible hK) Δ p v Z V)) :=
  (rem_cost hK hb hΔ hv hz hw).strong S hK (by linarith) fun t =>
    high_bound hr hp hΔ hΩ hcost he he' t (le_max_of_le_left zero_le_one)
      (hA t) (fun ht => max_le hΩ (hl t ht))

end GsqgSingular.PreparedYoung.Packet
