/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.LateStartOperators
public import GsqgSingular.LateStartPowers

@[expose] public section

/-!
# Linear errors and the omitted tail at the two time prices
-/

noncomputable section
set_option synthInstance.maxHeartbeats 150000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 1000000
open Set Real
open scoped ENNReal
namespace GsqgSingular.LateStart
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open PreparedYoung.Packet

variable {P : Moving} {G : Grid} {K R J e δ θ Δ B b A τ : ℝ} {m p : ℕ}
    {E : Set ℝ} [CompactSpace E]
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    (O : Observation E m H) (hK : 0 ≤ K)
    (F T : P.Diagonal E m) (β : C(P.Time,ℂ))
    (Z Pr : ℕ → P.Paths G K E m)

theorem trailing_small (h : Margin R e θ) (hy : P.yCost m ≤ R)
    (he : e ≤ 1) {u : P.Paths G K E m} (hu : ‖u‖ ≤ 2*e^3) :
    P.Y O u ≤ θ := by
  refine (P.Y_upper O _).trans ?_
  apply h.late (n := 0) (c := 2) (by decide) (by norm_num) (by norm_num) (P.yCost_pos m).le hy
  rw [pow_zero,mul_one]
  exact hu.trans (mul_le_mul_of_nonneg_left (pow_le_of_le_one h.2.1 he (by decide : 3 ≠ 0))
    (by norm_num))

theorem omitted_small (h : Margin R e θ) (h' : Margin J δ θ)
    (hy : P.D ≤ R) (he : P.re ≤ e) (ho : outerCost m ≤ J)
    (hβ : ∀ t, ‖β t‖ ≤ 1) (ht : τ ≤ δ) (ht' : τ ≤ 1)
    {u : P.Paths G K E m} (hi : P.sliceMass P.I u ≤ P.re*τ)
    (hj : ‖u‖ ≤ P.r₀*τ) :
    P.Y O (mult β u) ≤ θ+θ := by
  have hh := (Clip.early P).slice_clock β zero_le_one (fun t _ => hβ t) u
  have hl := (Clip.late P).slice_clock β zero_le_one (fun t _ => hβ t) u
  rw [one_mul] at hh hl
  refine (price_of_slices P O (hh.trans hi)
    (hl.trans ((P.sliceMass_le ..).trans hj))).trans (add_le_add ?_ ?_)
  · exact h'.late (n := 0) (c := 1) (by decide) (by norm_num) (by norm_num)
      (outerCost_pos _).le ho (by simpa using ht)
  · exact h.early (n := 0) (c := 1) (by decide) (by norm_num) (by norm_num)
      P.Dpos.le hy P.re_pos.le he (by simpa using ht')

theorem differentiated_small (h : Margin R e θ)
    (hy : P.yCost m ≤ R) (hf : F.cost ≤ R)
    (hb : CutBound G Δ 0 m K P.base B b) (hB : 0 ≤ B)
    (ha : B * log 2 ≤ A) (hB' : B/Δ ≤ R*e) (hΔ : 0 < Δ) (hc : cutoffMass p A Pr ≤ R) :
    P.Y O (F.act G K (derivativePart (P.admissible hK) Δ p Pr)) ≤ θ := by
  have hr := h.pos
  have he := h.2.1
  have hd := (F.norm_apply (G := G) (K := K)
    (derivativePart (P.admissible hK) Δ p Pr)).trans
    (mul_le_mul_of_nonneg_left (derivative_size hK Pr hb hB ha p) F.nonneg)
  refine (P.Y_upper O _).trans ?_
  apply h.late (n := 3) (c := 1) (by decide) (by norm_num) (by norm_num) (P.yCost_pos m).le hy
  have ha' : 0 ≤ A := (by positivity : 0 ≤ B * log 2).trans ha
  have hc₀ : 0 ≤ cutoffMass p A Pr := Finset.sum_nonneg fun _ _ => by positivity
  refine hd.trans ?_
  change F.cost * (B/Δ * cutoffMass p A Pr) ≤ _
  calc
    _ ≤ R * (R*e * R) := by gcongr
    _ = _ := by ring

theorem shifted_small (h : Margin R e θ) (h' : Margin J δ θ)
    (hy : P.D ≤ R) (he : P.re ≤ e) (ho : outerCost m ≤ J)
    (hf : F.cost ≤ R) (ht : T.cost ≤ R)
    (hb : CutBound G Δ 0 m K P.base B b) (hB : 0 ≤ B)
    (ha : B * log 2 ≤ A) (hβ : ∀ t, ‖β t‖ ≤ 1)
    (hi : tailMass P.I p A Z ≤ P.re*R)
    (hj : tailMass P.J p A Z ≤ P.r₀ * J^2)
    {C : ℝ} (hC : 0 ≤ C) (hC' : C ≤ 2*J*δ)
    (hc : ∀ u : P.Paths G K E m,
      P.sliceMass P.J (F.act G K u - mult β (T.act G K u)) ≤ C * P.sliceMass P.J u) :
    P.Y O (series (P.admissible hK) Δ p
      (fun j => F.act G K (Z j) - mult β (T.act G K (Z j)))) ≤ θ+θ := by
  have hr := h.pos
  have hj₀ := h'.pos
  have hδ := h'.2.1
  have hh := linear_tail hK Z (Clip.early P) hb hB ha p (F.act G K) (T.act G K) β
    (linear_early F T β zero_le_one (fun t _ => hβ t))
  have ht₀ : 0 ≤ F.cost + 1 * T.cost := add_nonneg F.nonneg (mul_nonneg zero_le_one T.nonneg)
  have hl := (linear_tail hK Z (Clip.late P) hb hB ha p (F.act G K) (T.act G K) β hc).trans
    ((mul_le_mul_of_nonneg_left hj hC).trans_eq
      (show C * (P.r₀ * J^2) = P.r₀ * (C * J^2) by ring))
  have hh' := hh.trans ((mul_le_mul_of_nonneg_left hi ht₀).trans_eq
    (show (F.cost + 1 * T.cost) * (P.re * R) = P.re * ((F.cost + 1 * T.cost) * R) by ring))
  refine (price_of_slices P O hh' hl).trans (add_le_add ?_ ?_)
  · apply h'.late (n := 3) (c := 2) (by decide) (by norm_num) (by norm_num)
      (outerCost_pos _).le ho
    exact (mul_le_mul_of_nonneg_right hC' (sq_nonneg _)).trans_eq (by ring)
  · apply h.early (n := 2) (c := 2) (by decide) (by norm_num) (by norm_num)
      P.Dpos.le hy P.re_pos.le he
    calc
      _ ≤ (R+1*R)*R := by gcongr
      _ = _ := by ring

variable {ε α Q d B' b' : ℝ} {φ χ : ℝ → ℝ}
    (O' : Observation (domain ε) m H) (S : P.Stretch)
    (w : Propagator.StripProfile α ε φ) (hm : 0 < m)
    (hp : GraphKernel.ProfileJet ε m (Propagator.signedProfile φ) Q)
    (B₀ B₁ : C(P.Time,ℝ)) (hχ : GraphKernel.Window χ)

theorem shear_small (h : Margin R e θ)
    (hy : P.yCost m ≤ R) (hm : (2:ℝ)^(m+1)-1 ≤ R)
    (hw : ‖w.heightJet m‖ ≤ R) (hb : ‖B₀-B₁‖ ≤ e)
    {v : P.Paths G K (domain ε) m} (hv : ‖v‖ ≤ R) :
    P.Y O' ((Moving.vertical (Moving.shear w m (B₀-B₁))).act G K v) ≤ θ := by
  have hr := h.pos
  have he := h.2.1
  refine (P.Y_upper O' _).trans ?_
  apply h.late (n := 3) (c := 1) (by decide) (by norm_num) (by norm_num) (P.yCost_pos m).le hy
  refine (linear_shear w B₀ B₁ v).trans ?_
  calc
    _ ≤ R * (e * R) * R := by gcongr
    _ = _ := by ring

open Moving.Stretch (data)
theorem fundamental_small (h : Margin R e θ)
    (hy : P.yCost m ≤ R) (hd : 1 ≤ d) (hΔ : 0 < Δ)
    (hb : CutBound G Δ 0 m K P.base B b) (hb' : CutBound G Δ 0 (m+1) K P.base B' b')
    (hB : 0 ≤ B) (hB' : 0 ≤ B') (h₀ : B ≤ R) (h₁ : B' ≤ R) (h₂ : B*log 2 ≤ R)
    (hx : S.shiftCost m (data w hm hp).cost 1 ≤ R)
    (ht : S.oneCost m ((data w hm hp).cutoffCost (1/2)) ≤ R)
    (hf : (S.full w hm hp B₀).cost ≤ R)
    (hd' : d/Δ + d^(-(α-1)) ≤ e)
    {ℓ prim : P.Paths G K (domain ε) m} (hℓ : ‖ℓ‖ ≤ R) (hpr : ‖prim‖ ≤ R) :
    P.Y O' (principal hK ((S.truncated w hm hp B₀ hχ d).act G K)
      ((S.full w hm hp B₀).act G K) ℓ prim Δ) ≤ θ := by
  have hr := h.pos
  have he := h.2.1
  have hd₀ := zero_lt_one.trans_le hd
  have hx₀ := S.shiftCost_nonneg (data w hm hp).cost_nonneg zero_le_one m
  have ht₀ := S.oneCost_nonneg
    ((data w hm hp).cutoffCost_nonneg (by norm_num : (0:ℝ) < 1/2)) m
  have hf₀ := (S.full w hm hp B₀).nonneg
  refine (fundamental O' S w hm hp B₀ hχ hK hb hb' hB hB' hΔ hd ℓ prim).trans ?_
  apply h.late (n := 3) (c := 3) (by decide) (by norm_num) (by norm_num) (P.yCost_pos m).le hy
  calc
    _ ≤ ((R*R + R*R)*R + R*R*R) * e := by gcongr
    _ = _ := by ring

end GsqgSingular.LateStart
