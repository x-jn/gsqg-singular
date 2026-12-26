/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PreparedYoungLattice
public import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

@[expose] public section

/-!
# An exponent-uniform Wiener estimate on the separated bands

The same horizontal decay, cutoff constants and capped radius work for
all 1 < α < 2. The price contains exactly the Green normalization and
the horizontal tail moment. In particular it vanishes linearly at two.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped Topology

namespace GsqgSingular.PreparedYoung
open Horizontal.Capped (Grid)
open PacketBudget (momentCost forcingRate)

variable {α : ℝ}

def normal (α : ℝ) :=
  2 ^ (α-2) * Gamma (α/2) / (2*π * Gamma ((1-α/2)+1))

def factor (α : ℝ) := (2-α)/(α-1)

theorem normal_pos (h : α ∈ Icc (1:ℝ) 2) : 0 < normal α := by
  have h₁ : 0 < α/2 := by linarith [h.1]
  have h₂ : 0 < (1-α/2)+1 := by linarith [h.2]
  unfold normal
  positivity

theorem normal_continuous : ContinuousOn normal (Icc 1 2) := by
  have h₁ : MapsTo (fun a : ℝ => a/2) (Icc 1 2) (Ioi 0) :=
    fun _ h => half_pos (zero_lt_one.trans_le h.1)
  have h₂ : MapsTo (fun a : ℝ => (1-a/2)+1) (Icc 1 2) (Ioi 0) :=
    fun a h => show 0 < (1-a/2)+1 by linarith [h.2]
  have hc : ContinuousOn (fun a : ℝ => (2:ℝ)^(a-2)) (Icc 1 2) := by fun_prop
  have hg : ContinuousOn (fun a : ℝ => (1-a/2)+1) (Icc 1 2) := by fun_prop
  have hd := differentiableOn_Gamma_Ioi.continuousOn
  exact (hc.mul (hd.comp (continuousOn_id.div_const 2) h₁)).div
    (continuousOn_const.mul (hd.comp hg h₂))
    (fun _ h => (mul_pos (by positivity) (Gamma_pos_of_pos (h₂ h))).ne')


theorem factor_pos (ha : 1 < α) (hb : α < 2) : 0 < factor α :=
  div_pos (sub_pos.mpr hb) (sub_pos.mpr ha)

theorem normal_two : normal 2 = 1/(2*π) := by
  norm_num [normal, Gamma_one]

theorem normal_green (hb : α < 2) :
    GraphKernel.greenConstant α = normal α * (2-α) := by
  have h : 0 < 1-α/2 := by linarith
  rw [GraphKernel.greenConstant,normal,Gamma_add_one h.ne']
  have h₁ := Gamma_pos_of_pos h
  field_simp

theorem normal_mass (ha : 1 < α) (hb : α < 2) :
    massBound α = 128 * α * normal α * factor α := by
  have h := sub_pos.mpr ha
  rw [massBound,GraphKernel.tailMass,Real.one_rpow,normal_green hb,factor]
  field_simp
  ring

def unitCost (lo : ℝ) (m : ℕ) :=
  (2*π)⁻¹ * 128 * cutSize * (3 * exp 2) * jets m * (exp (lo/16)+1) *
    (4 * momentCost m (forcingRate lo c₀))

theorem unitCost_pos {lo : ℝ} (hl : 0 < lo) (m : ℕ) : 0 < unitCost lo m := by
  have hj : 0 < jets m := Finset.sum_pos (fun n _ => jet_pos n)
    ⟨0,Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hm := PacketBudget.moment_pos m (PacketBudget.forcingRate_pos hl c₀_pos)
  have hh := cutSize_pos
  unfold unitCost
  positivity

theorem normal_cost (ha : 1 < α) (hb : α < 2) (lo : ℝ) (m : ℕ) :
    totalCost α lo m = α * normal α * unitCost lo m * factor α := by
  rw [totalCost,costFactor,price,normal_mass ha hb,unitCost]
  ring

theorem uniform_cost (lo : ℝ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ a ∈ Ioo (1:ℝ) 2, totalCost a lo m ≤ C * factor a := by
  have hc : ContinuousOn (fun a => a * normal a * unitCost lo m) (Icc 1 2) :=
    (continuousOn_id.mul normal_continuous).mul continuousOn_const
  obtain ⟨x,_,hx⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr one_le_two) hc
  refine ⟨|x * normal x * unitCost lo m|+1,by positivity,?_⟩
  intro a ha
  rw [normal_cost ha.1 ha.2]
  exact mul_le_mul_of_nonneg_right
    ((hx (Ioo_subset_Icc_self ha)).trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one))) (factor_pos ha.1 ha.2).le


theorem cost_limit (lo : ℝ) (m : ℕ) :
    Tendsto (fun a => totalCost a lo m / (2-a)) (𝓝[<] (2:ℝ)) (𝓝 (unitCost lo m / π)) := by
  have hn : Tendsto normal (𝓝[<] (2:ℝ)) (𝓝 (normal 2)) :=
    (normal_continuous 2 (right_mem_Icc.mpr one_le_two)).tendsto.mono_left
      (nhdsWithin_le_of_mem (Icc_mem_nhdsLT one_lt_two))
  have hid : Tendsto (fun a : ℝ => a) (𝓝[<] (2:ℝ)) (𝓝 2) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have h := ((hid.mul hn).mul_const (unitCost lo m)).div
    (hid.sub (tendsto_const_nhds (x:=(1:ℝ)))) (by norm_num)
  rw [normal_two,show 2 * (1/(2*π)) * unitCost lo m / (2-1) = unitCost lo m/π by ring] at h
  refine h.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT one_lt_two] with a ha
  change a * normal a * unitCost lo m / (a-1) = totalCost a lo m / (2-a)
  rw [normal_cost ha.1 ha.2,factor]
  have h₁ := sub_pos.mpr ha.1
  have h₂ := sub_pos.mpr ha.2
  field_simp

universe uT

/-- The constant is chosen before the exponent, mesh, source path,
clock speed, cap, and physical cutoff width. -/
theorem uniform_sum {lo : ℝ} (hl : 0 < lo) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {a d K ρ S : ℝ}, 1 < a → a < 2 → 1 ≤ d → 0 ≤ ρ → 0 ≤ K →
      4*ρ^2*K ≤ c₀^2*d*lo →
      ∀ {T : Type uT} [Nonempty T] (F : T → Field) (lam u : T → ℝ),
      (∀ t, Integrable (F t)) → (∀ t, lo ≤ lam t) → (∀ t, 16*ρ ≤ lam t) →
      (∀ t, 0 ≤ u t) → (∀ t, u t * size (F t) * lam t ≤ S) →
      ∀ G : Grid,
        (∀ n, BddAbove (Set.range (packet a d K ρ G m F lam u n))) ∧
        Summable (budget a d K ρ G m F lam u) ∧
        (∑' n, budget a d K ρ G m F lam u n) ≤ S * (C * factor a) := by

  obtain ⟨C,hC,hu⟩ := uniform_cost lo m
  refine ⟨C,hC,?_⟩
  intro a d K ρ S ha hb hd hρ hK hc T hT F lam u hi hlow hr hp hs G
  let t := Classical.arbitrary T
  have hS := (mul_nonneg (mul_nonneg (hp t) (size_nonneg _))
    (hl.le.trans (hlow t))).trans (hs t)
  obtain ⟨h₁,h₂,h₃⟩ := weighted_sum ha hb hd hl hρ hK hc hi hlow hr hp hs G m
  exact ⟨h₁,h₂,h₃.trans (mul_le_mul_of_nonneg_left (hu a ⟨ha,hb⟩) hS)⟩

/-- The shape, physical radius, grid and both clock functions may vary
arbitrarily with the exponent. The moment bound and lower frequency are
the uniform quantities in the conclusion. -/
theorem zero_at_two {T : Type uT} [Nonempty T] {lo S : ℝ} (hl : 0 < lo) (m : ℕ)
    (G : ℝ → Grid) (d K ρ : ℝ → ℝ) (F : ℝ → T → Field) (lam u : ℝ → T → ℝ)
    (h : ∀ᶠ a in 𝓝[<] (2 : ℝ), 1 ≤ d a ∧ 0 ≤ ρ a ∧ 0 ≤ K a ∧
      4*(ρ a)^2*K a ≤ c₀^2*d a*lo ∧
      (∀ t, Integrable (F a t)) ∧ (∀ t, lo ≤ lam a t) ∧
      (∀ t, 16*ρ a ≤ lam a t) ∧ (∀ t, 0 ≤ u a t) ∧
      ∀ t, u a t * size (F a t) * lam a t ≤ S) :
    let B (a : ℝ) := budget a (d a) (K a) (ρ a) (G a) m (F a) (lam a) (u a)
    (∀ᶠ a in 𝓝[<] (2:ℝ), Summable (B a)) ∧
    Tendsto (fun a => ∑' n, B a n) (𝓝[<] (2:ℝ)) (𝓝 0) := by
  intro B
  obtain ⟨C,_,hC⟩ := uniform_sum.{uT} hl m
  have he : ∀ᶠ a in 𝓝[<] (2:ℝ),
      Summable (B a) ∧ (∑' n, B a n) ∈ Icc 0 (S * (C * factor a)) := by
    filter_upwards [h,Ioo_mem_nhdsLT one_lt_two] with a h₁ h₂
    obtain ⟨hd,hρ,hK,hc,hi,hu,hr,hp,hs⟩ := h₁
    obtain ⟨hv,hw,hb⟩ := hC h₂.1 h₂.2 hd hρ hK hc (F a) (lam a) (u a) hi hu hr hp hs (G a)
    refine ⟨hw,tsum_nonneg ?_,hb⟩
    intro n
    let _ := target_nonempty
    let p : T × PeriodicYoung.target := Classical.arbitrary _
    exact (value_nonneg _ _ _ _ (G a) m _ _ (hp p.1) n p.2).trans (le_ciSup (hv n) p)

  have hid : Tendsto (fun a : ℝ => a) (𝓝[<] (2:ℝ)) (𝓝 2) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have hx : Tendsto factor (𝓝[<] (2:ℝ)) (𝓝 0) := by
    have hdiv := ((tendsto_const_nhds (x:=(2:ℝ))).sub hid).div
      (hid.sub (tendsto_const_nhds (x:=(1:ℝ)))) (by norm_num)
    rw [sub_self,zero_div] at hdiv
    exact hdiv.congr' (Eventually.of_forall fun _ => rfl)
  have hz : Tendsto (fun a => S * (C * factor a)) (𝓝[<] (2:ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using (hx.const_mul C).const_mul S
  exact ⟨he.mono fun _ h' => h'.1,
    squeeze_zero' (he.mono fun _ h' => h'.2.1) (he.mono fun _ h' => h'.2.2) hz⟩

end GsqgSingular.PreparedYoung

