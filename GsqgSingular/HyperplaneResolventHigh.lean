module

public import GsqgSingular.HyperplaneResolventLift
public import GsqgSingular.HyperplaneShort

@[expose] public section

/-!
# The resolvent with a quantitative gap above the upper cutoff

The frequency estimate comes directly from pairing against Jx. For
large real shifts the form of the residual is a sum of two nonnegative
terms. Taking a square root costs only half a power of the inverse gap.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open Set MeasureTheory
open scoped RealInnerProductSpace
open Band (Scales Profile)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {κ ζ δ m M B : ℝ} {H : E →L[ℝ] E}

theorem shift_energy (J : Rotation E) (κ ζ : ℝ) (h : Symmetric H) (x : E) :
    energy H (shift (generator J κ H) ζ x) =
      ζ ^ 2 * energy H x + energy H (generator J κ H x) := by
  let y := generator J κ H x
  have h₁ : ⟪H x,y⟫ = 0 := energy_cancel J H κ x
  have h₂ : ⟪x,H y⟫ = 0 := (h x y).symm.trans h₁
  have h₃ : ⟪y,H x⟫ = 0 := (real_inner_comm _ _).trans h₁
  change energy H (ζ • x - y) = ζ ^ 2 * energy H x + energy H y
  unfold energy
  rw [map_sub,map_smul,inner_sub_left,inner_sub_right,inner_sub_right,real_inner_smul_left,
    real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,h₂,h₃]
  ring

theorem shift_gap_sq (J : Rotation E) (κ ζ : ℝ) (hs : Symmetric H)
    (hm : 0 < m) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hl : ∀ x, m * δ * (1+B) * ‖x‖ ^ 2 ≤ energy H x)
    (hh : ‖H‖ ≤ M * (1+B)) (x : E) :
    δ * (ζ^2 + δ * κ^2 * (1+B)^2) * ‖x‖^2 ≤
      (M / m + 1 / m^2) * ‖shift (generator J κ H) ζ x‖^2 := by
  let y := generator J κ H x
  let f := shift (generator J κ H) ζ x
  have h₁ : δ * ζ^2 * ‖x‖^2 ≤ M / m * ‖f‖^2 := by
    have ha : ζ^2 * energy H x ≤ energy H f := by
      unfold f
      rw [shift_energy J κ ζ hs x]
      exact le_add_of_nonneg_right ((by positivity : 0 ≤ m * δ * (1+B) * ‖y‖ ^ 2).trans (hl y))
    have h := ((mul_le_mul_of_nonneg_left (hl x) (sq_nonneg ζ)).trans ha).trans (energy_upper hh f)
    rw [div_mul_eq_mul_div,le_div_iff₀ hm]
    apply le_of_mul_le_mul_left _ (by positivity : 0 < 1+B)
    linarith only [h]
  have h₂ : δ^2 * κ^2 * (1+B)^2 * ‖x‖^2 ≤ 1 / m^2 * ‖f‖^2 := by
    have h := shift_frequency J H κ ζ x (hl x)
    have hsq := pow_le_pow_left₀ (by positivity) h 2
    rw [mul_pow,mul_pow,sq_abs] at hsq
    rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity : 0 < m^2)]
    linarith only [hsq]
  change _ ≤ (M / m + 1 / m^2) * ‖f‖^2
  linarith only [h₁,h₂]

def gapBound (C δ B κ ζ : ℝ) :=
  C / (Real.sqrt δ * Real.sqrt (ζ^2 + δ * κ^2 * (1+B)^2))

theorem shift_gap (J : Rotation E) (ζ : ℝ) (hs : Symmetric H)
    (hm : 0 < m) (hM : 0 < M) (hδ : 0 < δ) (hB : 0 ≤ B) (hκ : 0 < κ)
    (hl : ∀ x, m * δ * (1+B) * ‖x‖ ^ 2 ≤ energy H x)
    (hh : ‖H‖ ≤ M * (1+B)) (x : E) :
    ‖x‖ ≤ gapBound (Real.sqrt (M/m + 1/m^2)) δ B κ ζ *
      ‖shift (generator J κ H) ζ x‖ := by
  rw [gapBound,div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
  apply (sq_le_sq₀ (by positivity) (by positivity)).mp
  rw [mul_pow,mul_pow,mul_pow,Real.sq_sqrt hδ.le,Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity),mul_comm (‖x‖ ^ 2)]
  exact shift_gap_sq J κ ζ hs hm hδ hB hl hh x

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε : ℝ}

theorem gap_coercive (s : Scales q R ε) (p : Profile ε ν) :
    ∃ m > 0, ∀ δ ∈ Ioc (0:ℝ) 1, ∀ κ ≥ Band.kc ν q 0 + δ, ∀ B ≥ 0,
      ∀ x : Graph ν, m * δ * (1+B) * ‖x‖ ^ 2 ≤ energy (diagonal s p κ B) x := by
  obtain ⟨c,hc,hgap⟩ := stable_gap s p
  let d := gapScale ν q R
  have hd : 0 < d := gapScale_pos s p
  have hd' : d ≤ 1 := min_le_left _ _
  have hR : d ≤ R - Band.kc ν q 0 := (min_le_right _ _).trans (min_le_right _ _)
  let m := min (3/4) (c*d)
  have hm : 0 < m := lt_min (by norm_num) (by positivity)
  refine ⟨m,hm,?_⟩
  intro δ hδ κ hk B hB x
  have hK := Band.kc_nonneg ν q 0
  have hk₀ : 0 ≤ κ := (add_nonneg hK hδ.1.le).trans hk
  have hl := mul_le_of_le_one_right hd.le hδ.2
  have hs := hgap (d*δ) ⟨mul_pos hd hδ.1,hl.trans hd'⟩
    (by linarith only [hl,hR]) κ ((add_le_add le_rfl (mul_le_of_le_one_left hδ.1.le hd')).trans hk) x
  have ht := diagonal_step s p hk₀ le_rfl hB x
  rw [sub_zero] at ht
  refine le_trans ?_ ht
  rw [mul_add,mul_one,add_mul]
  exact add_le_add ((mul_le_mul_of_nonneg_right (by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (min_le_right _ _) hδ.1.le) (sq_nonneg _)).trans hs)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      ((mul_le_of_le_one_right hm.le hδ.2).trans (min_le_left _ _)) hB) (sq_nonneg _))

/-- fs:res-high in the energy space and the original full graph space.
The shear need not be bounded above. -/
theorem high_resolvent (s : Scales q R ε) (p : Profile ε ν) :
    ∃ C > 0, ∀ δ ∈ Ioc (0:ℝ) 1, ∀ κ ≥ Band.kc ν q 0 + δ, ∀ B ≥ 0, ∀ ζ : ℝ,
      ShiftBound (atFrequency s p κ B) ζ (gapBound C δ B κ ζ) ∧
      ShiftBound (graphOperator s p κ B) ζ (gapBound C δ B κ ζ) := by
  obtain ⟨m,hm,hlo⟩ := gap_coercive s p
  obtain ⟨M,hM,hhi⟩ := diagonal_uniform s p
  have hM₀ := zero_lt_one.trans_le hM
  let K := M+2
  have hK : 0 < K := by unfold K; positivity
  let C := Real.sqrt (K/m + 1/m^2)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨C,hC,?_⟩
  intro δ hδ κ hk B hB ζ
  have hd := hδ.1
  have hk₀ : 0 < κ := (add_pos_of_nonneg_of_pos (Band.kc_nonneg ν q 0) hd).trans_le hk
  have hH : Symmetric (diagonal s p κ B) :=
    block_symmetric (Band.formOp_symmetric s p _ _ _) (Band.formOp_symmetric s p _ _ _)
  have hh : ‖diagonal s p κ B‖ ≤ K * (1+B) := by
    refine (hhi _ _ hk₀.le hB).trans ?_
    unfold K
    linarith only [hB,mul_nonneg hM₀.le hB]
  have hD : 0 ≤ gapBound C δ B κ ζ := by unfold gapBound; positivity
  have he := shift_gap (pairRotation _) ζ hH hm hK hd hB hk₀ (hlo δ hδ κ hk B hB) hh
  have he' := shift_gap (pairRotation _) (-ζ) hH hm hK hd hB hk₀ (hlo δ hδ κ hk B hB) hh
  have hg : gapBound C δ B κ (-ζ) = gapBound C δ B κ ζ := by rw [gapBound,gapBound,neg_sq]
  change ∀ x, ‖x‖ ≤ gapBound C δ B κ (-ζ) * _ at he'
  rw [hg] at he'
  have hr : ShiftBound (atFrequency s p κ B) ζ (gapBound C δ B κ ζ) :=
    shift_inverse hH hD he he'
  exact ⟨hr,(hr.doubled hD).transport (graphEquiv s p) (by positivity : 0 < Real.sqrt 2)
    (graphEquiv_norm s p) _ (graphOperator_apply s p κ B)⟩

end GsqgSingular.Hyperplane
