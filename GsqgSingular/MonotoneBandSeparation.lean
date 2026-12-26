/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.MonotoneBandProjection

@[expose] public section

/-!
# Separation of the continued two-dimensional space

The pencil D + t K⁻¹ becomes invertible after adding the rank-one
operator from the odd vector. Multiplication by K on either side
gives a bounded inverse test for t I minus the square of the divided
generator, with the two-dimensional projection added back.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace Topology
namespace GsqgSingular.Band

section Hilbert
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {D : E →L[ℝ] E} {v e y : E} {g γ : ℝ}

/-- A rank-one correction in any transverse direction removes the kernel. -/
theorem simple_rank_unit (hv : D v = 0) (ho : ∀ x : E, ⟪v,D x⟫_ℝ = 0)
    (he : ⟪e,v⟫_ℝ = 1) (hy : ⟪v,y⟫_ℝ ≠ 0) (hγ : 0 < γ)
    (hgap : ∀ x : E, γ * ‖x‖ ^ 2 ≤ ⟪x,D x⟫_ℝ + g * ⟪e,x⟫_ℝ ^ 2) :
    IsUnit (D + InnerProductSpace.rankOne ℝ y y) := by
  let C : Hilbert.Bilin E := (Hilbert.J : Hilbert.Bilin E).comp D + g • Hilbert.rank e
  have hC (x z : E) : C x z = ⟪D x,z⟫_ℝ + g * (⟪e,x⟫_ℝ * ⟪e,z⟫_ℝ) := rfl
  have hc : IsCoercive C := by
    refine ⟨γ,hγ,fun x => ?_⟩
    rw [hC,real_inner_comm x (D x),mul_assoc,← sq,← sq]
    exact hgap x
  let L := hc.continuousLinearEquivOfBilin
  have hL (x : E) : L x = D x + (g*⟪e,x⟫_ℝ) • e := by
    refine ext_inner_right ℝ fun z => ?_
    rw [show ⟪L x,z⟫_ℝ = C x z from hc.continuousLinearEquivOfBilin_apply x z,hC,
      inner_add_left,real_inner_smul_left,mul_assoc]
  have hy' : ⟪y,v⟫_ℝ ≠ 0 := by rwa [real_inner_comm v y]
  apply ContinuousLinearMap.isUnit_iff_bijective.mpr
  constructor
  · intro u w huw
    suffices hinj : ∀ x, (D + InnerProductSpace.rankOne ℝ y y) x = 0 → x = 0 by
      exact sub_eq_zero.mp (hinj (u-w) (by rw [map_sub,huw,sub_self]))
    intro x hx
    change D x + ⟪y,x⟫_ℝ • y = 0 at hx
    have hxy := congrArg (fun a => ⟪v,a⟫_ℝ) hx
    rw [inner_add_right,ho,real_inner_smul_right,zero_add,inner_zero_right] at hxy
    have hz := (mul_eq_zero.mp hxy).resolve_right hy
    rw [hz,zero_smul,add_zero] at hx
    have hx' : x = ⟪e,x⟫_ℝ • v := by
      apply L.injective
      rw [hL,hL,hx,map_smul,hv,smul_zero,real_inner_smul_right,he,mul_one]
    have hxe : ⟪e,x⟫_ℝ = 0 := by
      have h := congrArg (fun a => ⟪y,a⟫_ℝ) hx'
      rw [hz,real_inner_smul_right] at h
      exact (mul_eq_zero.mp h.symm).resolve_right hy'
    rwa [hxe,zero_smul] at hx'
  intro r
  let c := ⟪v,r⟫_ℝ / ⟪v,y⟫_ℝ
  let x := L.symm (r-c • y)
  have h₀ : D x + (g*⟪e,x⟫_ℝ) • e = r-c • y := by
    rw [← hL]
    exact L.apply_symm_apply _
  have h₁ := congrArg (fun a => ⟪v,a⟫_ℝ) h₀
  rw [inner_add_right,ho,zero_add,real_inner_smul_right,real_inner_comm e v,he,mul_one,
    inner_sub_right,real_inner_smul_right,show c * ⟪v,y⟫_ℝ = ⟪v,r⟫_ℝ from
      div_mul_cancel₀ _ hy,sub_self] at h₁
  rw [h₁,zero_smul,add_zero] at h₀
  let a := (c-⟪y,x⟫_ℝ)/⟪y,v⟫_ℝ
  have h₂ : ⟪y,x+a • v⟫_ℝ = c := by
    rw [inner_add_right,real_inner_smul_right,show a * ⟪y,v⟫_ℝ = c-⟪y,x⟫_ℝ from
      div_mul_cancel₀ _ hy',add_comm _ (c-_),sub_add_cancel]
  refine ⟨x+a • v,?_⟩
  change D (x+a • v) + ⟪y,x+a • v⟫_ℝ • y = r
  rw [h₂,map_add,map_smul,hv,smul_zero,add_zero,h₀,sub_add_cancel]

end Hilbert

variable {q R ε t : ℝ} {ν : Measure ℝ} [IsProbabilityMeasure ν] {z : ℝ × ℝ}
  {s : Scales q R ε} {p : Profile ε ν} {x y : Space ν}

def pairShift (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ) (t : ℝ) :
    Space ν × Space ν →L[ℝ] Space ν × Space ν :=
  let K := formOp s p z.1 z.2 0
  let D := formOp s p z.1 z.2 2
  (K*D + t • (1 : Space ν →L[ℝ] Space ν)).prodMap (D*K + t • (1 : Space ν →L[ℝ] Space ν))

theorem pairShift_eq (s : Scales q R ε) (p : Profile ε ν) (z : ℝ × ℝ)
    (t : ℝ) (u : Space ν × Space ν) :
    pairShift s p z t u = t • u - pairGenerator s p z (pairGenerator s p z u) := by
  let K := formOp s p z.1 z.2 0
  let D := formOp s p z.1 z.2 2
  change (K (D u.1) + t • u.1,D (K u.2) + t • u.2) =
    (t • u.1 - K (-D u.1),t • u.2 - -D (K u.2))
  rw [map_neg,sub_neg_eq_add,sub_neg_eq_add,add_comm (K (D u.1)),add_comm (D (K u.2))]

theorem SignedPhase.shift_projection (h : SignedPhase s p z t x y)
    (u : Space ν × Space ν) : pairShift s p z t (pairProjection x y u) = 0 := by
  rw [pairShift_eq,pairProjection_eq,h.generator_embed,h.generator_embed]
  change t • pairEmbed x y (pairCoord x y u) - pairEmbed x y (t • pairCoord x y u) = 0
  rw [map_smul,sub_self]

theorem SignedPhase.projection_shift (h : SignedPhase s p z t x y)
    (u : Space ν × Space ν) : pairProjection x y (pairShift s p z t u) = 0 := by
  rw [pairShift_eq,map_sub,map_smul,h.projection_commutes,h.projection_commutes,
    ← pairShift_eq,h.shift_projection]

theorem phase_pencil_unit (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ activeBand ν q) :
    IsUnit (levelOp s p z + InnerProductSpace.rankOne ℝ (phaseEta s p z) (phaseEta s p z)) := by
  have hn : ⟪levelVector s p z,phaseEta s p z⟫_ℝ ≠ 0 := by
    intro h
    have he := (phase_normalized s p hz).pair
    rw [phaseXi,real_inner_smul_left,h,mul_zero] at he
    exact zero_ne_one he
  exact simple_rank_unit (levelOp_spec s p hz).2 (levelOp_orthogonal s p hz)
    (levelOp_spec s p hz).1 hn (half_pos s.gap_pos) (levelOp_gap s p hz)

theorem phase_shift_unit (s : Scales q R ε) (p : Profile ε ν) (hz : z ∈ activeBand ν q) :
    IsUnit (pairShift s p z (tauSq ν q z.1 z.2) +
      pairProjection (phaseXi s p z) (phaseEta s p z)) := by
  let K := formOp s p z.1 z.2 0
  let D := formOp s p z.1 z.2 2
  let T := tauSq ν q z.1 z.2
  let X := phaseXi s p z
  let Y := phaseEta s p z
  let H := levelOp s p z + InnerProductSpace.rankOne ℝ Y Y
  have hK : IsUnit K := odd_isUnit s p hz.1 (activeBand_lt s p hz).le hz.2.1
  have hH : IsUnit H := phase_pencil_unit s p hz
  have hk : K Y = X := ((phase_normalized s p hz).signed s p).response
  have hr (v : Space ν) : ⟪Y,K v⟫_ℝ = ⟪X,v⟫_ℝ := by
    rw [← hk]
    exact (formOp_symmetric s p _ _ _ _ _).symm
  have hu (v : Space ν) : K (oddInverse s p z v) = v :=
    congrArg (fun A : Space ν →L[ℝ] Space ν => A v) (Ring.mul_inverse_cancel _ hK)
  have hv (v : Space ν) : oddInverse s p z (K v) = v :=
    congrArg (fun A : Space ν →L[ℝ] Space ν => A v) (Ring.inverse_mul_cancel _ hK)
  have he : pairShift s p z T + pairProjection X Y = (K*H).prodMap (H*K) := by
    refine ContinuousLinearMap.ext fun u => Prod.ext ?_ ?_
    · change K (D u.1) + T • u.1 + ⟪Y,u.1⟫_ℝ • X =
        K (D u.1 + T • oddInverse s p z u.1 + ⟪Y,u.1⟫_ℝ • Y)
      rw [map_add,map_add,map_smul,map_smul,hu,hk]
    change D (K u.2) + T • u.2 + ⟪X,u.2⟫_ℝ • Y =
      D (K u.2) + T • oddInverse s p z (K u.2) + ⟪Y,K u.2⟫_ℝ • Y
    rw [hv,hr]
  change IsUnit (pairShift s p z T + pairProjection X Y)
  rw [he]
  exact ContinuousLinearMap.isUnit_iff_bijective.mpr
    ((ContinuousLinearMap.isUnit_iff_bijective.mp (hK.mul hH)).prodMap
      (ContinuousLinearMap.isUnit_iff_bijective.mp (hH.mul hK)))

end GsqgSingular.Band
