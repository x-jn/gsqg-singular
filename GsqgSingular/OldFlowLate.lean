/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowEstimate

@[expose] public section

/-!
# Uniform comparison of all variational paths with the central solution

The solution in the numerator can start at an arbitrary point of the
late interval. Only the central solution has a slope condition.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MeasureTheory Filter Stretch MovingFrame

structure LinearPath (A : ℝ → Mat) (a b : ℝ) (w : ℝ → Point) : Prop where
  ac : AbsolutelyContinuousOnInterval w a b
  law : ∀ᵐ r, r ∈ Icc a b → HasDerivAt w (A r (w r)) r

variable {a b u t : ℝ} {A D : ℝ → Mat} {w v : ℝ → Point}

theorem LinearPath.restrict (hw : LinearPath A a b w) (hu : u ∈ Icc a b)
    (ht : t ∈ Icc a b) : LinearPath A u t w :=
  ⟨ac_sub hw.ac hu ht, hw.law.mono fun _ h r => h (Icc_subset_Icc hu.1 ht.2 r)⟩

theorem LinearPath.of_classical (hab : a ≤ b) (ha : ContinuousOn A (Icc a b))
    (h : ∀ r ∈ Icc a b, HasDerivWithinAt w (A r (w r)) (Icc a b) r) :
    LinearPath A a b w := by
  have hc : ContinuousOn w (Icc a b) := fun r hr => (h r hr).continuousWithinAt
  refine ⟨ac_of_deriv hab h (ha.clm_apply hc),?_⟩
  filter_upwards [ae_interior a b] with r hmem hr
  exact (h r hr).hasDerivAt (Icc_mem_nhds (hmem hr).1 (hmem hr).2)

theorem ac_fst (h : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun t => (w t).1) a b :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem ac_snd (h : AbsolutelyContinuousOnInterval w a b) :
    AbsolutelyContinuousOnInterval (fun t => (w t).2) a b :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).lipschitzWith.comp_absolutelyContinuousOnInterval h

theorem matrix_entries (D : Mat) (p : Point) :
    D p = ((entries D).a*p.1+(entries D).b*p.2, (entries D).c*p.1+(entries D).d*p.2) := by
  rw [FlowJacobian.vector_components]
  ext <;> simp [entries] <;> ring

theorem Channel.action {η z E : ℝ} {D : Mat} (h : Channel (entries D) η z E)
    (hη : 0 ≤ η) (p : Point) :
    η^2*p.1*(D p).1 + p.2*(D p).2 ≤ (z+2*E)*weight η p := by
  rw [matrix_entries]
  exact h.energy hη p.1 p.2

theorem Central.action {η z E ρ : ℝ} {D : Mat} (h : Central (entries D) η z E)
    (hη : 0 ≤ η) {v : Point} (hx : 0 ≤ v.1) (hy : -η*v.1/2 ≤ v.2)
    (hρ : 0 ≤ ρ) :
    (z-6*E)*mass η v ≤ ρ*v.1 + η*(D v).1 + (D v).2 := by
  rw [matrix_entries]
  exact h.growth hη hx hy hρ

theorem weight_deriv {η : ℝ → ℝ} {ρ : ℝ} {p : Point}
    (hη : HasDerivAt η ρ t) (hw : HasDerivAt w p t) :
    HasDerivAt (fun r => weight (η r) (w r))
      (2*η t*ρ*(w t).1^2 + 2*((η t)^2*(w t).1*p.1 + (w t).2*p.2)) t := by
  have hx : HasDerivAt (fun r => (w r).1) p.1 t := by simpa using hw.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun r => (w r).2) p.2 t := by simpa using hw.hasFDerivAt.snd.hasDerivAt
  apply (((hη.fun_mul hx).fun_pow 2).fun_add (hy.fun_pow 2)).congr_deriv
  norm_num
  ring

theorem denominator_deriv {η : ℝ → ℝ} {ρ : ℝ} {p : Point}
    (hη : HasDerivAt η ρ t) (hw : HasDerivAt v p t) :
    HasDerivAt (fun r => (η r * mass (η r) (v r))^2)
      (2*(η t*mass (η t) (v t))*
        (ρ*mass (η t) (v t) + η t*(ρ*(v t).1 + η t*p.1 + p.2))) t := by
  have hx : HasDerivAt (fun r => (v r).1) p.1 t := by simpa using hw.hasFDerivAt.fst.hasDerivAt
  have hy : HasDerivAt (fun r => (v r).2) p.2 t := by simpa using hw.hasFDerivAt.snd.hasDerivAt
  apply ((hη.fun_mul ((hη.fun_mul hx).fun_add hy)).fun_pow 2).congr_deriv
  norm_num [mass]

theorem endpoints {η μ K : ℝ} {p q x y : Point} (hη : 0 < η) (hη' : η ≤ 1)
    (hμ : 0 < μ) (hμ' : μ ≤ 1) (hK : 0 ≤ K)
    (hx : 0 < x.1) (hx' : -η*x.1/2 ≤ x.2) (hy : 0 < y.1) (hy' : -μ*y.1/2 ≤ y.2)
    (he : weight μ q * (η * mass η x)^2 ≤ weight η p * (μ * mass μ y)^2 * K^2) :
    η^2 * normE q * normE x ≤ 6 * K * normE y * normE p := by
  have hl := (mass_bounds hx.le hη.le hη' hx').1
  have hu := (mass_bounds hy.le hμ.le hμ' hy').2
  have hn (w : Point) := normE_nonneg w
  have hmn := mass_pos hy hμ hy'
  have hh : (μ * (η^2 * normE q * normE x))^2 ≤ (μ * (6*K*normE y*normE p))^2 := by
    calc
      _ = (μ*normE q)^2 * (η*(η*normE x))^2 := by ring
      _ ≤ weight μ q * (η*(3*mass η x))^2 := by
        have hq : 0 ≤ weight μ q := (sq_nonneg _).trans (weight_bounds hμ.le hμ' q).1
        exact mul_le_mul (weight_bounds hμ.le hμ' q).1
          (pow_le_pow_left₀ (mul_nonneg hη.le (mul_nonneg hη.le (hn _)))
            (mul_le_mul_of_nonneg_left hl hη.le) 2) (sq_nonneg _) hq
      _ = 9*(weight μ q * (η*mass η x)^2) := by ring
      _ ≤ 9*(weight η p * (μ*mass μ y)^2*K^2) := by gcongr
      _ ≤ 9*((normE p)^2 * (μ*(2*normE y))^2*K^2) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
          (by norm_num)
        exact mul_le_mul (weight_bounds hη.le hη' p).2
          (pow_le_pow_left₀ (mul_nonneg hμ.le hmn.le)
            (mul_le_mul_of_nonneg_left hu hμ.le) 2) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  have hp := hn p
  have hq := hn q
  have hnx := hn x
  have hny := hn y
  exact (mul_le_mul_iff_right₀ hμ).mp (le_of_sq_le_sq hh (by positivity))

/-- Comparison on any subinterval, with no exponential cost for the common term z. -/
theorem late_compare (hab : a ≤ b) (hw : LinearPath A a b w) (hv : LinearPath D a b v)
    {η z E : ℝ → ℝ} (ha : AbsolutelyContinuousOnInterval η a b)
    (he : ∀ t ∈ Icc a b, 0 < η t ∧ η t ≤ 1)
    (hs : ∀ t ∈ Icc a b, 0 < (v t).1 ∧ -(η t)*(v t).1/2 ≤ (v t).2)
    (hi : IntervalIntegrable E volume a b)
    (hc : ∀ᵐ t, t ∈ Icc a b → (∃ ρ, HasDerivAt η ρ t ∧ 0 ≤ ρ) ∧
      Channel (entries (A t)) (η t) (z t) (E t) ∧ Central (entries (D t)) (η t) (z t) (E t)) :
    (η a)^2 * normE (w b) * normE (v a) ≤
      6 * exp (8 * ∫ r in a..b, E r) * normE (v b) * normE (w a) := by
  let f r := weight (η r) (w r)
  let g r := (η r * mass (η r) (v r))^2
  have hf : AbsolutelyContinuousOnInterval f a b :=
    (ac_square (ha.fun_mul (ac_fst hw.ac))).fun_add (ac_square (ac_snd hw.ac))
  have hg : AbsolutelyContinuousOnInterval g a b :=
    ac_square (ha.fun_mul ((ha.fun_mul (ac_fst hv.ac)).fun_add (ac_snd hv.ac)))
  have hm (r : ℝ) (hr : r ∈ Icc a b) : 0 < mass (η r) (v r) :=
    mass_pos (hs r hr).1 (he r hr).1 (hs r hr).2
  have hp (r : ℝ) (hr : r ∈ Icc a b) : 0 < g r :=
    pow_pos (mul_pos (he r hr).1 (hm r hr)) 2
  have l := left_mem_Icc.mpr hab
  have r := right_mem_Icc.mpr hab
  apply endpoints (he a l).1 (he a l).2 (he b r).1 (he b r).2
    (exp_pos _).le (hs a l).1 (hs a l).2 (hs b r).1 (hs b r).2
  rw [← Real.exp_natCast_mul,show (↑(2:ℕ):ℝ)*(8*∫ r in a..b, E r) =
    16*(∫ r in a..b, E r) by push_cast; ring,← intervalIntegral.integral_const_mul]
  refine ac_ratio hab hf hg hp (hi.const_mul 16) ?_
  filter_upwards [hc,hw.law,hv.law] with s hch hws hvs h
  obtain ⟨⟨ρ,hρ,hρ'⟩,hA,hD⟩ := hch h
  have hη := (he s h).1.le
  refine ⟨_,_,weight_deriv hρ (hws h),denominator_deriv hρ (hvs h),?_⟩
  have hb : 0 ≤ weight (η s) (w s) :=
    add_nonneg (sq_nonneg _) (sq_nonneg _)
  exact ratio_algebra hη hρ' (hm s h).le hb (le_add_of_nonneg_right (sq_nonneg _))
    (hA.action hη (w s)) (hD.action hη (hs s h).1.le (hs s h).2 hρ') rfl

end GsqgSingular.OldFlow
end
