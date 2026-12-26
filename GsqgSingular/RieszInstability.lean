/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszGraphIdentity

@[expose] public section

/-!
# Exact linear instability at every fixed interior frequency

At a fixed interior wave number k we choose δ = k/n for arbitrarily
large angular integers n. The steady scalar is a genuine solution of
the nonlinear equation. Only its perturbation solves a linearized
equation, with an exact positive exponential rate on the original
square torus. This result imposes no uniformity near the neutral edge.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff Topology ComplexConjugate
namespace GsqgSingular.Riesz
open Band (Scales Space Bump density kc)
open GraphLevel (signedDensity)

variable {α δ L k a ε R : ℝ} {φ : ℝ → ℝ} {n : ℤ} {e : ℝ → ℂ}

theorem perturbation_witness (hL : 10 < L) (hδ : 0 < δ) (s : Scales (α-1) R ε)
    (p : Bump ε φ) (hw : ∃ z ∈ Band.I ε, (graphProduct φ e z).re ≠ 0)
    (h : ℝ) (hh : 0 < h) (n : ℤ) :
    let w := perturbation α δ h n (graphDensity φ L e)
    ∃ z ∈ Band.I ε, ∃ A : ℝ, A ≠ 0 ∧
      (∀ t : ℝ, w t (0,δ*z) = exp (h*t)*A) ∧
      Tendsto (fun t => |w t (0,δ*z)|) atTop atTop := by
  intro w
  obtain ⟨z,hz,hr⟩ := hw
  let A := -2 * δ^α * (graphProduct φ e z).re
  have hA : A ≠ 0 :=
    mul_ne_zero (mul_ne_zero (by norm_num) (rpow_pos_of_pos hδ _).ne') hr
  have hz' : |z| ≤ L/2 := abs_le.mpr
    ⟨by linarith [(s.point hz).1],by linarith [(s.point hz).2]⟩
  have he (t : ℝ) : w t (0,δ*z) = exp (h*t)*A := by
    simp only [w,A,perturbation,growth,Pi.smul_apply,smul_eq_mul,angular_eq hδ,mul_zero,
      mul_div_cancel_left₀ _ hδ.ne',graphDensity_cell hL s.thin p e hz',GraphKernel.phase,
      Complex.ofReal_zero,zero_mul,Complex.exp_zero,one_mul]
    ring
  refine ⟨z,hz,A,hA,he,?_⟩
  simp_rw [he,abs_mul,abs_of_pos (exp_pos _)]
  exact (tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop hh)).atTop_mul_const (abs_pos.mpr hA)

def PhysicalMode (φ : ℝ → ℝ) (α L δ ε : ℝ) (n : ℤ) (a : ℝ) : Prop :=
  ∃ e : ℝ → ℂ, ContDiff ℝ ∞ e ∧
    (∀ y, signedDensity φ y ≠ 0 → e (-y) = -conj (e y)) ∧
    graphIdentity φ α L (δ*n) (δ*n*a) e ∧
    let F := graphDensity φ L e
    let w := perturbation α δ (δ*n*a) n F
    let v := perturbationVelocity α δ (δ*n*a) n F
    Linearized α (steadyScalar φ α L δ) (steadyVelocity φ α L δ) w v ∧
    ∃ z ∈ Band.I ε, ∃ A : ℝ, A ≠ 0 ∧
      (∀ t : ℝ, w t (0,δ*z) = exp (δ*n*a*t)*A) ∧
      Tendsto (fun t => |w t (0,δ*z)|) atTop atTop

def PhysicalGrowth (φ : ℝ → ℝ) (α L δ ε : ℝ) (n : ℤ) : Prop :=
  ∃ a : ℝ, 0 < a ∧ PhysicalMode φ α L δ ε n a

theorem periodicWeak.physical [IsProbabilityMeasure (density φ)] {x y : Space (density φ)}
    (H : periodicWeak (density φ) α L (δ*n) a x y)
    (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hk : 0 < δ*n) (hp : 0 < a) (hx : x ≠ 0)
    (s : Scales (α-1) R ε) (p : Bump ε φ) : PhysicalMode φ α L δ ε n a := by
  have hn : n ≠ 0 := by rintro rfl; simp at hk
  have h₀ : 10 < L := by linarith [two_le_pi]
  have hd := H.direct ha hu hL hδ hper hk s p
  have hh := hd.graph ha hu hL hδ hper hn s p.profile hx
  obtain ⟨e,he,hc⟩ := hh.smooth_graph ha hu hL hδ hper hk hp s p
  have hs := hh.pointwise ha hu h₀ hδ hper hn s p he hc
  have hr := parity_reflect s p he hc
  refine ⟨e,hc,hr,hs,?_,?_⟩
  · exact hs.solution ha hu h₀ hδ hper hn s.thin p (graphProduct_smooth p hc) hr
  exact perturbation_witness h₀ hδ s p (parity_witness s p hx he) _ (mul_pos hk hp) _

theorem periodic_instability (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hk : 0 < k) (hband : k < kc (density φ) (α-1) 0) :
    ∀ᶠ m : ℕ in atTop,
      let L := (2*π/k) * m
      let δ := k/m
      0 < m ∧ 10*π < L ∧ 0 < δ ∧ δ*L = 2*π ∧ δ*m = k ∧
      SimpleGrowth (density φ) (periodicWeak (density φ) α L k) ∧
      PhysicalGrowth φ α L δ ε m := by
  have ht : Tendsto (fun m : ℕ => (2*π/k)*(m:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (by positivity)
  filter_upwards [eventually_gt_atTop (0:ℕ),ht.eventually (eventually_gt_atTop (10*π)),
    ht.eventually (periodic_growth ha hu s p hk hband)] with m hm hL hi
  let δ := k/m
  let L := (2*π/k) * m
  have hδ : 0 < δ := by unfold δ; positivity
  have hper : δ*L = 2*π := by unfold δ L; field_simp
  have he : δ*m = k := div_mul_cancel₀ _ (by positivity)
  have hd : δ*((m:ℤ):ℝ) = k := by simpa using he
  have hs := hi δ hδ hper (m:ℤ) hd
  refine ⟨hm,hL,hδ,hper,he,hs,?_⟩
  obtain ⟨a,x,y,hp,hx,hg,_⟩ := hs
  have hg' : periodicWeak (density φ) α L (δ*((m:ℤ):ℝ)) a x y := by
    rw [hd]
    exact hg
  exact ⟨a,hp,hg'.physical ha hu hL hδ hper (by rw [hd]; exact hk) hp
    (fun h => by simp [h] at hx) s p⟩

/-- A true linearized instability at every exponent in the singular
range. The shear and growing wave solve the nonlinear and linearized
systems respectively. Neither conclusion asserts nonlinear blowup. -/
theorem linear_instability (ha : 1 < α) (hu : α < 2) :
    ∃ (φ : ℝ → ℝ) (ε R : ℝ), Bump ε φ ∧ Scales (α-1) R ε ∧
      0 < kc (density φ) (α-1) 0 ∧
      ∀ k ∈ Ioo 0 (kc (density φ) (α-1) 0), ∀ᶠ m : ℕ in atTop,
        let L := (2*π/k) * m
        let δ := k/m
        let b := steadyScalar φ α L δ
        let u := steadyVelocity φ α L δ
        0 < m ∧ 0 < δ ∧ δ*L = 2*π ∧ mean b = 0 ∧ Function.Even b ∧
        (∀ T : ℝ, 0 < T → Solves α b T (fun _ => b) (fun _ => u)) ∧
        0 < (fderiv ℝ u 0 (0,1)).1 ∧
        ∃ w v h z A, 0 < h ∧ z ∈ Band.I ε ∧ A ≠ 0 ∧ Linearized α b u w v ∧
          (∀ t : ℝ, w t (0,δ*z) = exp (h*t)*A) ∧
          Tendsto (fun t => |w t (0,δ*z)|) atTop atTop := by
  obtain ⟨R,ε,he,hs⟩ := Band.scales_exist (show α-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  have s := hs ε he le_rfl
  obtain ⟨φ,p⟩ := Band.bump_exists he
  let _ := p.probability
  have hp := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  refine ⟨φ,ε,R,p,s,hp,?_⟩
  intro k hk
  have ht : Tendsto (fun m : ℕ => (2*π/k)*(m:ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop (div_pos two_pi_pos hk.1)
  filter_upwards [periodic_instability ha hu s p hk.1 hk.2,
    ht.eventually (positive_shear ha hu s p)] with m h hβ
  obtain ⟨hm,hL,hδ,hper,hd,_,hg⟩ := h
  have h₀ : 10 < (2*π/k)*m := by linarith [two_le_pi]
  refine ⟨hm,hδ,hper,steady_mean h₀ hδ hper s.thin p,steady_even _ _ _ _,
    fun T hT => steady_solves ha hu h₀ hδ hper s.thin p hT,?_,?_⟩
  · rw [steady_matrix ha hu hL hδ hper s p]
    simp only [mul_one]
    exact (half_pos (Band.beta_pos s p.profile)).trans hβ
  obtain ⟨a,ha',e,_,_,_,hl,z,hz,A,hA,ht',ht''⟩ := hg
  have hpos : 0 < k/m*((m:ℤ):ℝ)*a := by
    rw [Int.cast_natCast,hd]
    exact mul_pos hk.1 ha'
  exact ⟨_,_,_,z,A,hpos,hz,hA,hl,ht',ht''⟩

end GsqgSingular.Riesz
