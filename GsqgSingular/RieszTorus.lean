/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszInstability
public import GsqgSingular.RieszPrescribed

@[expose] public section

/-!
# A prescribed slow growing mode on the square torus

The scalar perturbation is a solution of the true linearized equation
at a smooth nonlinear steady state. The frequency choice is uniform
in the independent limits n → ∞ and μ → 0. Uniform graph jets and
nonlinear shadowing are not conclusions of this theorem.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Space Scales Bump density kc tauSq)

variable {α R ε : ℝ} {φ : ℝ → ℝ}

theorem uniform_shear (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) :
    ∀ᶠ n : ℕ in atTop, ∀ k ∈ Ioc 0 R,
      0 < steadySlope φ α (movingLength n k) := by
  let _ := p.probability
  have hr := s.Rpos
  have ht : Tendsto (fun n : ℕ => 2*π*n/R) atTop atTop :=
    ((tendsto_natCast_atTop_atTop (R:=ℝ)).const_mul_atTop two_pi_pos).atTop_div_const hr
  obtain ⟨L,hL⟩ := eventually_atTop.1 (positive_shear ha hu s p)
  filter_upwards [ht.eventually (eventually_ge_atTop L)] with n hn
  intro k hk
  have hm : L ≤ movingLength n k :=
    le_trans hn (div_le_div_of_nonneg_left (by positivity) hk.1 hk.2)
  exact (half_pos (Band.beta_pos s p.profile)).trans (hL _ hm)

theorem prescribed_torus (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    ∃ μ₀ c C : ℝ, 0 < μ₀ ∧ 0 < c ∧ 0 < C ∧
      HasDerivWithinAt (fun k => tauSq (density φ) (α-1) k 0) (-c) (Iic b) b ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo (3/4*b) R,
        let L := movingLength n k
        let δ := k/n
        let f := steadyScalar φ α L δ
        let u := steadyVelocity φ α L δ
        |k-(b-μ^2/c)| ≤ C*(μ^4+(n:ℝ)^(-(α+1))) ∧
        0 < δ ∧ δ*L = 2*π ∧ δ*n = k ∧ mean f = 0 ∧ Function.Even f ∧
        (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
        0 < (fderiv ℝ u 0 (0,1)).1 ∧
        AtRate (density φ) (periodicWeak (density φ) α L k) μ ∧
        PhysicalMode φ α L δ ε n μ := by
  intro b
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  obtain ⟨μ₀,c,C,h₀,hc,hC,hD,h⟩ := prescribed_periodic ha hu s p
  refine ⟨μ₀,c,C,h₀,hc,hC,hD,?_⟩
  filter_upwards [h,uniform_shear ha hu s p,eventually_gt_atTop (0:ℕ)] with n hn hβ hn'
  refine ⟨hn',?_⟩
  intro μ hμ
  obtain ⟨k,hk,he,hm⟩ := hn.2 μ hμ
  have hk' : 0 < k := lt_trans (by change 0 < 3/4*b; positivity) hk.1
  obtain ⟨_,hδ,_,hL,hper,hk''⟩ := movingLength_facts hk' (by linarith [hn.1,hk.2] : 5*k < n)
  have hL' : 10 < movingLength n k := by linarith [two_le_pi]
  refine ⟨k,hk,he,hδ,hper,by simpa only [Int.cast_natCast] using hk'',
    steady_mean hL' hδ hper s.thin p,steady_even _ _ _ _,
    fun T hT => steady_solves ha hu hL' hδ hper s.thin p hT,?_,hm,?_⟩
  · rw [steady_matrix ha hu hL hδ hper s p]
    simp only [mul_one]
    exact hβ k ⟨hk',hk.2.le⟩
  obtain ⟨x,y,hx,hg,_⟩ := hm
  have hh : periodicWeak (density φ) α (movingLength n k) (k/n*((n:ℤ):ℝ)) μ x y := by
    rw [hk'']
    exact hg
  exact hh.physical ha hu hL hδ hper (by rw [hk'']; exact hk') hμ.1
    (fun h => by simp [h] at hx) s p

theorem torus_growth (ha : 1 < α) (hu : α < 2) :
    ∃ (φ : ℝ → ℝ) (ε R b μ₀ c C : ℝ) (p : Bump ε φ),
      let _ := p.probability
      Scales (α-1) R ε ∧
      b = kc (density φ) (α-1) 0 ∧ 0 < b ∧ 0 < μ₀ ∧ 0 < c ∧ 0 < C ∧
      HasDerivWithinAt (fun k => tauSq (density φ) (α-1) k 0) (-c) (Iic b) b ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∀ μ ∈ Ioo 0 μ₀, ∃ k ∈ Ioo (3/4*b) R,
        let L := 2*π*n/k
        let δ := k/n
        let f := steadyScalar φ α L δ
        let u := steadyVelocity φ α L δ
        |k-(b-μ^2/c)| ≤ C*(μ^4+(n:ℝ)^(-(α+1))) ∧
        0 < δ ∧ δ*L = 2*π ∧ δ*n = k ∧ mean f = 0 ∧ Function.Even f ∧
        (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
        0 < (fderiv ℝ u 0 (0,1)).1 ∧ PhysicalMode φ α L δ ε n μ ∧
        ∃ w v z A, z ∈ Band.I ε ∧ A ≠ 0 ∧ Linearized α f u w v ∧
          (∀ t : ℝ, w t (0,δ*z) = exp (k*μ*t)*A) ∧
          Tendsto (fun t => |w t (0,δ*z)|) atTop atTop := by
  obtain ⟨R,ε,he,hs⟩ := Band.scales_exist (show α-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  have s := hs ε he le_rfl
  obtain ⟨φ,p⟩ := Band.bump_exists he
  let _ := p.probability
  have hb := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  obtain ⟨μ₀,c,C,h₀,hc,hC,hD,h⟩ := prescribed_torus ha hu s p
  refine ⟨φ,ε,R,_,μ₀,c,C,p,s,rfl,hb,h₀,hc,hC,hD,?_⟩
  filter_upwards [h] with n hn
  refine ⟨hn.1,?_⟩
  intro μ hμ
  obtain ⟨k,hk,h₁,hδ,hper,hk',hm,he,hs,hβ,_,hp⟩ := hn.2 μ hμ
  refine ⟨k,hk,h₁,hδ,hper,hk',hm,he,hs,hβ,hp,?_⟩
  obtain ⟨e,_,_,_,hl,z,hz,A,hA,ht,ht'⟩ := hp
  refine ⟨_,_,z,A,hz,hA,hl,?_,ht'⟩
  intro t
  exact (ht t).trans (by rw [Int.cast_natCast,hk'])

end GsqgSingular.Riesz
