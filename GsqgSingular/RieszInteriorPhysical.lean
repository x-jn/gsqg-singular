/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszInterior

@[expose] public section

/-!
# An unstable interval of lattice modes for the same periodic shear

The rate is in physical time. The upper edge b stays strictly below
the critical frequency of the line problem. No lower cutoff is imposed.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc)

variable {α δ L k b ε R : ℝ} {n : ℤ} {φ : ℝ → ℝ}

theorem physical_rates (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)]
    (hb : 0 < b) (hband : b < kc (density φ) (α-1) 0) :
    ∃ c > 0, ∃ C > 0, ∀ᶠ L : ℝ in atTop,
      ∀ δ : ℝ, 0 < δ → δ*L = 2*π → ∀ n : ℤ, δ*n ∈ Ioc 0 b →
      ∃ a > 0, δ*n*a ∈ Icc (c*(δ*n)^2) (C*(δ*n)^2) ∧
        PhysicalMode φ α L δ ε n a := by
  obtain ⟨c,hc,C,hC,he⟩ := interior_rates ha hu s p hb hband
  refine ⟨√c,sqrt_pos.mpr hc,√C,sqrt_pos.mpr hC,?_⟩
  filter_upwards [he,eventually_gt_atTop (10*π)] with L h hL
  intro δ hδ hper n hn
  obtain ⟨⟨a,x,y,hp,hx,hg,_⟩,hr⟩ := h δ hδ hper n hn
  have hx' : x ≠ 0 := fun h => by simp [h] at hx
  refine ⟨a,hp,?_,hg.physical ha hu hL hδ hper hn.1 hp hx' s p⟩
  obtain ⟨hl,hu'⟩ := hr a x y hp hx' hg
  have h₁ := Real.sqrt_le_sqrt hl
  have h₂ := Real.sqrt_le_sqrt hu'
  rw [Real.sqrt_mul hc.le, Real.sqrt_sq hn.1.le, Real.sqrt_sq hp.le] at h₁
  rw [Real.sqrt_mul hC.le, Real.sqrt_sq hn.1.le, Real.sqrt_sq hp.le] at h₂
  constructor
  · exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left h₁ hn.1.le)
  · exact le_trans (mul_le_mul_of_nonneg_left h₂ hn.1.le) (le_of_eq (by ring))

theorem interior_instability (ha : 1 < α) (hu : α < 2) :
    ∃ (φ : ℝ → ℝ) (ε R : ℝ), Bump ε φ ∧ Scales (α-1) R ε ∧
      0 < kc (density φ) (α-1) 0 ∧
      ∀ b ∈ Ioo 0 (kc (density φ) (α-1) 0), ∃ c > 0, ∃ C > 0,
        ∀ᶠ L : ℝ in atTop,
        let δ := 2*π/L
        let f := steadyScalar φ α L δ
        let u := steadyVelocity φ α L δ
        0 < δ ∧ δ*L = 2*π ∧ mean f = 0 ∧ Function.Even f ∧
        (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
        0 < (fderiv ℝ u 0 (0,1)).1 ∧
        ∀ n : ℤ, δ*n ∈ Ioc 0 b → ∃ a > 0,
          δ*n*a ∈ Icc (c*(δ*n)^2) (C*(δ*n)^2) ∧ PhysicalMode φ α L δ ε n a := by
  obtain ⟨R,ε,he,hs⟩ := Band.scales_exist (show α-1 ∈ Ioo (0:ℝ) 1 from
    ⟨by linarith,by linarith⟩)
  have s := hs ε he le_rfl
  obtain ⟨φ,p⟩ := Band.bump_exists he
  let _ := p.probability
  have hp := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  refine ⟨φ,ε,R,p,s,hp,?_⟩
  intro b hb
  obtain ⟨c,hc,C,hC,hr⟩ := physical_rates ha hu s p hb.1 hb.2
  refine ⟨c,hc,C,hC,?_⟩
  filter_upwards [hr,positive_shear ha hu s p,eventually_gt_atTop (10*π)] with L h hβ hL
  have h₀ : 10 < L := by linarith [two_le_pi]
  have h₁ : 0 < L := by linarith
  have hδ : 0 < 2*π/L := by positivity
  have hper : 2*π/L*L = 2*π := div_mul_cancel₀ _ h₁.ne'
  refine ⟨hδ,hper,steady_mean h₀ hδ hper s.thin p,steady_even _ _ _ _,
    fun T hT => steady_solves ha hu h₀ hδ hper s.thin p hT,?_,h _ hδ hper⟩
  rw [steady_matrix ha hu hL hδ hper s p]
  simp only [mul_one]
  exact (half_pos (Band.beta_pos s p.profile)).trans hβ

end GsqgSingular.Riesz
