/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszJordan
public import GsqgSingular.RieszLatticePhysical

@[expose] public section

/-!
# Counting the complete off-axis spectrum of the graph blocks
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped RealInnerProductSpace
namespace GsqgSingular.Riesz
open Hyperplane (Graph FullGraph)
open Band (Space Scales Bump density Profile kc)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {α L k R ε g c a b d C : ℝ}
  {φ : ℝ → ℝ} {H : Operators ν α L k}

def BlockSpectrum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F]
    (P : F →L[ℂ] F) (k b c d C : ℝ) : Prop :=
  (∀ z : ℂ, z.re ≠ 0 → z ∈ spectrum ℂ P → SimpleEigen P z) ∧
    (c ≤ k → ∀ z ∈ spectrum ℂ P, z.re = 0) ∧
    (k < c → ∃ r > (0:ℝ), (k ≤ b/2 → r^2 ∈ Icc (d*k^4) (C*k^4)) ∧
      ∀ z : ℂ, z.re ≠ 0 → (z ∈ spectrum ℂ P ↔ z = (r:ℂ) ∨ z = -(r:ℂ)))

theorem Stabilized.block (h : Stabilized H g a) (hc : 0 < a)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (hk : 0 < k)
    (he : Growing ν (periodicWeak ν α L k) ↔ k < c)
    (hs : Growing ν (periodicWeak ν α L k) → SimpleGrowth ν (periodicWeak ν α L k))
    (hl : k ≤ b/2 → ∀ r x y, 0 < r → x ≠ 0 → periodicWeak ν α L k r x y →
      r^2 ∈ Icc (d*k^2) (C*k^2)) :
    BlockSpectrum (H.complex s p) k b c d C := by
  refine ⟨fun _ => h.simple hc s p hk,?_,?_⟩
  · intro hle z hz
    by_contra hne
    obtain ⟨_,x,y,hx,hy⟩ := (h.rate_iff hc s p hk hne).mp hz
    exact hle.not_gt (he.mp ⟨_,x,y,div_pos (abs_pos.mpr hne) hk,hx,hy⟩)
  intro hlt
  obtain ⟨r,x,y,hr,hx,hy,hu⟩ := hs (he.mpr hlt)
  have hx' : x ≠ 0 := by intro h; simp [h] at hx
  refine ⟨k*r,mul_pos hk hr,?_,fun z hz => ?_⟩
  · intro hsmall
    obtain ⟨h₁,h₂⟩ := hl hsmall r x y hr hx' hy
    exact ⟨by linarith only [mul_le_mul_of_nonneg_left h₁ (sq_nonneg k)],
      by linarith only [mul_le_mul_of_nonneg_left h₂ (sq_nonneg k)]⟩
  rw [h.rate_iff hc s p hk hz]
  constructor
  · rintro ⟨hi,u,v,h₁,h₂⟩
    have ha := (hu _ _ _ (div_pos (abs_pos.mpr hz) hk) h₁ h₂).1
    rw [div_eq_iff hk.ne',mul_comm r] at ha
    rcases le_total 0 z.re with h'|h'
    · rw [abs_of_nonneg h'] at ha
      exact Or.inl (Complex.ext ha hi)
    rw [abs_of_nonpos h'] at ha
    exact Or.inr (Complex.ext (by simp only [Complex.neg_re,Complex.ofReal_re]; linarith)
      (by simp [hi]))
  intro h'
  have h₁ : z.im = 0 ∧ |z.re| = k*r := by
    rcases h' with rfl|rfl <;> simp [abs_of_pos (mul_pos hk hr)]
  rw [h₁.2,mul_div_cancel_left₀ _ hk.ne']
  exact ⟨h₁.1,x,y,hx',hy⟩

theorem graph_lattice (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    ∃ (C d D : ℝ), 0 < C ∧ 0 < d ∧ 0 < D ∧
      ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π →
      ∃ c > 0, |c-b| ≤ C*δ^(α+1) ∧
        (∀ n : ℕ, 0 < n → (Growing (density φ) (periodicWeak (density φ) α L (δ*n)) ↔
          δ*n < c)) ∧ ∀ n : ℕ, 0 < n →
        ∃ H : Operators (density φ) α L (δ*n),
          BlockSpectrum (H.complex s p.profile) (δ*n) b c d D := by
  intro b
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  obtain ⟨C,hC,h⟩ := lattice_cutoff ha hu s p
  obtain ⟨d,hd,D,hD,h₀⟩ := interior_rates ha hu s p (half_pos hb) (half_lt_self hb)
  refine ⟨C,d,D,hC,hd,hD,?_⟩
  filter_upwards [h,h₀,stabilized_lattice ha hu s p,eventually_gt_atTop (10*π)]
    with L h' hl hh hL
  intro δ hδ hper
  obtain ⟨c,hc,he,ht⟩ := h' δ hδ hper
  refine ⟨c,hc,he,fun n hn => (ht n hn).1,fun n hn => ?_⟩
  have hp : 0 < δ*(n:ℝ) := by positivity
  have hi := operators_exist ha hu s p hL hδ hper (by positivity : (n:ℤ) ≠ 0)
  have hk := hh δ hδ hper (n:ℤ)
  have hlow := hl δ hδ hper (n:ℤ)
  rw [Int.cast_natCast] at hi hk hlow
  obtain ⟨H⟩ := hi
  obtain ⟨a,h₁,h₂⟩ := hk hp H
  exact ⟨H,h₂.block h₁ s p.profile hp (ht n hn).1 (ht n hn).2
    (fun hu' => (hlow ⟨hp,hu'⟩).2)⟩

end GsqgSingular.Riesz
