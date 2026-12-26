/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszPoleSeries
public import Mathlib.MeasureTheory.Function.L2Space

@[expose] public section

/-!
# Simple resolvent poles for the physical scalar generator

The conclusion holds simultaneously in every signed horizontal block.
The interval in which the Laurent series converges may depend on the
block, period and pole.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc)

variable {α R ε : ℝ} {φ : ℝ → ℝ}

theorem periodic_poles (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π → ∀ n : ℤ, n ≠ 0 →
    ∀ S : RingSpace L →L[ℂ] RingSpace L, ScalarRepresentation φ α L (δ*n) S →
    ∀ z : ℂ, z.re ≠ 0 → z ∈ spectrum ℂ S → SimplePole S z := by
  filter_upwards [split_lattice ha hu s p] with L h
  intro δ hδ hper n hn S hs z hz he
  obtain ⟨h₁,h₂⟩ := h δ hδ hper n hn S hs z hz he
  exact simplePole_of_split h₁ h₂

theorem periodic_pole_pair (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let b := kc (density φ) (α-1) 0
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π → ∀ n : ℤ, n ≠ 0 →
    |δ*n| ≤ b/2 → ∃ S : RingSpace L →L[ℂ] RingSpace L,
      ScalarRepresentation φ α L (δ*n) S ∧ ∃ r > (0:ℝ),
      SimplePole S (r:ℂ) ∧ SimplePole S (-(r:ℂ)) := by
  intro b
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  obtain ⟨C,d,D,_,_,_,h⟩ := scalar_lattice ha hu s p
  have hd := (tendsto_rpow_neg_atTop (show (0:ℝ) < α+1 by linarith)).const_mul
    (C*(2*π)^(α+1))
  rw [mul_zero] at hd
  filter_upwards [h,periodic_poles ha hu s p,eventually_gt_atTop 0,
    hd.eventually (gt_mem_nhds (half_pos hb))] with L hl hp hL he
  intro δ hδ hper n hn hk
  obtain ⟨c,_,hc,_,hh⟩ := hl δ hδ hper
  have hδ' : δ = 2*π/L := (eq_div_iff hL.ne').mpr hper
  have ht : C*δ^(α+1) < b/2 := by
    rw [hδ',Real.div_rpow (by positivity) hL.le,div_eq_mul_inv,← Real.rpow_neg hL.le,
      ← mul_assoc]
    exact he
  change |c-b| ≤ C*δ^(α+1) at hc
  have hkc : |δ*n| < c := hk.trans_lt (by linarith [(abs_lt.mp (hc.trans_lt ht)).1])
  obtain ⟨S,hs,hh'⟩ := hh n hn
  obtain ⟨r,hr,_,he'⟩ := hh'.2.2 hkc
  have hv : (r:ℂ).re ≠ 0 := by simpa using hr.ne'
  have hv' : (-(r:ℂ)).re ≠ 0 := by simpa using hr.ne'
  refine ⟨S,hs,r,hr,hp δ hδ hper n hn S hs _ hv ?_,hp δ hδ hper n hn S hs _ hv' ?_⟩
  · exact (he' _ hv).mpr (Or.inl rfl)
  exact (he' _ hv').mpr (Or.inr rfl)

/-- The rate selected by the variational pencil gives the very same pair
of poles on the graph and on the physical scalar block. -/
theorem periodic_rate_poles (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let ν := density φ
    ∀ᶠ L : ℝ in atTop, ∀ δ : ℝ, 0 < δ → δ*L = 2*π → ∀ n : ℤ, 0 < δ*n →
    ∃ (H : Operators ν α L (δ*n)) (S : RingSpace L →L[ℂ] RingSpace L),
      ScalarRepresentation φ α L (δ*n) S ∧
      ∀ μ : ℝ, 0 < μ → AtRate ν (periodicWeak ν α L (δ*n)) μ →
      ∀ z : ℂ, (z = ((δ*n*μ:ℝ):ℂ) ∨ z = -((δ*n*μ:ℝ):ℂ)) →
      SimplePole (H.complex s p.profile) z ∧ SimplePole S z := by
  intro ν
  filter_upwards [stabilized_lattice ha hu s p,eventually_gt_atTop (10*π)] with L ht hL
  intro δ hδ hper n hk
  have hn : n ≠ 0 := by intro he; simp [he] at hk
  obtain ⟨J,hj⟩ := inclusion_exists s.thin p L
  obtain ⟨H⟩ := operators_exist ha hu s p hL hδ hper hn
  obtain ⟨c,hc,hs⟩ := ht δ hδ hper n hk H
  obtain ⟨S,he⟩ := scalar_exists ha hu (by linarith [two_le_pi] : 10 < L)
    hδ hper s.thin p hk
  refine ⟨H,S,he,?_⟩
  intro μ hμ hrate z hz
  have hh : z.im = 0 ∧ |z.re| = δ*n*μ := by
    rcases hz with rfl|rfl <;> simp [abs_of_pos (mul_pos hk hμ)]
  have hne : z.re ≠ 0 := abs_pos.mp (hh.2.symm ▸ mul_pos hk hμ)
  have hm := ScalarRepresentation.transfer ha hu s p hL hδ hper hk hj H he hne
  obtain ⟨x,y,hx,hxy,_⟩ := hrate
  have hsp : z ∈ spectrum ℂ (H.complex s p.profile) := by
    rw [hs.rate_iff hc s p.profile hk hne,hh.2,mul_div_cancel_left₀ _ hk.ne']
    exact ⟨hh.1,x,y,by intro h; simp [h] at hx,hxy⟩
  have h₁ := hs.simple hc s p.profile hk hne hsp
  have h₂ := hs.split hc s p.profile hne h₁
  exact ⟨simplePole_of_split h₁ h₂,simplePole_of_split (hm.simple h₁) (hm.split h₂)⟩

end GsqgSingular.Riesz
