/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldCarrier

@[expose] public section

/-!
# An actual smooth torus profile for the selected graph

Periods are chosen before returning to the fixed torus. The error in the
Jacobian combines the finite-cell error with the quadratic displacement
error. Neither term assumes an evolution equation for the test profile.
-/

noncomputable section
open Set Real Filter
open scoped ContDiff
namespace GsqgSingular.OldField
open GraphLevel FirstProfile FirstScale

variable {α e f μ K t y r P δ : ℝ} {φ : ℝ → ℝ} {u : ℝ → ℂ}

theorem carrier_cell {N : ℕ} (hP : 4 ≤ P) (hδ : 0 < δ) (hs : δ*P = 2*π)
    (hN : f*P = 2*π*N) (hp : Band.Bump e φ) (h : Band.SmoothWave e φ (α-1) f μ u)
    (A : Admissible e (Icc (-(1:ℝ)) 0) (signedDensity φ) (carrier (fun _ => r) u)) :
    ∃ g : Field, SmoothPeriodic g ∧ Function.Even g ∧ (∀ z, g z ∈ Icc 0 1) ∧
      (∀ z : Point, ‖z‖ ≤ P/4 → g (δ • z) = sheet φ f u r z) ∧
      (∀ z : Point, |z.2| ≤ δ/2 → g z = 1) := by
  have hP₀ : 0 < P := by linarith
  have hw : 5/2 < P := by linarith
  have hn := normalized hp A.narrow
  let Z := carrier (fun _ => r) u
  let g := scalar hP₀ 1 f δ (signedDensity φ) Z 1
  have hZ : ContDiffOn ℝ ∞ Z (shape (Icc (-(1:ℝ)) 0) (bands e)) :=
    carrier_smooth contDiffOn_const le_rfl h
  have hper : ∀ s ∈ Icc (-(1:ℝ)) 0, ∀ y ∈ bands e,
      Function.Periodic (fun x => Z ((s,x),y)) (f*P) := by
    rw [hN]
    exact fun s _ y _ => carrier_periodic _ _ s y _
  have hh := first_regular hP₀ hw hδ hs zero_lt_one A hn (signedDensity_smooth hp) hZ hper 1
  rw [scalar_eq] at hh
  have ht : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  refine ⟨g,hh.slice ht,scalar_even hP₀ hw zero_lt_one A hn ht
    (carrier_odd h _ _) f δ,scalar_range hP₀ zero_lt_one A hn ht f δ,?_,?_⟩
  · intro z hz
    have hy := (norm_snd_le z).trans hz
    rw [Real.norm_eq_abs] at hy
    have hv : |(δ • z).2| ≤ π := by
      rw [Prod.smul_snd,smul_eq_mul,abs_mul,abs_of_pos hδ]
      linarith only [mul_le_mul_of_nonneg_left hy hδ.le,hs,Real.pi_pos]
    unfold g
    rw [scalar_chart hP₀ hw hδ hs zero_lt_one A hn ht f hv,sub_self,Prod.smul_fst,
      Prod.smul_snd,smul_eq_mul,smul_eq_mul,inv_mul_cancel_left₀ hδ.ne',
      inv_mul_cancel_left₀ hδ.ne']
    rfl
  intro z hz
  have hπ : δ ≤ π := by linarith only [hs,mul_le_mul_of_nonneg_left hP hδ.le,hδ]
  have hv : |z.2| ≤ π := by linarith
  unfold g
  rw [scalar_chart hP₀ hw hδ hs zero_lt_one A hn ht f hv,sub_self]
  have h₀ : (0:ℝ) ∈ Icc (-(1:ℝ)) 0 := by simp
  apply (A.W_bounds (lam := fun _ => f) h₀ _ _ hn.upper hn.mass).2.1
  rw [abs_mul,abs_of_pos (inv_pos.mpr hδ),inv_mul_le_iff₀ hδ]
  linarith


theorem sheet_expansion (ha : 1 < α) (hp : Band.Bump e φ) (K : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f μ r : ℝ} {u : ℝ → ℂ},
      Admissible e (Icc (-(1:ℝ)) 0) (signedDensity φ) (carrier (fun _ => r) u) →
      Band.SmoothWave e φ (α-1) f μ u → Band.JetBound e u 1 K →
      0 ≤ r → r*(8*K) ≤ 1/2 →
      let g := harmonic f (signedDensity φ) u
      ‖fderiv ℝ (safe α (sheet φ f u r)) 0 - (fderiv ℝ (safe α (strip φ)) 0 +
        r • fderiv ℝ (safe α g) 0)‖ ≤ C*r^2 := by
  obtain ⟨B,hB,hb,hd⟩ := FirstProfile.density_bounds hp
  obtain ⟨D,hD⟩ := control ha
  have hD' := hD.pos
  refine ⟨D*(64*B*|K|+32*B),by positivity,?_⟩
  intro f μ r u A h hK hr hr' g
  have hF := (strip_shear hp A.narrow).toUniform
  have hG := (eigen_harmonic A h hb).toUniform
  have hW := (sheet_bounds A hp f).1
  have ht : (0:ℝ) ∈ Icc (-(1:ℝ)) 0 := by simp
  have he (z : Point) : |sheet φ f u r z - (strip φ + r • g) z| ≤ (64*B*K+32*B)*r^2 := by
    rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,← sub_sub]
    refine (graph_mode_error hp A ht h hK hB.le hB.le le_rfl hr hr' hb hd (fun _ => f) z
      (fun _ _ => by simp [carrier])).trans_eq ?_
    ring
  have H := (hD.error ha hW (hF.add (hG.smul r)) he 0).2
  rw [safe_add ha hF (hG.smul r),safe_smul,fderiv_add
    ((hF.smooth ha).differentiable (by simp) 0)
    (((hG.smooth ha).differentiable (by simp) 0).const_smul r),
    fderiv_const_smul_field,← mul_assoc] at H
  rw [abs_of_nonneg hK.nonneg]
  exact H

end GsqgSingular.OldField
end
