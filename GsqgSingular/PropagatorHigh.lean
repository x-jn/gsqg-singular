module

public import GsqgSingular.PropagatorRadius

@[expose] public section

/-! # High-frequency energy estimate in ev:lv

The scalar N below measures τ of the graph source. The hypothesis hsource
is the norm conversion for F = i λ k ι N, with equality for the energy
space in ev:equation. On the early interval the factor 2 accommodates
τ(N) ≤ √2 ‖N‖∞. No frequency weight on the source is dropped.
The bounds apply at each k > 7/2 and require no choice of a frequency
lattice. The coefficient of the late source is linear in the radius
divisor P, as in ev:thin.
-/

noncomputable section
namespace GsqgSingular.Propagator

open Set MeasureTheory Filter

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A : ℝ → E →L[ℝ] E} {X F : ℝ → E} {N lam : ℝ → ℝ}
    {k f P Q S T s₀ ω h r₀ C D Λ a aI : ℝ}

/-- Conversion to the weighted energy numerator in ev:norm. -/
def vFactor (M : ℕ) (k : ℝ) := (1 + |k|)^M * Real.sqrt 2

theorem vFactor_nonneg (M : ℕ) (k : ℝ) : 0 ≤ vFactor M k := by
  unfold vFactor
  positivity

def amplitude (r₀ h t : ℝ) := r₀ * Real.exp (h * t)

/-- The value at the joining point belongs to the late branch. -/
def energyWeight (ω r₀ h S t : ℝ) :=
  if t < -S then ω else ω + amplitude r₀ h t

theorem amplitude_nonneg (hr : 0 ≤ r₀) (h t : ℝ) : 0 ≤ amplitude r₀ h t :=
  mul_nonneg hr (Real.exp_pos _).le

theorem amplitude_mono (hr : 0 ≤ r₀) (hh : 0 ≤ h) : Monotone (amplitude r₀ h) :=
  fun _ _ hu => mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hu hh)) hr

theorem energyWeight_ge (hr : 0 ≤ r₀) (ω h S t : ℝ) : ω ≤ energyWeight ω r₀ h S t := by
  unfold energyWeight
  split
  · exact le_rfl
  · exact le_add_of_nonneg_right (amplitude_nonneg hr h t)

/-- Supremum fᵛ over the common interval [u,0]. -/
def vSup (u : ℝ) (ρ w : ℝ → ℝ) (M : ℕ) (k : ℝ) (X : ℝ → E) : ℝ :=
  sSup ((fun t => Real.exp (ρ t * k) * vFactor M k * ‖X t‖ / w t) '' Icc u 0)

omit [NormedSpace ℝ E] in
theorem vSup_bounds {u B : ℝ} {ρ w : ℝ → ℝ} {M : ℕ}
    (hu : u ≤ 0) (hw : ∀ t ∈ Icc u 0, 0 < w t)
    (hb : ∀ t ∈ Icc u 0, Real.exp (ρ t * k) * vFactor M k * ‖X t‖ ≤ B * w t) :
    0 ≤ vSup u ρ w M k X ∧ vSup u ρ w M k X ≤ B := by
  let g t := Real.exp (ρ t * k) * vFactor M k * ‖X t‖ / w t
  have hbound : ∀ z ∈ g '' Icc u 0, z ≤ B := by
    rintro _ ⟨t,ht,rfl⟩
    exact (div_le_iff₀ (hw t ht)).mpr (hb t ht)
  have hm : g u ∈ g '' Icc u 0 := mem_image_of_mem _ (left_mem_Icc.mpr hu)
  have hnonneg : 0 ≤ g u := div_nonneg
    (mul_nonneg (mul_nonneg (Real.exp_pos _).le (vFactor_nonneg M k)) (norm_nonneg _))
    (hw u (left_mem_Icc.mpr hu)).le
  exact ⟨hnonneg.trans (le_csSup ⟨B,hbound⟩ hm),csSup_le ⟨_,hm⟩ hbound⟩

/-- Horizontal differentiation restores k without changing the polynomial
weight in the energy component of the source. -/
theorem scale_source {L τ R B G : ℝ} {M : ℕ} (hk : 0 ≤ k) (hL : 0 ≤ L)
    (hl : L ≤ Λ) (hB : 0 ≤ B)
    (hn : Real.sqrt 2 * G ≤ L * k * τ)
    (hw : Real.exp (R * k) * (1 + |k|)^M * τ ≤ B) :
    Real.exp (R * k) * vFactor M k * G ≤ Λ * B * k := by
  calc
    _ = Real.exp (R * k) * (1 + |k|)^M * (Real.sqrt 2 * G) := by unfold vFactor; ring
    _ ≤ Real.exp (R * k) * (1 + |k|)^M * (L * k * τ) :=
      mul_le_mul_of_nonneg_left hn (by positivity)
    _ = L * (Real.exp (R * k) * (1 + |k|)^M * τ) * k := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hw hL).trans (mul_le_mul_of_nonneg_right hl hB)) hk

variable [CompleteSpace E]

/-- The high-frequency branch for the moving strips. Here s₀ is the
left endpoint of I, -S is the joining point, and the extension for
times before s₀ is constant. The late bound is independent of D. -/
theorem ev_lv_moving (M : ℕ) (hf : 0 < f) (hp : 0 < P) (hQ : 0 < Q) (hS : 0 < S)
    (hk : 7/2 < k) (hω : 0 < ω) (hr : 0 ≤ r₀) (hh : 0 ≤ h)
    (hΛ : 0 ≤ Λ) (hD : 0 ≤ D) (hC : 0 ≤ C) (haI : 0 ≤ aI) (ha : 0 ≤ a)
    (he : -S ∈ Icc s₀ 0)
    (hA : ContinuousOn A (Icc s₀ 0)) (hF : IntervalIntegrable F volume s₀ 0)
    (hX : Solves A F s₀ 0 s₀ 0 X)
    (hI : ∀ u ∈ Icc s₀ 0, ∀ s ∈ Icc u 0, ‖flow hA u s‖ ≤ D)
    (hJ : ∀ u ∈ Icc (-S) 0, ∀ s ∈ Icc u 0, ‖flow hA u s‖ ≤ C)
    (hlI : ∀ r ∈ Icc s₀ (-S), lam r ∈ Icc 0 Λ)
    (hlJ : ∀ r ∈ Icc (-S) 0, lam r ∈ Icc 0 (2*f))
    (hsource : ∀ᵐ r ∂volume.restrict (Icc s₀ 0),
      Real.sqrt 2 * ‖F r‖ ≤ lam r * k * N r)
    (hgI : ∀ᵐ r ∂volume.restrict (Icc s₀ (-S)),
      Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M * N r ≤ 2 * ω * aI)
    (hgJ : ∀ᵐ r ∂volume.restrict (Icc (-S) 0),
      Real.exp (movingRadius f P Q S r * k) * (1 + |k|)^M * N r ≤
        r₀ * amplitude r₀ h r * a) :
    X s₀ = 0 ∧
    0 ≤ vSup (-(Q^2)) (movingRadius f P Q S) (energyWeight ω r₀ h S) M k
      (fun t => X (max s₀ t)) ∧
    vSup (-(Q^2)) (movingRadius f P Q S) (energyWeight ω r₀ h S) M k
      (fun t => X (max s₀ t)) ≤
      128 * P * Q^2 / f * D * Λ * aI + 128 * P * S * C * r₀ * a := by
  have hk₀ : 0 ≤ k := by linarith
  let R := fun s => 2 * f * (r₀ * amplitude r₀ h s * a)
  have hR (s : ℝ) (_ : s ∈ Icc (-S) 0) : 0 ≤ R s := by
    have := amplitude_nonneg hr h s
    unfold R
    positivity
  have hb := split_estimate hA (ρ := movingRadius f P Q S) he hF hX hk₀
    (rate_pos hf hp (sq_pos_of_pos hQ)) (rate_pos hf hp hS) (vFactor_nonneg M k)
    (by positivity : 0 ≤ Λ * (2 * ω * aI)) hR hD hC hI hJ
    (fun _ ht _ hu => (movingRadius_early f P Q hu.2 ht.2).ge)
    (fun _ _ _ hu => (movingRadius_late f P Q hu.1 hu.2).ge)
  have hi : ∀ᵐ r ∂volume.restrict (Icc s₀ (-S)),
      Real.exp (movingRadius f P Q S r * k) * vFactor M k * ‖F r‖ ≤ Λ * (2 * ω * aI) * k := by
    filter_upwards [ae_restrict_mem measurableSet_Icc, hgI,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right he.2) hsource] with r hu h₁ h₂
    exact scale_source hk₀ (hlI r hu).1 (hlI r hu).2 (by positivity) h₂ h₁
  have hj (s : ℝ) (hs : s ∈ Icc (-S) 0) :
      ∀ᵐ r ∂volume.restrict (Icc (-S) s),
      Real.exp (movingRadius f P Q S r * k) * vFactor M k * ‖F r‖ ≤ R s * k := by
    filter_upwards [ae_restrict_mem measurableSet_Icc,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right hs.2) hgJ,
      ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc he.1 hs.2) hsource] with r hu h₁ h₂
    have hv := hlJ r (Icc_subset_Icc_right hs.2 hu)
    have hpos := amplitude_nonneg hr h s
    exact scale_source hk₀ hv.1 hv.2 (by positivity : 0 ≤ r₀ * amplitude r₀ h s * a)
      h₂ (h₁.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (amplitude_mono hr hh hu.2) hr) ha))
  obtain ⟨h₁,h₂⟩ := hb hi hj
  refine ⟨hX.2.1, vSup_bounds (neg_nonpos.mpr (sq_nonneg _))
    (fun t _ => hω.trans_le (energyWeight_ge hr ω h S t)) ?_⟩
  intro t ht
  have hw := energyWeight_ge hr ω h S t
  have hE : D * (Λ * (2 * ω * aI)) * (1 / rate f P (Q^2)) ≤
      (128 * P * Q^2 / f * D * Λ * aI) * energyWeight ω r₀ h S t := by
    rw [inv_rate hf hp (sq_pos_of_pos hQ)]
    calc
      _ = (128 * P * Q^2 / f * D * Λ * aI) * ω := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hw (by positivity)
  rw [add_mul]
  rcases le_total t s₀ with hts | hst
  · rw [max_eq_left hts,hX.2.1,norm_zero,mul_zero]
    have hw₀ := hω.trans_le hw
    positivity
  rw [max_eq_right hst]
  rcases le_total t (-S) with htI | htJ
  · have hw₀ := hω.trans_le hw
    exact (h₁ t ⟨hst,htI⟩).trans (hE.trans (le_add_of_nonneg_right (by positivity)))
  refine (h₂ t ⟨htJ,ht.2⟩).trans (add_le_add hE ?_)
  rw [inv_rate hf hp hS,energyWeight,ite_eq_right (not_lt.mpr htJ)]
  unfold R
  calc
    _ = (128 * P * S * C * r₀ * a) * amplitude r₀ h t := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hω.le) (by positivity)

/-- The first strip has one affine radius and constant energy weight r₀.
Its late graph allowance is r₀² a, with no early source. -/
theorem ev_lv_first (M : ℕ) (hf : 0 < f) (hp : 0 < P) (hT : 0 < T)
    (hk : 7/2 < k) (hr : 0 < r₀) (hC : 0 ≤ C) (ha : 0 ≤ a)
    (hA : ContinuousOn A (Icc (-T) 0)) (hF : IntervalIntegrable F volume (-T) 0)
    (hX : Solves A F (-T) 0 (-T) 0 X)
    (hJ : ∀ u ∈ Icc (-T) 0, ∀ s ∈ Icc u 0, ‖flow hA u s‖ ≤ C)
    (hsource : ∀ᵐ r ∂volume.restrict (Icc (-T) 0),
      Real.sqrt 2 * ‖F r‖ ≤ f * k * N r)
    (hg : ∀ᵐ r ∂volume.restrict (Icc (-T) 0),
      Real.exp (firstRadius f P T r * k) * (1 + |k|)^M * N r ≤ r₀^2 * a) :
    X (-T) = 0 ∧ 0 ≤ vSup (-T) (firstRadius f P T) (fun _ => r₀) M k X ∧
    vSup (-T) (firstRadius f P T) (fun _ => r₀) M k X ≤ 32 * P * T * C * r₀ * a := by
  have hk₀ : 0 ≤ k := by linarith
  have hT₀ := neg_nonpos.mpr hT.le
  have ht := left_mem_Icc.mpr hT₀
  have hF' : ∀ᵐ r ∂volume.restrict (Icc (-T) 0),
      Real.exp (firstRadius f P T r * k) * vFactor M k * ‖F r‖ ≤ f * (r₀^2 * a) * k := by
    filter_upwards [hsource,hg] with r h₁ h₂
    exact scale_source hk₀ hf.le le_rfl (by positivity) h₁ h₂
  refine ⟨hX.2.1,vSup_bounds hT₀ (fun _ _ => hr) ?_⟩
  intro t h
  rw [duhamel hA ht h hF hX,map_zero,zero_add]
  refine (weighted_piece hA (ρ := firstRadius f P T) h ht h hF hk₀ (firstRate_pos hf hp hT)
    (vFactor_nonneg M k) (by positivity : 0 ≤ f * (r₀^2 * a)) hC
    (fun r hu => hJ r (Icc_subset_Icc_right h.2 hu) t ⟨hu.2,h.2⟩)
    (fun _ _ => (firstRadius_diff f P T _ _).ge)
    (ae_restrict_of_ae_restrict_of_subset (Icc_subset_Icc_right h.2) hF')).trans_eq ?_
  rw [inv_firstRate hf hp hT]
  field_simp

end GsqgSingular.Propagator
