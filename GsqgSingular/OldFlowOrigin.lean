/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowTransform
public import GsqgSingular.OldFlowHull
public import GsqgSingular.OldFlowBarrier

@[expose] public section

/-!
# Averaging from the origin in the early regime

The bound needed along perturbed trajectories follows from exactly the
same derivative estimates as the variational bound, by averaging on
the segment from the origin before the proposed first exit.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Real MovingFrame Stretch

variable {U : Velocity} {k : ℝ → ℝ} {a b T B E R D w t : ℝ}
    {x y p : Point} {M : ℝ → Mat} {P : ℝ → Set Point} (F : Frame T M)

/-- The entries in the rotating frame differ from those of the residual
by two explicit terms in the second column. -/
theorem matrix_action (ht : t ∈ Icc 0 T) (A : Mat) (z : Point) :
    relativeMatrix F (N := fun _ => A) t z =
      (shear (M t) (F.e t)*z.2,-2*chi (M t) (F.e t)*z.2) +
      transpose (F.e t) ((A - M t) (rotation (F.e t) z)) := by
  change transpose (F.e t) (A (rotation (F.e t) z)) - chi (M t) (F.e t) • z -
    omega (M t) (F.e t) • J z = _
  rw [mat_sub,map_sub,conjugation (F.trace _ ht)]
  ext <;> simp only [J_apply,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

theorem residual_action (hw : 0 < w) (ht : t ∈ Icc 0 T) (A : Mat) (z : Point)
    (hz : U t (F.A w t z) = A (F.A w t z)) :
    F.residual w U t z = transpose (F.e t) ((A - M t) (rotation (F.e t) z)) := by
  rw [Frame.residual,hz,← mat_sub,Frame.B,Frame.A,Frame.O,mat_smul,mat_smul,
    map_smul,map_smul,inv_smul_smul₀ (F.δ_pos hw ht).ne']

theorem normalized_action (hw : 0 < w) (ht : t ∈ Icc 0 T) (A : Mat) (z : Point)
    (hz : U t (F.A w t (F.g t ^ 2 • z)) = A (F.A w t (F.g t ^ 2 • z))) :
    normalized F (moving F w U) t z = relativeMatrix F (N := fun _ => A) t z := by
  have hg := pow_ne_zero 2 (F.positive _ ht).ne'
  rw [normalized,moving,residual_action F hw ht A _ hz,smul_add,map_smul,
    map_smul,map_smul,inv_smul_smul₀ hg,matrix_action F ht]
  have hd : F.drift t (F.g t ^ 2 • z) = F.g t ^ 2 • F.drift t z := by
    ext <;> simp [Frame.drift]
    ring
  rw [hd,inv_smul_smul₀ hg]
  ext <;> simp only [Frame.drift,Prod.fst_add,Prod.snd_add,Prod.fst_sub,Prod.snd_sub,
    Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> ring

/-- A single time, requiring the shear estimates only on a convex plateau. -/
theorem normalized_shear (hw : 0 < w) (ht : t ∈ Icc 0 T)
    (hcv : Convex ℝ (P t)) (h₀ : (0:Point) ∈ P t) (hu : U t 0 = 0)
    (hc : ContinuousOn (fderiv ℝ (U t)) (P t))
    (hd : ∀ x ∈ P t, DifferentiableAt ℝ (U t) x)
    (hs : ∀ x ∈ P t, Shear (localEntry F t (fderiv ℝ (U t) x))
      (chi (M t) (F.e t)) B E)
    (hx : ‖x‖ ≤ R) (hp : F.A w t (F.g t ^ 2 • x) ∈ P t) :
    |(normalized F (moving F w U) t x).1| ≤ B*|x.2|+E*R ∧
    |(normalized F (moving F w U) t x).2 + 2*chi (M t) (F.e t)*x.2| ≤ E*R := by
  let z := F.A w t (F.g t ^ 2 • x)
  let A := average (U t) z 0
  have he : A z = U t z := by
    simpa only [hu,sub_zero] using average_apply hcv hp h₀ hc hd
  have ha : A ∈ hull (fderiv ℝ (U t) '' P t) :=
    average_mem hcv hp h₀ hc (fun _ h => mem_image_of_mem _ h)
  have hm := shear_hull F t (B := B) (E := E) (χ := chi (M t) (F.e t)) ha (by
    rintro _ ⟨q,hq,rfl⟩
    exact hs q hq)
  rw [normalized_action F hw ht A x he.symm]
  exact hm.action hx

/-- The measured cost is divided by `g²`. The ratio estimate from the
initial time gives the uniform factor four. -/
theorem early_zone (hw : 0 < w) (ha : 0 ≤ a) (haT : a ≤ T)
    (hm : ContinuousOn M (Icc 0 T))
    (hg : ∀ r s, 0 ≤ r → r ≤ s → s ≤ a → F.g r ≤ 2*F.g s)
    (hB : 0 ≤ B) (hE : 0 ≤ E) (hD : 0 ≤ D) (hR : 0 ≤ R)
    (hk : ∀ r ∈ Icc 0 a, k r / F.δ w r ≤ D)
    (hcv : ∀ r ∈ Ioo 0 a, Convex ℝ (P r))
    (hp : ∀ r ∈ Ioo 0 a, ∀ x : Point, ‖x‖ < R → F.A w r (F.g r ^ 2 • x) ∈ P r)
    (h₀ : ∀ r ∈ Ioo 0 a, (0:Point) ∈ P r) (hu : ∀ r ∈ Ioo 0 a, U r 0 = 0)
    (hc : ∀ r ∈ Ioo 0 a, ContinuousOn (fderiv ℝ (U r)) (P r))
    (hd : ∀ r ∈ Ioo 0 a, ∀ x ∈ P r, DifferentiableAt ℝ (U r) x)
    (hs : ∀ r ∈ Ioo 0 a, ∀ x ∈ P r, Shear (localEntry F r (fderiv ℝ (U r) x))
      (chi (M r) (F.e r)) B E) :
    EarlyZone (normalized F (moving F w U)) (fun r => k r / F.δ w r / F.g r ^ 2)
      F.g (fun r => chi (M r) (F.e r)) 0 a B E (4*D) R := by
  have ht : Icc 0 a ⊆ Icc 0 T := Icc_subset_Icc_right haT
  refine ⟨hB,hE,by positivity,hR,frame_g_ac F ha ht (hm.mono ht),
    fun r hr => F.positive _ (ht hr), fun r hr => (F.dg r (ht hr)).mono ht,hg,?_,?_⟩
  · intro r hr
    have h := length_squared (F.positive _ (ht (left_mem_Icc.mpr ha))).le
      (hg 0 r le_rfl hr.1 hr.2)
    rw [F.g_zero,one_pow] at h
    apply (div_le_iff₀ (pow_pos (F.positive _ (ht hr)) 2)).mpr
    linarith only [hk r hr,mul_le_mul_of_nonneg_right h hD]
  · intro r hr x hx
    exact normalized_shear F hw (ht (Ioo_subset_Icc_self hr)) (hcv r hr) (h₀ r hr)
      (hu r hr) (hc r hr) (hd r hr) (hs r hr) hx.le (hp r hr x hx)

end GsqgSingular.OldFlow
end
