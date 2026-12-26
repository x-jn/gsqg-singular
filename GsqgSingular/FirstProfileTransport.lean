/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.FirstProfilePersistence
public import GsqgSingular.FirstProfileShape

@[expose] public section

/-!
# Restoring the first transport with a rough exterior source

The exterior stream Φ is a smooth periodic extension in physical space.
The scaled potential Ψ needs an actual derivative only on the open
transition bands. Agreement of the velocities there suffices.
-/

noncomputable section
namespace GsqgSingular.FirstProfile

open Set GraphLevel FirstScale
open Synthesis (rotatedGradient)
open scoped Real ContDiff

variable {α P T e f t δ a : ℝ} {p : ℝ → ℝ} {Z : Event → ℝ}
  {Φ Ψ : Field} {G : Field}

theorem wrap_gradient (hP : 0 < P) (hs : δ * P = 2*π) (hp : Periodic Φ) (z : Point) :
    rotatedGradient Φ (δ • wrap hP z) = rotatedGradient Φ (δ • z) := by
  obtain ⟨n,hn⟩ := center_translates hP z.2
  have he : δ • wrap hP z = δ • z + lattice (0,-n) := by
    ext
    · simp [wrap,lattice]
    · simp only [wrap,Prod.smul_snd,smul_eq_mul,Prod.snd_add,lattice,Int.cast_neg,
        ← hn,zsmul_eq_mul,← hs]
      ring
  rw [he, gradient_periodic hp _ _]

theorem hamiltonian_scale (hδ : 0 < δ) (A : Point →L[ℝ] ℝ) :
    δ • GraphLevel.hamiltonian (δ⁻¹ • A) = GraphLevel.hamiltonian A := by
  ext <;> simp [GraphLevel.hamiltonian,hδ.ne']

theorem exterior_extension (hP : 0 < P) (hδ : 0 < δ) (hs : δ * P = 2*π) (hp : Periodic Φ)
    (hd : ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
      DifferentiableAt ℝ Ψ z ∧ rotatedGradient Φ (δ • z) = δ • rotatedGradient Ψ z)
    (z : Point) :
    ∃ A : Point →L[ℝ] ℝ,
      (3/4 < |(wrap hP z).2| → |(wrap hP z).2| < 5/4 → HasFDerivAt Ψ A (wrap hP z)) ∧
      rotatedGradient Φ (δ • z) = δ • GraphLevel.hamiltonian A := by
  by_cases h : 3/4 < |(wrap hP z).2| ∧ |(wrap hP z).2| < 5/4
  · obtain ⟨h₁,h₂⟩ := hd (wrap hP z) h.1 h.2
    exact ⟨_,fun _ _ => h₁.hasFDerivAt,(wrap_gradient hP hs hp z).symm.trans h₂⟩
  · exact ⟨δ⁻¹ • fderiv ℝ Φ (δ • z),fun h₁ h₂ => (h ⟨h₁,h₂⟩).elim,
      (hamiltonian_scale hδ _).symm⟩

theorem restore (hδ : 0 < δ) {w : Path} {φ : Field}
    (he : Synthesis.potential α (physical a δ (w t)) = physical (δ^2) δ φ)
    (ht : ∀ z, ∃ A : Point →L[ℝ] ℝ, rotatedGradient Φ (δ • z) = δ • GraphLevel.hamiltonian A ∧
      HasDerivWithinAt (fun r => w r z)
        (-(fderiv ℝ (w t) z (rotatedGradient φ z + GraphLevel.hamiltonian A))) (Icc 0 T) t)
    (x : Point) :
    HasDerivWithinAt (fun r => physical a δ (w r) x)
      (-(fderiv ℝ (physical a δ (w t)) x
        (rotatedGradient (Synthesis.potential α (physical a δ (w t))) x + rotatedGradient Φ x)))
      (Icc 0 T) t := by
  obtain ⟨A,h₁,h₂⟩ := ht (δ⁻¹ • x)
  rw [smul_inv_smul₀ hδ.ne'] at h₁
  have hv : rotatedGradient (physical (δ^2) δ φ) x = δ • rotatedGradient φ (δ⁻¹ • x) := by
    ext <;> simp only [rotatedGradient,physical_differential,
      Prod.smul_fst,Prod.smul_snd,smul_eq_mul] <;> field_simp
  rw [he,hv,h₁,← smul_add,physical_differential,map_smul,smul_eq_mul,
    inv_mul_cancel_left₀ hδ.ne',← mul_neg]
  exact h₂.const_mul a

theorem transport (hG : TorusKernel α G)
    (hP : 0 < P) (hw : 5/2 < P) (hδ : 0 < δ) (hs : δ * P = 2*π)
    (hT : 0 < T) (hf : 0 < f)
    (A : Admissible e (Icc (-T) 0) p Z) (hn : Normalized e p)
    (hper : ∀ y ∈ bands e, Function.Periodic (fun x => Z ((t-T,x),y)) (f*P))
    (ht : t ∈ Icc 0 T)
    (hF : Continuous (firstTorus hP T f a δ p Z t))
    (hFp : Periodic (firstTorus hP T f a δ p Z t))
    (hFb : Summable fun k => ‖fourier (firstTorus hP T f a δ p Z t) k‖)
    (hΦ : Periodic Φ)
    (hd : ∀ z : Point, 3/4 < |z.2| → |z.2| < 5/4 →
      DifferentiableAt ℝ Ψ z ∧ rotatedGradient Φ (δ • z) = δ • rotatedGradient Ψ z)
    (he : GraphEquation (Icc (-T) 0) e (onPeriod P (scaledKernel a δ G)) p
      (fun _ => f) Z (t-T) 1 0 Ψ) :
    let F := firstTorus hP T f a δ p Z
    ContDiff ℝ 1 (Synthesis.potential α (F t)) ∧
    ∀ x, HasDerivWithinAt (fun r => F r x)
      (-(fderiv ℝ (F t) x (rotatedGradient (Synthesis.potential α (F t)) x +
        rotatedGradient Φ x))) (Icc 0 T) t := by
  intro F
  let w := firstPath hP T f p Z
  let K := scaledKernel a δ G
  let stream := cellPotential P K (w t)
  have hi : UniqueDiffOn ℝ (Icc (-T) 0) := uniqueDiffOn_Icc (by linarith)
  obtain ⟨M,hm,hM⟩ := A.periodic_horizontal_bound hi (first_mem ht)
    (mul_ne_zero hf.ne' hP.ne') hper
  have hK := hG.scaled_strip P a hδ
  have hc : Continuous (w t) := by
    have B := first_admissible hT A
    have hl : ContDiffOn ℝ 1 (fun _ => f) (Icc 0 T) := contDiffOn_const
    have h0 (q : Point) : 5/4 ≤ |q.2| → scalarPath p (fun _ => f) (firstGraph T Z) t q = 0 :=
      (B.W_bounds ht q.1 q.2 hn.upper hn.mass).2.2
    exact (periodize_smooth hP hw h0 (slice_smooth (B.W_C1 (uniqueDiffOn_Icc hT) hl) ht)).continuous
  have hh := first_stream hP hw hT A hn hK ht hm hM f
  have hpot : Synthesis.potential α (physical a δ (w t)) = physical (δ^2) δ stream := by
    funext z
    exact physical_potential hG hδ hP hs (periodize_vertical hP _) hc hF hFp hFb z (hh.1 _)
  constructor
  · change ContDiff ℝ 1 (Synthesis.potential α (physical a δ (w t)))
    rw [hpot]
    exact contDiff_const.mul (hh.2.2.comp (contDiff_id.const_smul δ⁻¹))
  · apply restore (w := w) hδ hpot
    intro z
    obtain ⟨d,h₁,h₂⟩ := exterior_extension hP hδ hs hΦ hd z
    exact ⟨d,h₂,first_transport hP hw hT A hn hK (hG.scaled_vertical a hs) ht hf hm hM he z d h₁⟩

end GsqgSingular.FirstProfile
