/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszQuadrature

@[expose] public section

/-!
# Linear independence for both real quadratures at every time
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped ContDiff ComplexConjugate Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump)

variable {α R ε b L δ : ℝ} {φ : ℝ → ℝ} {ι : Type*}

def paritySpace (σ : ℝ) : Submodule ℝ Field where
  carrier := {f | ∀ z, f (-z) = σ * f z}
  zero_mem' := by intro z; simp
  add_mem' := by
    intro f g hf hg z
    rw [Pi.add_apply,Pi.add_apply,hf z,hg z,mul_add]
  smul_mem' := by
    intro c f hf z
    rw [Pi.smul_apply,Pi.smul_apply,hf z,smul_eq_mul,smul_eq_mul,mul_left_comm]

theorem quadratures_independent {f g : ι → Field} (hf : LinearIndependent ℝ f)
    (hg : LinearIndependent ℝ g) (he : ∀ i, Function.Even (f i))
    (ho : ∀ i, Function.Odd (g i)) : LinearIndependent ℝ (Sum.elim f g) := by
  have hd : Disjoint (paritySpace 1) (paritySpace (-1)) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    funext z
    have h₁ : x (-z) = 1*x z := hx z
    have h₂ : x (-z) = -1*x z := hx' z
    rw [Pi.zero_apply]
    linarith only [h₁,h₂]
  refine hf.sum_type hg (hd.mono (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_))
  · rintro _ ⟨i,rfl⟩ z
    rw [he i z,one_mul]
  rintro _ ⟨i,rfl⟩ z
  rw [ho i z,neg_one_mul]

theorem paired_modes (ha : 1 < α) (hu : α < 2) (s : Scales (α-1) R ε)
    (p : Bump ε φ) (hL : 10 < L) (hδ : 0 < δ) (hper : δ*L = 2*π) (hb : 0 < b)
    (n : ι → ℤ) (hi : Function.Injective n) (hn : ∀ i, δ*n i ∈ Ioc 0 b)
    (a : ι → ℝ) (hm : ∀ i, PhysicalMode φ α L δ ε (n i) (a i)) :
    ∃ (w : ι ⊕ ι → Path) (v : ι ⊕ ι → Velocity),
      (∀ i, LinearizedScalar α (steadyScalar φ α L δ) (steadyVelocity φ α L δ) (w i) (v i)) ∧
      (∀ i t, w i t = exp (Sum.elim (fun i => δ*n i*a i) (fun i => δ*n i*a i) i*t) • w i 0) ∧
      (∀ i, ∃ z, Tendsto (fun t => |w i t z|) atTop atTop) ∧
      (∀ t, LinearIndependent ℝ (fun i => w i t)) := by
  have hn' (i : ι) : n i ≠ 0 := by
    intro he
    have hh := (hn i).1
    rw [he,Int.cast_zero,mul_zero] at hh
    exact lt_irrefl _ hh
  choose F h using fun i => (hm i).quadratures ha hu hL hδ hper (hn' i) s p
  let d (i : ι) := δ*n i*a i
  let W (G : ι → ℝ → ℂ) (i : ι) := perturbation α δ (d i) (n i) (G i)
  let V (G : ι → ℝ → ℂ) (i : ι) := perturbationVelocity α δ (d i) (n i) (G i)
  let G := fun i => rotateProfile (F i)
  refine ⟨Sum.elim (W F) (W G),Sum.elim (V F) (V G),?_,?_,?_,?_⟩
  · rintro (i|i)
    · exact (h i).1.general
    exact (h i).2.1
  · rintro (i|i) t <;>
      simp only [Sum.elim_inl,Sum.elim_inr,W,d,perturbation,growth,mul_zero,exp_zero,mul_one,
        smul_smul] <;> rw [mul_comm]
  · rintro (i|i)
    · exact (h i).2.2.2.2.1
    exact (h i).2.2.2.2.2
  intro t
  have hx := perturbation_independent (α:=α) hδ hb n hi hn F d t
    (fun i => ((h i).2.2.2.1 t).1)
  have hy := perturbation_independent (α:=α) hδ hb n hi hn G d t
    (fun i => ((h i).2.2.2.1 t).2)
  have hv := quadratures_independent hx hy
    (fun i => ((h i).1.2.2 t).2.2.2.1) (fun i => (h i).2.2.1 t)
  rw [show (fun i => Sum.elim (W F) (W G) i t) =
      Sum.elim (fun i => W F i t) (fun i => W G i t) by funext i; cases i <;> rfl]
  exact hv

end GsqgSingular.Riesz
