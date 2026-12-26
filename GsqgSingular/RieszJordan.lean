/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRealSpectrum

@[expose] public section

/-!
# Algebraic simplicity off the imaginary axis

A left eigenvector of a real eigenvalue is obtained by exchanging the two
entries. Its pairing with the right eigenvector is nonzero since the odd
block is positive. This excludes Jordan chains on the full graph.
-/

noncomputable section
open Set MeasureTheory
open scoped RealInnerProductSpace
namespace GsqgSingular.Riesz
open Hyperplane (Pair Graph FullGraph graphEquiv)
open Band (Space Scales Profile)

section General
variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℂ F] {S T : F →L[ℂ] F} {b : F}

def Eigenline (P : F →L[ℂ] F) (z : ℂ) : Prop :=
  ∃ x ≠ 0, P x = z • x ∧ ∀ y, P y = z • y → ∃ a : ℂ, y = a • x

def SimpleEigen (P : F →L[ℂ] F) (z : ℂ) : Prop :=
  Eigenline P z ∧
    ∀ x y, P x = z • x → spectralShift P z y = x → x = 0

theorem rank_one_line {z : ℂ} (ht : Function.Bijective (spectralShift T z))
    (hd : ∀ x, ∃ c : ℂ, T x = S x + c • b)
    (he : ∃ x ≠ 0, S x = z • x) : Eigenline S z := by
  obtain ⟨x,hx,h₁⟩ := he
  have hs (v : F) (hv : S v = z • v) : ∃ a : ℂ, spectralShift T z v = a • b := by
    obtain ⟨a,ha⟩ := hd v
    exact ⟨-a,by rw [spectralShift_apply,ha,hv,← sub_sub,sub_self,zero_sub,neg_smul]⟩
  obtain ⟨a,ha⟩ := hs x h₁
  have hne : a ≠ 0 := fun h => hx (ht.1 (by rw [ha,h,zero_smul,map_zero]))
  refine ⟨x,hx,h₁,fun y hy => ?_⟩
  obtain ⟨c,hc⟩ := hs y hy
  exact ⟨c/a,ht.1 (by rw [hc,map_smul,ha,smul_smul,div_mul_cancel₀ _ hne])⟩

end General

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {α L k R ε g c a : ℝ}
  {H : Operators ν α L k} {X Y : Graph ν} {z : ℂ}

theorem Stabilized.line (h : Stabilized H g c) (hc : 0 < c)
    (s : Scales (α-1) R ε) (p : Profile ε ν)
    (hz : z.re ≠ 0) (hsp : z ∈ spectrum ℂ (H.complex s p)) :
    Eigenline (H.complex s p) z := by
  let P := signedGenerator (op (H.repaired g)) (op H.K) k
  have hs := Hyperplane.block_symmetric (H.repaired_symm g) (op_symm H.K_symm)
  have hb := positive_shift hs (Hyperplane.pairRotation _) k hc h.positive z hz
  exact rank_one_line (complexGraph_bijective s p P z hb)
    (complexGraph_rank s p (H.rank_step g)) ((h.alternative hc s p hz).mp hsp)

theorem Stabilized.real_no_chain (h : Stabilized H g c) (hc : 0 < c)
    (hk : 0 < k) (ha : a ≠ 0) (he : H.generator X = a • X)
    (hj : a • Y - H.generator Y = X) : X = 0 := by
  have he₁ : k • op H.K X.snd = a • X.fst := congrArg WithLp.fst he
  have he₂ : k • -op H.A X.fst = a • X.snd := congrArg WithLp.snd he
  have hj₁ : a • Y.fst - k • op H.K Y.snd = X.fst := congrArg WithLp.fst hj
  have hj₂ : a • Y.snd - k • -op H.A Y.fst = X.snd := congrArg WithLp.snd hj
  have h₁ := congrArg (fun x => ⟪x,Y.snd⟫) he₁
  have h₂ := congrArg (fun x => ⟪x,Y.fst⟫) he₂
  have h₃ := congrArg (fun x => ⟪x,X.snd⟫) hj₁
  have h₄ := congrArg (fun x => ⟪x,X.fst⟫) hj₂
  simp only [inner_sub_left,real_inner_smul_left,inner_neg_left,op_inner] at h₁ h₂ h₃ h₄
  rw [H.K_symm,real_inner_comm X.snd Y.fst] at h₃
  rw [H.A_symm,real_inner_comm X.fst Y.snd,real_inner_comm X.fst X.snd] at h₄
  have hxy : ⟪X.fst,X.snd⟫ = 0 := by linarith only [h₁,h₂,h₃,h₄]
  have hh := congrArg (fun x => ⟪x,X.snd⟫) he₁
  simp only [real_inner_smul_left,op_inner,hxy,mul_zero] at hh
  have hy : X.snd = 0 := by
    by_contra hy
    exact (mul_pos hk (Band.Hilbert.coercive_pos (op_coercive hc h.1) hy)).ne hh.symm
  rw [hy,map_zero,smul_zero] at he₁
  exact pair_ext ((smul_right_injective _ ha) (he₁.symm.trans (smul_zero _).symm)) hy

theorem Stabilized.simple (h : Stabilized H g c) (hc : 0 < c)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (hk : 0 < k)
    (hz : z.re ≠ 0) (hsp : z ∈ spectrum ℂ (H.complex s p)) :
    SimpleEigen (H.complex s p) z := by
  refine ⟨h.line hc s p hz hsp,?_⟩
  have h₀ := h.real hc s p hk hz hsp
  have hh : z = (z.re:ℂ) := by apply Complex.ext <;> simp [h₀]
  rw [hh]
  intro x y he hj
  obtain ⟨X,rfl⟩ := (graphEquiv s p).surjective x
  obtain ⟨Y,rfl⟩ := (graphEquiv s p).surjective y
  obtain ⟨h₁,h₂⟩ := (real_copies H s p _ X).mp he
  rw [Operators.complex,complexGraph_coordinates] at hj
  have hp := (graphEquiv s p).injective hj
  rw [doubledShift_apply,Complex.ofReal_re,Complex.ofReal_im,zero_smul,add_zero] at hp
  have hx := h.real_no_chain hc hk hz h₁ (Y:=Y.fst) (congrArg WithLp.fst hp)
  have hy := h.real_no_chain hc hk hz h₂ (Y:=Y.snd) (congrArg WithLp.snd hp)
  rw [show X = 0 from pair_ext hx hy,map_zero]

end GsqgSingular.Riesz
