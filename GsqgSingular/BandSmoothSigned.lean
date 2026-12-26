/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothFold

@[expose] public section

/-! # Alternating or repeated signs in the upper-interval integral -/

noncomputable section
open Set MeasureTheory Filter Real
open scoped InnerProductSpace ContDiff
namespace GsqgSingular.Band

variable {ε q R k d e : ℝ} {ν : Measure ℝ} {φ : ℝ → ℝ} {F f : ℝ → ℂ}
  {P : Type*}
  {K : Set P} {a : P → ℝ → ℂ}

def upperMask : ContDiffBump (1:ℝ) := ⟨1/4,1/2,by norm_num,by norm_num⟩

theorem upperMask_values (s : Scales q R ε) {z : ℝ} (hz : z ∈ I ε) :
    upperMask z = 1 ∧ upperMask (-z) = 0 := by
  constructor
  · apply upperMask.one_of_mem_closedBall
    rw [Metric.mem_closedBall,Real.dist_eq]
    exact abs_le.mpr ⟨by change -(1/4:ℝ) ≤ _; linarith [hz.1,s.thin],
      by change _ ≤ (1/4:ℝ); linarith [hz.2,s.thin]⟩
  apply upperMask.zero_of_le_dist
  rw [Real.dist_eq]
  exact le_trans (by change (1/2:ℝ) ≤ -(-z-1); linarith [hz.1,s.thin])
    (neg_le_abs _)

def upperExtension (a : P → ℝ → ℂ) (w : P × ℝ) (z : ℝ) :=
  upperMask z • a w.1 z + (w.2 * upperMask (-z)) • a w.1 (-z)

theorem upperExtension_smooth [NormedAddCommGroup P] [NormedSpace ℝ P]
    (ha : ContDiff ℝ ∞ (Function.uncurry a)) :
    ContDiff ℝ ∞ (Function.uncurry (upperExtension a)) := by
  have h₁ : ContDiff ℝ ∞ (fun w : (P × ℝ) × ℝ => a w.1.1 w.2) :=
    ha.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
  have h₂ : ContDiff ℝ ∞ (fun w : (P × ℝ) × ℝ => a w.1.1 (-w.2)) :=
    ha.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd.neg)
  exact ((upperMask.contDiff.comp contDiff_snd).smul h₁).add
    (((contDiff_snd.comp contDiff_fst).mul (upperMask.contDiff.comp contDiff_snd.neg)).smul h₂)

def signedStep (ν : Measure ℝ) (q k d : ℝ) (m f : ℝ → ℂ) (t : ℝ) :=
  m t * ∫ z, signedRow q k d f t z ∂ν

def extensionStep (ν : Measure ℝ) (q k d e : ℝ) (a : P → ℝ → ℂ) (p : P) (F : ℝ → ℂ)
    (t : ℝ) := upperExtension a (p,-e*d) t * ∫ z, graphRow q k F t z ∂both ν

theorem Paired.step (he : Paired ν d F f)
    (s : Scales q R ε) (p : Profile ε ν) (hd : |d| = 1)
    (a : P → ℝ → ℂ) (u : P) (e : ℝ)
    (hi : ∀ᵐ z ∂ν, Integrable (graphRow q k F z) (both ν)) :
    Paired ν e (extensionStep ν q k d e a u F) (signedStep ν q k d (a u) f) := by
  filter_upwards [p.strip,hi] with z hz hi'
  have hr := (he.reflection hd q k z hi').2
  have hu := (he.integral s p hz hi').2
  have hdd : (d:ℂ)^2 = 1 := by
    have h : d^2 = 1 := by rw [← sq_abs,hd,one_pow]
    exact_mod_cast h
  obtain ⟨h₁,h₂⟩ := upperMask_values s hz
  simp only [extensionStep,signedStep,upperExtension,hr,hu,neg_neg,h₁,h₂,mul_one,mul_zero,
    zero_smul,one_smul,zero_add,add_zero,true_and,Complex.real_smul]
  push_cast
  linear_combination (- (e:ℂ) * a u z * (∫ w, signedRow q k d f z w ∂ν)) * hdd

def signedChain (ν : Measure ℝ) (a : P → ℝ → ℂ) (q : ℝ) (p : ℕ → P) (k d : ℕ → ℝ)
    (f : ℝ → ℂ) : ℕ → ℝ → ℂ
  | 0 => f
  | n+1 => signedStep ν q (k n) (d n) (a (p n)) (signedChain ν a q p k d f n)

def extensionIndex (p : ℕ → P) (d : ℕ → ℝ) (n : ℕ) := (p n,-d (n+1)*d n)

theorem extensionIndex_mem {p : ℕ → P} {d : ℕ → ℝ} {n : ℕ}
    (hp : p n ∈ K) (hd : ∀ i, |d i| = 1) :
    extensionIndex p d n ∈ K ×ˢ Icc (-1:ℝ) 1 := by
  refine ⟨hp,abs_le.mp ?_⟩
  simp [extensionIndex,abs_mul,hd]

theorem Paired.chain {n : ℕ}
    (s : Scales q R ε) (h : Bump ε φ) (p : ℕ → P) (k d : ℕ → ℝ)
    (hd : ∀ i, |d i| = 1) (he : Paired (density φ) (d 0) F f)
    (hi : ∀ i < n, ∀ᵐ z, Integrable
      (graphRow q (k i) (graphChain φ (upperExtension a) q (extensionIndex p d) k F i) z)
        (both (density φ))) :
    Paired (density φ) (d n)
      (graphChain φ (upperExtension a) q (extensionIndex p d) k F n)
      (signedChain (density φ) a q p k d f n) := by
  induction n with
  | zero => exact he
  | succ n ih =>
    refine (ih fun i h₁ => hi i (Nat.lt_succ_of_lt h₁)).step s h.profile (hd n)
      a (p n) (d (n+1)) ?_
    exact h.strip_ae.mpr (ae_restrict_of_ae (hi n (Nat.lt_succ_self _)))

end GsqgSingular.Band
