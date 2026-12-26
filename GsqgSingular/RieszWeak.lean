/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszReplica

@[expose] public section

/-!
# The genuine integral equations of the corrected pencil

Both integral kernels are evaluated on L² representatives. The weak
identities imply almost everywhere equalities on the positive strip.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped InnerProductSpace
namespace GsqgSingular.Riesz
open Band (Space Profile density kc Scales Bump)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {V : ℝ → ℝ} {E : ℝ × ℝ → ℝ}
  {b q R ε k η a α δ L : ℝ} {x y : Space ν}

def eAction (E : ℝ × ℝ → ℝ) (x : Space ν) (t : ℝ) := ∫ u, E (t,u) * x u ∂ν

theorem Small.e_rows (H : Small ν V E b) (x : Space ν) :
    Integrable (fun w => E w * x w.2) (ν.prod ν) :=
  (((Lp.memLp x).integrable (by norm_num)).comp_snd ν).bdd_mul
    H.kernel.aestronglyMeasurable H.ker_le

theorem Small.v_action (H : Small ν V E b) (x : Space ν) :
    Integrable (fun t => V t * x t) ν :=
  ((Lp.memLp x).integrable (by norm_num)).bdd_mul H.diagonal.aestronglyMeasurable H.diag_le

theorem Small.e_action (H : Small ν V E b) (x y : Space ν) :
    (∫ w, ePair E x y w ∂ν.prod ν) = ∫ t, eAction E x t * y t ∂ν := by
  rw [integral_prod _ (H.e_integrable x y)]
  refine integral_congr_ae ?_
  filter_upwards with t
  rw [eAction,← integral_mul_const]
  exact integral_congr_ae (Eventually.of_forall fun z => by simp only [ePair]; ring)

theorem Small.action_of_corrected (H : Small ν V E b) (s : Scales q R ε)
    (p : Profile ε ν) (h : ∀ z, corrected ν q k η V E x z = a * ⟪y,z⟫_ℝ) :
    ∀ᵐ t ∂ν, Band.action ν q k 0 η x t + (V t*x t - eAction E x t) = a * y t := by
  have h₀ := Band.action_integrable s p (Lp.memLp x) k 0 η
  have h₁ := H.v_action x
  have h₂ : Integrable (eAction E x) ν := (H.e_rows x).integral_prod_left
  refine Integrable.ae_eq_of_forall_setIntegral_eq _ _ (h₀.add (h₁.sub h₂))
    (((Lp.memLp y).integrable (by norm_num)).const_mul a) ?_
  intro S hS hfin
  let z := indicatorConstLp 2 hS hfin.ne (1:ℝ)
  have he := h z
  rw [corrected,Band.weak_action s p,real_inner_comm z y,L2.inner_indicatorConstLp_one hS hfin.ne,
    extra,H.e_action] at he
  have h₃ : Integrable (fun t => V t*x t - eAction E x t) ν := h₁.sub h₂
  rw [integral_const_mul,← he,integral_add h₀.integrableOn h₃.integrableOn,
    integral_sub h₁.integrableOn h₂.integrableOn]
  have hz : ⇑z =ᵐ[ν] S.indicator (fun _ => (1:ℝ)) := indicatorConstLp_coeFn
  congr 1
  · rw [← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [hz] with t ht
    by_cases hh : t ∈ S <;> simp [ht,hh]
  congr 1
  · rw [← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [hz] with t ht
    by_cases hh : t ∈ S <;> simp [vPair,ht,hh]
  rw [← integral_indicator hS]
  refine integral_congr_ae ?_
  filter_upwards [hz] with t ht
  by_cases hh : t ∈ S <;> simp [ht,hh]

def periodicPair (α L k η : ℝ) (w : ℝ × ℝ) :=
  periodicBlock (α-1) L k (Band.a w) + (η-1) * periodicBlock (α-1) L k (Band.r w)

def periodicT (α L k η : ℝ) (x : Space ν) (t : ℝ) :=
  ∫ z, periodicPair α L k η (t,z) * x z ∂ν

theorem periodicPair_eq (hk : 0 < k) (α L η : ℝ) (w : ℝ × ℝ) (hw : 0 ≤ Band.r w) :
    periodicPair α L k η w =
      Band.kernel (α-1) k η w + imageKernel α L k η w := by
  simp only [periodicPair,Band.kernel,imageKernel,replica,block,abs_of_pos hk,
    abs_of_nonneg (Band.a_nonneg _),abs_of_nonneg hw]
  ring

theorem periodic_row (H : Small ν (shearError ν α L) (imageKernel α L k η) b)
    (s : Scales (α-1) R ε) (p : Profile ε ν) (hk : 0 < k)
    (h : ∀ z, corrected ν (α-1) k η (shearError ν α L) (imageKernel α L k η) x z =
      a * ⟪y,z⟫_ℝ) :
    ∀ᵐ t ∂ν, Integrable (fun z => periodicPair α L k η (t,z) * x z) ν ∧
      periodicU ν (α-1) L t * x t - periodicT α L k η x t = a * y t := by
  filter_upwards [H.action_of_corrected s p h,Band.action_split s p (Lp.memLp x) k 0 η,
    (H.e_rows x).prod_right_ae,p.strip] with t ht hi he hs
  have hh : (fun z => periodicPair α L k η (t,z) * x z) =ᵐ[ν] fun z =>
      Band.kernel (α-1) k η (t,z) * x z + imageKernel α L k η (t,z) * x z := by
    filter_upwards [p.strip] with z hz
    rw [periodicPair_eq hk _ _ _ _ (by
      simp only [Band.r]
      linarith [(s.point hs).1,(s.point hz).1]),add_mul]
  refine ⟨(hi.1.add he).congr hh.symm,?_⟩
  rw [periodicT,integral_congr_ae hh,integral_add hi.1 he]
  rw [hi.2,shearError,eAction,Band.T] at ht
  linear_combination ht

def DirectPeriodic (α L k a : ℝ) (x y : Space ν) : Prop :=
  ∀ᵐ t ∂ν,
    Integrable (fun z => periodicPair α L k 0 (t,z) * y z) ν ∧
    Integrable (fun z => periodicPair α L k 2 (t,z) * x z) ν ∧
    periodicU ν (α-1) L t * y t - periodicT α L k 0 y t = a*x t ∧
    periodicU ν (α-1) L t * x t - periodicT α L k 2 x t = -a*y t

theorem periodicWeak.direct {n : ℤ} {φ : ℝ → ℝ}
    [IsProbabilityMeasure (density φ)] {u v : Space (density φ)}
    (hm : periodicWeak (density φ) α L (δ*n) a u v)
    (ha : 1 < α) (hu : α < 2) (hL : 10*π < L) (hδ : 0 < δ)
    (hper : δ*L = 2*π) (hk : 0 < δ*n)
    (s : Scales (α-1) R ε) (p : Bump ε φ) : DirectPeriodic α L (δ*n) a u v := by
  have hn : n ≠ 0 := by rintro rfl; simp at hk
  filter_upwards [periodic_row (image_small ha hu hL hδ hper hn s p
    (by norm_num : |(0:ℝ)-1| ≤ 1)) s p.profile hk hm.1,
    periodic_row (image_small ha hu hL hδ hper hn s p (by norm_num : |(2:ℝ)-1| ≤ 1))
      s p.profile hk hm.2] with t h₀ h₂
  exact ⟨h₀.1,h₂.1,h₀.2,h₂.2⟩

end GsqgSingular.Riesz
