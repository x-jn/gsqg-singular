/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszRootBranchBounds
public import GsqgSingular.RieszRootRate
public import GsqgSingular.RieszRootTorus

@[expose] public section

/-!
# The upper periodic branch with physical realization

The squared reduced growth rate t is an independent parameter.
For each sufficiently large horizontal integer a single continuous,
strictly decreasing branch runs from the neutral endpoint to a fixed
positive value of t. On the open side the selected profile realizes
the actual linearized scalar equation on the square torus.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology
namespace GsqgSingular.Riesz
open Band (Scales Bump density kc tauSq)
open Horizontal.VerticalJet (domain)

variable {α R ε : ℝ} {φ : ℝ → ℝ}

def Realized (φ : ℝ → ℝ) (α ε a R M : ℝ) (D B : ℕ → ℝ)
    (n : ℕ) (k μ : ℝ) : Prop :=
  let L := movingLength n k
  let δ := k/n
  let f := steadyScalar φ α L δ
  let u := steadyVelocity φ α L δ
  0 < δ ∧ δ*L = 2*π ∧ δ*n = k ∧ mean f = 0 ∧ Function.Even f ∧
    (∀ T : ℝ, 0 < T → Solves α f T (fun _ => f) (fun _ => u)) ∧
    0 < (fderiv ℝ u 0 (0,1)).1 ∧
    WaveBounds ε φ α L k μ M B ∧
    ∃ e, UnitMode φ α L δ a R ε μ n e ∧
      (∀ j, ∀ z ∈ domain ε, atJet e j μ (D j) z) ∧ ScalarMatrix φ α L δ a R μ n e D

theorem periodic_branch (ha : 1 < α) (hu : α < 2)
    (s : Scales (α-1) R ε) (p : Bump ε φ) [IsProbabilityMeasure (density φ)] :
    let ν := density φ
    let b := kc ν (α-1) 0
    let a := 3/4*b
    0 < a ∧ ∃ v : Band.Space ν, OriginVector ν (α-1) b v ∧
    0 < tuneLeading ν α b v ∧
    ∃ (T u w c C M : ℝ) (D B : ℕ → ℝ), 0 < T ∧ 0 < u ∧ 0 < w ∧
      0 < c ∧ 0 < C ∧ 0 < M ∧ (∀ j, 0 < D j) ∧ (∀ j, 0 < B j) ∧
      0 < centerFloor (α-1) R a ∧
      HasDerivWithinAt (fun k => tauSq ν (α-1) k 0) (-c) (Iic b) b ∧
      ∀ᶠ n : ℕ in atTop, 0 < n ∧ ∃ f : ℝ → ℝ,
        FrequencyBranch ν α a R T u w n f ∧
        fixedBottom ν α (movingLength n (f 0)) (f 0) = 0 ∧
        (∀ t ∈ Icc 0 T,
          |f t-(b-t/c+tuneLeading ν α b v*(n:ℝ)^(-(α+1)))| ≤
            C*(t^2+(n:ℝ)^(-(α+3)))) ∧
        ∀ t ∈ Ioc 0 T, Realized φ α ε a R M D B n (f t) (√t) := by
  intro ν b a
  have hb : 0 < b := Band.kc_pos s p.profile le_rfl (Band.Bstar_pos s p.profile)
  have ha' : 0 < a := by unfold a; positivity
  have hab : a < b := by unfold a; linarith
  obtain ⟨v,hv,hp,μ₀,c,C,M,D,B,hμ,hc,hC,hM,hD,hB,hf,hd,h⟩ := tuned_torus ha hu s p
  obtain ⟨U,u,w,hU,hu',hw,hh⟩ := frequency_branch ha hu s p ha' hab
  let T := min U (μ₀^2/2)
  have hT : 0 < T := lt_min hU (half_pos (sq_pos_of_pos hμ.1))
  refine ⟨ha',v,hv,hp,T,u,w,c,C,M,D,B,hT,hu',hw,hc,hC,hM,hD,hB,hf,hd,?_⟩
  filter_upwards [h,hh,moving_neutral ha hu s p ha'] with n hn hn' h₀
  obtain ⟨f,h₁⟩ := hn'
  have hs : FrequencyBranch ν α a R T u w n f := h₁.restrict (min_le_left _ _)
  have hz : (0:ℝ) ∈ Icc 0 T := ⟨le_rfl,hT.le⟩
  have hr := hs.at_rate hz
  rw [sqrt_zero] at hr
  have H (t : ℝ) (ht : t ∈ Ioc 0 T) :
      |f t-(b-t/c+tuneLeading ν α b v*(n:ℝ)^(-(α+1)))| ≤
        C*(t^2+(n:ℝ)^(-(α+3))) ∧ Realized φ α ε a R M D B n (f t) (√t) := by
    have ht' := lt_of_le_of_lt (ht.2.trans (min_le_right _ _))
      (half_lt_self (sq_pos_of_pos hμ.1))
    have hi : √t ∈ Ioo 0 μ₀ := ⟨sqrt_pos.mpr ht.1,(sqrt_lt' hμ.1).mpr ht'⟩
    obtain ⟨k,hk,he,hδ,hper,he',hm,hev,hsol,hβ,hat,hrest⟩ := hn.2 _ hi
    have hh' : k = f t := ((hs.2.2.1 t (Ioc_subset_Icc_self ht)).2 k
      (Ioo_subset_Icc_self hk)).mp hat
    rw [← hh']
    rw [show (√t)^4 = t^2 by rw [show (4:ℕ) = 2*2 by decide,pow_mul,sq_sqrt ht.1.le],
      sq_sqrt ht.1.le] at he
    exact ⟨he,hδ,hper,he',hm,hev,hsol,hβ,hrest⟩
  refine ⟨hn.1,f,hs,h₀ _ (Ioo_subset_Icc_self (hs.2.2.1 0 hz).1) hr,
    ?_,fun t ht => (H t ht).2⟩
  refine closed_bound hT ?_ ?_ (fun t ht => (H t ht).1)
  · have := hs.1
    fun_prop
  · fun_prop

end GsqgSingular.Riesz
