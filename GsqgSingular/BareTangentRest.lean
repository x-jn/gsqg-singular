/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.BareTangentPlateau

@[expose] public section

/-!
# A nonvacuous specialization with the external flow at rest

This gives explicit nonconstant initial profiles, an arbitrary finite
order of truncation and a quantitative residual for the compact square
kernel. It concerns the bare equation alone.
-/

noncomputable section
open Set Real Filter MeasureTheory
open scoped ContDiff
namespace GsqgSingular.BareTangent

open TorusFlow Scales
open MovingFrame (Frame Mat chi shear dot omega traceless)
open OldFlow (CommonGrowth normE normE_nonneg)
open PV.Convolution.Growth (Gevrey)
open Band (Bump)

variable {S T₀ a b R : ℝ}

def frozen (S : ℝ) : Frame S 0 where
  g := fun _ => 1
  e := fun _ => (1,0)
  g_zero := rfl
  e_zero := rfl
  positive := fun _ _ => one_pos
  unit := fun _ _ => by norm_num [dot]
  trace := fun _ _ => by simp [traceless]
  dg := fun r _ => by
    simpa [chi,dot] using hasDerivWithinAt_const r (Icc 0 S) (1:ℝ)
  de := fun r _ => by
    simpa [omega,dot] using hasDerivWithinAt_const r (Icc 0 S) ((1,0):Point)

theorem atRest (h : 0 < S) : Regular S 0 := by
  refine ⟨h,continuousOn_const,fun _ _ => differentiable_const _,?_,fun _ _ _ _ => rfl⟩
  simp only [Pi.zero_apply,fderiv_zero]
  exact continuousOn_const

private theorem const_endpoint {f : ℝ → ℝ} (hab : a ≤ b)
    (hac : AbsolutelyContinuousOnInterval f a b)
    (hd : ∀ᵐ t, t ∈ Icc a b → HasDerivAt f 0 t) : f b = f a := by
  have h : |f b - f a| ≤ ∫ _ : ℝ in a..b, (0:ℝ) := by
    apply OldFlow.ac_increment hab hac intervalIntegrable_const
    filter_upwards [hd] with t ht hr
    rw [(ht hr).deriv,abs_zero]
  simpa [sub_eq_zero] using h

theorem frozen_growth (hR : 1 ≤ R) :
    CommonGrowth (fun _ => {0}) (frozen T₀).g 0 S R := by
  intro A hA u v hu huv hv X hX
  have hd : ∀ᵐ t, t ∈ Icc u v → HasDerivAt X 0 t := by
    filter_upwards [hA,hX.law] with t ht hx htv
    have he : A t = 0 := OldFlow.hull_subset (convex_singleton (𝕜 := ℝ) (0:Mat))
      isClosed_singleton (Subset.rfl : ({0} : Set Mat) ⊆ {0})
      (ht (Icc_subset_Icc hu hv htv))
    simpa [he] using hx htv
  have he : X v = X u := by
    apply Prod.ext
    · apply const_endpoint (f := fun t => (X t).1) huv (OldFlow.ac_fst hX.ac)
      filter_upwards [hd] with t ht htv
      simpa using (ht htv).hasFDerivAt.fst.hasDerivAt
    · apply const_endpoint (f := fun t => (X t).2) huv (OldFlow.ac_snd hX.ac)
      filter_upwards [hd] with t ht htv
      simpa using (ht htv).hasFDerivAt.snd.hasDerivAt
  rw [he]
  simpa [frozen] using le_mul_of_one_le_left (normE_nonneg (X u)) hR

theorem frozen_chords (hs : 0 < S) (V : Set Point) (w h : ℝ) {κ : ℝ} (hk : 0 ≤ κ) :
    Chords (atRest hs) V (fun _ => {0}) (frozen S).g w h κ := by
  intro q x _ y _ _ p z _
  simp [traceless,hk,iteratedFDeriv_zero,fderiv_zero]

theorem frozen_jets (z : Point) (δ : ℝ) {C ρ : ℝ}
    (hC : 0 ≤ C) (hρ : 0 ≤ ρ) (N : ℕ) : ScaledJets 0 z δ C ρ N := by
  intro r _ _
  rw [iteratedFDeriv_zero,Pi.zero_apply,norm_zero,mul_zero]
  positivity

variable {e α : ℝ} {φ : ℝ → ℝ} {m : ℕ}

theorem seed_values {w r : ℝ} (hφ : Bump e φ) (he : e ≤ 1/10) (hw : 0 < w)
    (hr : 2 ≤ r) (hs : w*r ≤ 1) :
    seed φ w r 0 = 1 ∧ seed φ w r (2,0) = 0 := by
  have hp : 3 < π := pi_gt_three
  constructor
  · apply central_seed hφ he hw hr hs
    simp only [central,mem_ofPred_eq,Prod.fst_zero,Prod.snd_zero,abs_zero]
    have hr' : 0 < r := by linarith
    constructor <;> positivity
  · have hh := patch_small hφ he hw hr hs
    have hz : ‖((2,0):Point)‖ = 2 := by norm_num [Prod.norm_def]
    exact (fold_cell hh (by rw [hz]; linarith : ‖((2,0):Point)‖ < π+1)).trans
      (hh _ (by rw [hz]; norm_num))

theorem eventually_atRest (ha : 1 < α) (hu : α < 2)
    (hφ : Bump e φ) (he : e ≤ 1/10) (hgev : Gevrey univ φ) (hm : 1 ≤ m) :
    ∀ᶠ b : ℝ in atTop, ∀ i : ℕ,
      let F := frozen (T b)
      let q := Q b (i+1)
      let D := exp (α/100 * √(L b i))
      let r := D*q^1000
      let f := seed φ (w b i) r
      let a := H b (i+1) * (F.δ (w b i) (T b))^α
      let K := moving F α (w b i) (D^(1-(α-1)/20)) a
      let u := atRest (T_pos b)
      let G := profile K u f ⌈q^m⌉₊
      let A := copies (Metric.closedBall 0 (w b i*r))
      f 0 = 1 ∧ f (2,0) = 0 ∧ bareEstimate K u a q m f A G ∧
      ∀ (t : Icc 0 (T b)) (x : Point), |x.1| ≤ 4*D → |x.2| ≤ 1/2 →
        F.pull (w b i) G t x = 1 := by
  filter_upwards [eventually_bare ha hu hφ he hgev hm,eventually_size ha hu]
    with b hbare hsize
  intro i F q D r f a K u G A
  obtain ⟨hq,hr,hs,hT⟩ := hsize i
  obtain ⟨h₀,h₁⟩ := seed_values hφ he (w_pos b i) hr hs
  have hq' : 1 ≤ q := by linarith only [hq]
  have hF : Family (fun _ : Icc 0 (T b) => (0 : Point → Point)) :=
    Family.constant (contDiff_const (c := (0:Point)))
  have hG : bareEstimate K u a q m f A G :=
    hbare i F le_rfl u hF (fun _ _ x => by simp) (fun _ _ => by norm_num [F,frozen])
      (frozen_growth (T₀ := T b) (one_le_pow₀ hq'))
      (frozen_chords (T_pos b) A (w b i) (exp (L b i^(1/3:ℝ))) (by positivity))
      (fun _ _ z _ => frozen_jets z _ (by positivity) (by positivity) _)
  have hD : 1 ≤ D := one_le_exp (by have := zero_lt_one.trans ha; positivity)
  have hroom : 16*D + 4*(0+0)*T b ≤ r/2 :=
    central_room hq hD (T_pos b).le hT (by positivity : 0 ≤ q^4) (by norm_num)
  exact ⟨h₀,h₁,hG,hG.central_plateau hφ he F le_rfl (w_pos b i) hr hs
    (fun _ _ _ _ => by norm_num [F,frozen])
    (le_refl 0) (le_refl 0) (by norm_num) hroom
    (fun _ _ => by simp [shear,omega,dot])
    (fun _ _ _ _ => by simp [Frame.residual])⟩

end GsqgSingular.BareTangent
