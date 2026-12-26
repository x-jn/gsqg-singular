/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.RieszJetChain
public import GsqgSingular.RieszScalarLift

@[expose] public section

/-!
# A uniform jet bound for the image forcing

Only the derivative of the regular image kernel is used. The graph function
is allowed to be an arbitrary weighted L² equivalence class.
-/

noncomputable section
open Set MeasureTheory Real Filter
open scoped Topology ContDiff
namespace GsqgSingular.Riesz
open Band (Bump Scales density scalarWave JetBound)
open Horizontal Horizontal.VerticalJet Hyperplane

variable {α δ L R ε t v : ℝ} {φ : ℝ → ℝ} {g : ℝ → ℂ}

theorem jet_domain_le (he : ε ≤ 1/10) (ht : t ∈ domain ε) : |t| ≤ 5/4 := by
  rcases ht with ht | ht <;> rw [abs_le] <;> constructor <;> linarith [ht.1,ht.2]

def imageJetCost (α : ℝ) (j : ℕ) := modeConstant α * 3^j * j.factorial

theorem localizedImage_jet (ha : 1 < α) (hu : α < 2) (hδ : 0 < δ) (hδ' : δ ≤ 1/5)
    (k : ℝ) (hv : |v| < 3) (j : ℕ) :
    ‖iteratedDeriv j (localizedImage α δ k) v‖ ≤ imageJetCost α j := by
  have hm (x : ℝ) (hx : |x| < 3) : |δ*x| < π := by
    rw [abs_mul,abs_of_pos hδ]
    linarith [mul_lt_mul_of_pos_left hx hδ,two_le_pi]
  have he (i : ℕ) (x : ℝ) (hx : |x| < 3) :
      iteratedDeriv i (localizedImage α δ k) x =
        ((iteratedDeriv i (modeError α δ k) x).re : ℂ) := by
    induction i generalizing x with
    | zero =>
      have h : imageMask x = 1 := imageMask.one_of_mem_closedBall (by
        rw [Metric.mem_closedBall,Real.dist_eq,sub_zero]
        exact hx.le)
      simp only [iteratedDeriv_zero,localizedImage,h,one_smul]
    | succ i ih =>
      rw [iteratedDeriv_succ]
      have hd : HasDerivAt (fun z => (iteratedDeriv i (modeError α δ k) z).re)
          (iteratedDeriv (i+1) (modeError α δ k) x).re x :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt x
          (modeError_hasDerivAt ha hu hδ k (hm _ hx) i)
      apply (hd.ofReal_comp.congr_of_eventuallyEq _).deriv
      filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hx)] with y hy
      exact ih _ hy
  rw [he j v hv,Complex.norm_real,Real.norm_eq_abs]
  have hc := modeConstant_pos ha hu
  exact (Complex.abs_re_le_norm _).trans ((modeError_bound_delta ha hu hδ k (hm _ hv) j).trans
    (mul_le_of_le_one_left (by positivity)
      (rpow_le_one hδ.le (by linarith) (by linarith [Nat.cast_nonneg (α:=ℝ) j]))))

theorem imagePotential_jet (ha : 1 < α) (hu : α < 2) (hL : 10*π < L)
    (hδ : 0 < δ) (hper : δ*L = 2*π) (hg : Integrable g)
    (hs : ∀ z, 5/4 ≤ |z| → g z = 0) (k : ℝ) (ht : |t| < 3/2) (j : ℕ) :
    ‖iteratedDeriv j (imagePotential α δ k g) t‖ ≤ (∫ z, ‖g z‖) * imageJetCost α j := by
  let K := localizedImage α δ k
  let F := fun (i : ℕ) (x z : ℝ) => g z * iteratedDeriv i K (x-z)
  have hδ' : δ ≤ 1/5 := (mul_le_mul_iff_of_pos_right (by linarith [pi_pos] : 0 < L)).mp
    (by linarith)
  have hd (i : ℕ) : ContDiff ℝ ∞ (iteratedDeriv i K) := by
    induction i with
    | zero =>
      rw [iteratedDeriv_zero]
      exact (localizedImage_smooth ha hu hL hδ hper k).2
    | succ i ih => rw [iteratedDeriv_succ]; exact (contDiff_infty_iff_deriv.mp ih).2
  have hb (i : ℕ) (x : ℝ) (hx : |x| < 3/2) (z : ℝ) :
      ‖F i x z‖ ≤ ‖g z‖ * imageJetCost α i := by
    unfold F
    rw [norm_mul]
    rcases lt_or_ge |z| (5/4) with hz|hz
    · exact mul_le_mul_of_nonneg_left (localizedImage_jet ha hu hδ hδ' k
        ((abs_sub _ _).trans_lt (by linarith)) _) (norm_nonneg _)
    simp only [hs z hz,norm_zero,zero_mul,le_refl]
  have hi (i : ℕ) (x : ℝ) (hx : |x| < 3/2) : Integrable (F i x) :=
    (hg.norm.mul_const (imageJetCost α i)).mono'
      (hg.aestronglyMeasurable.mul ((hd i).continuous.comp
        (continuous_const.sub continuous_id)).aestronglyMeasurable)
      (Eventually.of_forall (hb i x hx))
  have he (i : ℕ) (x : ℝ) (hx : |x| < 3/2) :
      iteratedDeriv i (imagePotential α δ k g) x = ∫ z, F i x z := by
    induction i generalizing x with
    | zero => simp only [iteratedDeriv_zero,imagePotential,F,K]
    | succ i ih =>
      have hN : {y : ℝ | |y| < 3/2} ∈ 𝓝 x :=
        continuous_abs.continuousAt.preimage_mem_nhds (gt_mem_nhds hx)
      have h : iteratedDeriv i (imagePotential α δ k g) =ᶠ[𝓝 x]
          fun y => ∫ z, F i y z := Eventually.mono hN ih
      rw [iteratedDeriv_succ,h.deriv_eq]
      refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
        (F:=F i) (F':=F (i+1)) hN
        (Eventually.mono hN fun y hy => (hi i y hy).aestronglyMeasurable)
        (hi i x hx) (hi (i+1) x hx).aestronglyMeasurable
        (Eventually.of_forall fun z y hy => hb (i+1) y hy z)
        (hg.norm.mul_const (imageJetCost α (i+1))) ?_).2.deriv
      filter_upwards with z y _
      have h₁ := ((hd i).differentiable (by simp) (y-z)).hasDerivAt.scomp y
        ((hasDerivAt_id' y).sub_const z)
      simp only [one_smul] at h₁
      rw [show F (i+1) y z = g z * deriv (iteratedDeriv i K) (y-z) by
        simp only [F,iteratedDeriv_succ]]
      exact h₁.const_mul (g z)
  rw [he j t ht,← integral_mul_const]
  exact norm_integral_le_of_norm_le (hg.norm.mul_const _) (Eventually.of_forall (hb j t ht))

theorem imagePotential_bound (s : Scales (α-1) R ε) (p : Bump ε φ) (m : ℕ) :
    ∃ C > 0, ∀ L, 10*π < L → ∀ δ > 0, δ*L = 2*π → ∀ k : ℝ,
      ∀ f : FullGraph (density φ),
      JetBound ε (imagePotential α δ k (scalarWave φ f)) m (C*‖f‖) := by
  have ha : 1 < α := by linarith [s.exponent.1]
  have hu : α < 2 := by linarith [s.exponent.2]
  have hm := modeConstant_pos ha hu
  have hp := p.probability
  obtain ⟨j,_,hj⟩ := Finset.exists_max_image (Finset.range (m+1)) (imageJetCost α)
    Finset.nonempty_range_add_one
  have hJ : 0 < imageJetCost α j := by unfold imageJetCost; positivity
  refine ⟨(m+1:ℝ)*2*imageJetCost α j,by positivity,?_⟩
  intro L hL δ hδ hper k f
  have hi := p.scalarWave_integrable s.thin (Lp.memLp f)
  have hs : ∀ z, 5/4 ≤ |z| → scalarWave φ f z = 0 := by
    rw [scalarWave_eq p]
    exact graphProduct_zero s.thin p _
  have hc := (imagePotential_smooth ha hu hL hδ hper hi k).1
  have hb := (p.scalarWave_mass s.thin (Lp.memLp f)).trans (Band.graph_mass f)
  have h := Band.jet_bound_of_derivatives s (hc.of_le (by simp) :
      ContDiff ℝ m (imagePotential α δ k (scalarWave φ f)))
    (fun _ => 2*‖f‖*imageJetCost α j) (fun i hmi z hz => by
      have h₁ := imagePotential_jet ha hu hL hδ hper hi hs k (t:=z)
        (by linarith [jet_domain_le s.thin hz]) i
      exact h₁.trans (mul_le_mul hb (hj i (Finset.mem_range.mpr (by omega)))
        (by unfold imageJetCost; positivity) (by positivity)))
  rw [Band.Smooth.jetSum_const (by positivity)] at h
  exact h.weaken (le_of_eq (by ring))

end GsqgSingular.Riesz
