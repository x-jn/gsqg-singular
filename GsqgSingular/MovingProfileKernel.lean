/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.OldFieldPlaneWave
public import GsqgSingular.EarlyKernel
public import GsqgSingular.CausalObservedClose

@[expose] public section

/-!
# The centre of a moving profile

Near any point on the central band the genuine compact-square velocity
is a difference of two smooth exterior convolutions. The proof works
for bounded measurable profiles, including nonperiodic profiles.
-/

noncomputable section
open Set Filter MeasureTheory
open scoped ContDiff Topology
namespace GsqgSingular.MovingProfile

open PV MovingFrame OldField EarlyKernel
open PV.Convolution (action component correction correction_smooth correction_integrable
  correction_derivative_mass exteriorVelocity exterior_smooth exterior_fderiv
  exterior_incompressible)

variable {α d A B : ℝ} {f g : Field} {x : Point}

def Core (f : Field) : Prop := ∀ z : Point, |z.2| ≤ 3/4 → f z = f 0

def K (α d : ℝ) (i : Bool) : Field :=
  localK α i - correction α 1 d identityMap i

def V (α d : ℝ) (f : Field) : Point → Point :=
  safe α f - exteriorVelocity α d identityMap f

def jac (α d : ℝ) (f : Field) (x : Point) : Mat :=
  fderiv ℝ (Kd α d f) x

def center (α d : ℝ) (f : Field) := jac α d f 0

theorem K_eq (α d : ℝ) (i : Bool) (z : Point) :
    K α d i z = kdComp α d i z - kdComp α small i z := by
  simp only [K, localK, correction, Pi.sub_apply, kdComp, outer, identityMap]
  ring

theorem K_smooth (α : ℝ) (hd : 0 < d) (i : Bool) : ContDiff ℝ ∞ (K α d i) :=
  (correction_smooth α 1 small_pos identity_radius i).sub
    (correction_smooth α 1 hd identity_radius i)

theorem K_zero (α : ℝ) (hd : small ≤ d) (i : Bool) {z : Point} (hz : d < ‖z‖) :
    K α d i z = 0 := by
  have h (r : ℝ) (h₀ : 0 < r) (h₁ : r ≤ d) : kdComp α r i z = 0 := by
    by_contra hne
    exact hz.not_ge ((kdComp_support α h₀ i z hne).trans h₁)
  rw [K_eq, h d (small_pos.trans_le hd) le_rfl, h small small_pos hd, sub_zero]

theorem DK_zero (α : ℝ) (hd : small ≤ d) (i : Bool) {z : Point} (hz : d < ‖z‖) :
    fderiv ℝ (K α d i) z = 0 := by
  have he : K α d i =ᶠ[𝓝 z] (fun _ => 0) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hz)] with y hy
    exact K_zero α hd i hy
  rw [he.fderiv_eq]
  simp

theorem K_int (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (i : Bool) :
    Integrable (K α d i) ∧ (∫ z, K α d i z) = 0 := by
  obtain ⟨hs, hzs⟩ := correction_integrable ha hu zero_lt_one small_pos identity_radius i
  obtain ⟨ht, hzt⟩ := correction_integrable ha hu zero_lt_one hd identity_radius i
  exact ⟨hs.sub ht, (integral_sub hs ht).trans (by rw [hzs, hzt, sub_zero])⟩

theorem DK_eq (α : ℝ) (hd : 0 < d) (i : Bool) (z : Point) :
    fderiv ℝ (K α d i) z = fderiv ℝ (localK α i) z -
      fderiv ℝ (correction α 1 d identityMap i) z :=
  fderiv_sub ((correction_smooth α 1 small_pos identity_radius i).differentiable (by simp) z)
    ((correction_smooth α 1 hd identity_radius i).differentiable (by simp) z)

theorem corr_int (ha : 1 < α) (hd : 0 < d) (i : Bool) :
    Integrable (fderiv ℝ (correction α 1 d identityMap i)) := by
  obtain ⟨_,_,h⟩ := correction_derivative_mass ha 1
  have hc := correction_smooth α 1 hd identity_radius i
  refine (h d hd _ identity_radius i).1.mono
    (hc.continuous_fderiv (by simp)).aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [norm_iteratedFDeriv_one]

theorem DK_int (ha : 1 < α) (hd : 0 < d) (i : Bool) :
    Integrable (fderiv ℝ (K α d i)) := by
  have he : fderiv ℝ (K α d i) = fderiv ℝ (localK α i) -
      fderiv ℝ (correction α 1 d identityMap i) := funext (DK_eq α hd i)
  rw [he]
  exact (corr_int ha small_pos i).sub (corr_int ha hd i)

theorem V_smooth (ha : 1 < α) (hd : 0 < d) (hf : Uniform A f) :
    ContDiff ℝ ∞ (V α d f) :=
  (hf.smooth ha).sub (exterior_smooth ha hd identity_radius hf.measurable hf.bound)

theorem V_component (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : Uniform A f)
    (i : Bool) (x : Point) :
    component i (V α d f x) = ∫ z, K α d i z * f (x-z) := by
  have hi (r : ℝ) (hr : 0 < r) :
      Integrable (fun z => correction α 1 r identityMap i z * f (x-z)) :=
    (correction_integrable ha hu zero_lt_one hr identity_radius i).1.mul_bdd (c := A)
      (hf.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
      (Eventually.of_forall fun _ => hf.bound _)
  simp only [K, localK, Pi.sub_apply, sub_mul, integral_sub (hi _ small_pos) (hi _ hd)]
  cases i <;> rfl

theorem core_eq (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : Uniform A f)
    (hc : Core f) (hx : |x.2| ≤ 7/10) : Kd α d f x = V α d f x := by
  have hh (i : Bool) : component i (Kd α d f x) = component i (V α d f x) := by
    obtain ⟨hi,hz⟩ := K_int ha hu hd i
    have hj : Integrable (fun z => K α d i z * f (x-z)) :=
      hi.mul_bdd (c := A) (hf.measurable.comp (measurable_const.sub measurable_id)).aestronglyMeasurable
        (Eventually.of_forall fun _ => hf.bound _)
    rw [V_component ha hu hd hf,Kd_component,action]
    have he (z : Point) : kdComp α d i z * (f (x-z) - f x) =
        K α d i z * f (x-z) - K α d i z * f x := by
      rw [← mul_sub,K_eq]
      by_cases ht : kdComp α small i z = 0
      · rw [ht, sub_zero]
      have h₁ := (norm_snd_le z).trans (kdComp_support α small_pos i z ht)
      have h₂ : |(x-z).2| ≤ 3/4 := by
        rw [Prod.snd_sub]
        exact (abs_sub _ _).trans (by linarith only [hx,show |z.2| ≤ 1/32 from h₁])
      rw [hc _ h₂, hc x (by linarith), sub_self, mul_zero, mul_zero]
    simp_rw [he,integral_sub hj (hi.mul_const (f x)),integral_mul_const,hz,zero_mul,sub_zero]
  exact Prod.ext (hh false) (hh true)

theorem core_near (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : Uniform A f)
    (hc : Core f) (hx : |x.2| ≤ 13/20) :
    Kd α d f =ᶠ[𝓝 x] V α d f := by
  have ht : |x.2| < 7/10 := by linarith
  have h : Continuous fun z : Point => |z.2| := continuous_snd.abs
  filter_upwards [h.continuousAt.eventually (gt_mem_nhds ht)] with y hy
  exact core_eq ha hu hd hf hc (le_of_lt hy)

theorem jac_eq (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : Uniform A f)
    (hc : Core f) (hx : |x.2| ≤ 13/20) :
    jac α d f x = fderiv ℝ (safe α f) x -
      fderiv ℝ (exteriorVelocity α d identityMap f) x := by
  rw [jac,(core_near ha hu hd hf hc hx).fderiv_eq,V]
  exact fderiv_sub ((hf.smooth ha).differentiable (by simp) x)
    ((exterior_smooth ha hd identity_radius hf.measurable hf.bound).differentiable (by simp) x)

theorem ext_trace (ha : 1 < α) (hd : 0 < d) (hf : Uniform A f) (x : Point) :
    traceless (fderiv ℝ (exteriorVelocity α d identityMap f) x) := by
  have hd' := ((exterior_smooth ha hd identity_radius hf.measurable hf.bound).differentiable
    (by simp) x).hasFDerivAt
  have hz := congrFun (exterior_incompressible ha hd identity_radius hf.measurable hf.bound) x
  unfold FourierDeriv.divergence at hz
  rw [hd'.fst.fderiv,hd'.snd.fderiv] at hz
  exact hz

theorem jac_trace (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : Uniform A f)
    (hc : Core f) (hx : |x.2| ≤ 13/20) : traceless (jac α d f x) := by
  rw [jac_eq ha hu hd hf hc hx]
  have h₁ := ext_trace ha small_pos hf x
  have h₂ := ext_trace ha hd hf x
  simp only [safe,traceless,mat_sub_apply,Prod.fst_sub,Prod.snd_sub] at *
  linarith only [h₁,h₂]

theorem center_trace (ha : 1 < α) (hu : α < 2) (hd : 0 < d) (hf : Uniform A f)
    (hc : Core f) : traceless (center α d f) :=
  jac_trace ha hu hd hf hc (by norm_num)

theorem later {b : ℝ} {i : ℕ} (α : ℝ) (hf : ContDiff ℝ 1 f)
    (hb : ∀ z, f z ∈ Icc 0 1) (hz : ∀ z : Point, |z.2| ≤ 3/4 → f z = 1)
    (hA : ∀ z, ‖fderiv ℝ f z‖ ≤ A) :
    Causal.Observed.LaterProfile α b A i (center α (Causal.Observed.cutoff α b i) f) f := by
  refine ⟨hf,hb,fun z h => hz z ?_,hA,rfl⟩
  exact ((norm_snd_le z).trans (norm_le_radius _)).trans (h.trans (by norm_num))

end GsqgSingular.MovingProfile
end
