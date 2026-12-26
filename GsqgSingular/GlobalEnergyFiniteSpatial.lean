/- Jianuo Xu, CC BY 4.0. -/
module

public import GsqgSingular.GlobalEnergyMollifier
public import GsqgSingular.GlobalEnergyApproxCut

@[expose] public section

/-!
# Finite-regularity spatial stability in the physical equation

At a single time, mollify the error e rather than the true scalar q.
The comparison scalar becomes q minus this mollification. This keeps
the true transport field unchanged, preserves its divergence and
allows the exterior margin to be tested on the original support.
-/

noncomputable section
open MeasureTheory Set Filter
open scoped Real ContDiff Topology
namespace GsqgSingular.GlobalEnergy.FiniteSpatial
open FourierDeriv

variable {α a D H B δ : ℝ} {q G χ r p s : Field} {X : VectorField}

def transport (V : VectorField) (f : Field) : Field :=
  fun x => fderiv ℝ f x (V x)

def component (i : Bool) (V : VectorField) : Field := fun x => proj i (V x)

theorem transport_components (V : VectorField) (f : Field) :
    transport V f = component false V * step 1 false f + component true V * step 1 true f := by
  funext x
  unfold transport
  rw [EnergyUnique.gradient_components]
  simp only [Pi.add_apply, Pi.mul_apply, step_apply, axis, one_mul]
  rfl

theorem approx_transport {Y : ℕ → VectorField} {V : VectorField} {F : ℕ → Field} {f : Field}
    (hV : ∀ i, Approx 6 (fun l => component i (Y l)) (component i V))
    (hf : Approx 7 F f) :
    Approx 6 (fun l => transport (Y l) (F l)) (transport V f) := by
  simp_rw [transport_components]
  exact ((hV false).mul (hf.step_approx false)).add ((hV true).mul (hf.step_approx true))

theorem approx_active (hu : α < 2) (ha : ContDiff ℝ ∞ X) (hp : Periodic X)
    (hq : SmoothPeriodic q) (a : ℝ) (i : Bool) :
    Approx 6 (fun _ => component i (active α a X q)) (component i (active α a X q)) := by
  have h : SmoothPeriodic (component i X) :=
    ⟨(proj i).contDiff.comp ha, fun x k => congrArg (proj i) (hp x k)⟩
  have hU : SmoothPeriodic (component i (Synthesis.velocity α q)) :=
    ⟨(proj i).contDiff.comp (Synthesis.velocity_smooth hu.le hq),
      fun x k => congrArg (proj i) (Synthesis.velocity_periodic α q x k)⟩
  apply Approx.const
  have he : component i (active α a X q) =
      component i X + a • component i (Synthesis.velocity α q) := by
    funext x
    simp only [component, active, Pi.add_apply, Pi.smul_apply, map_add, map_smul]
  rw [he]
  exact add_reg h (smul_reg hU a)

theorem component_model (i : Bool) :
    component i (Cut.modelVelocity α a X χ q G) =
      component i (active α a X q) - a • Cut.law α 1 χ i q + a • Cut.law α 1 χ i G := by
  funext x
  have he (f : Field) : proj i (Cut.compact α χ f x) = Cut.law α 1 χ i f x := by
    cases i <;> simp [Cut.compact, proj, physical, applied]
  simp only [component, Cut.modelVelocity, active, Pi.add_apply, Pi.sub_apply,
    Pi.smul_apply, map_add, map_sub, map_smul, he, smul_sub]
  abel

def response (α a : ℝ) (X : VectorField) (χ q G r : Field) : Field :=
  (-1 : ℝ) • transport (active α a X q) q -
    (r - transport (Cut.modelVelocity α a X χ q G) G)

theorem response_eq
    (htr : ∀ x, p x + fderiv ℝ q x (active α a X q x) = 0)
    (hres : ∀ x, s x + fderiv ℝ G x (Cut.modelVelocity α a X χ q G x) = r x) :
    response α a X χ q G r = p - s := by
  funext x
  simp only [response, transport, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  linarith only [htr x, hres x]

theorem approx_response {Y R : ℕ → Field}
    (hα : 1 < α) (hu : α < 2) (hχ : Cut.Valid D χ)
    (hc : ContDiff ℝ ∞ X) (hp : Periodic X) (hq : SmoothPeriodic q)
    (hG : Approx 7 Y G) (hr : Approx 6 R r) (a : ℝ) :
    Approx 6 (fun l => response α a X χ q (Y l) (R l)) (response α a X χ q G r) := by
  have hV := approx_active hu hc hp hq a
  have hq' := Approx.const hq 7
  have hm (i : Bool) :
      Approx 6 (fun l => component i (Cut.modelVelocity α a X χ q (Y l)))
        (component i (Cut.modelVelocity α a X χ q G)) := by
    simp_rw [component_model]
    exact ((hV i).sub ((Cut.approx_law hα hu hχ hq' i).smul a)).add
      ((Cut.approx_law hα hu hχ hG i).smul a)
  exact ((approx_transport hV hq').smul (-1)).sub (hr.sub (approx_transport hm hG))


def flux (δ : ℝ) (f g : Field) : ℝ :=
  (∑ w ∈ indices 6, pair (jet δ w f) (jet δ w g)) / δ ^ 2

def majorant (δ ν C H B : ℝ) (e r : Field) : ℝ :=
  growth ν C H (16 * size δ e) B * energy δ e + size δ r * size δ e

theorem smooth_spatial
    (hα : 1 < α) (hu : α < 2) (ha : 0 ≤ a) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hχ : Cut.Valid D χ)
    (hc : ContDiff ℝ ∞ X) (hp : Periodic X) (hd : divergence X = 0)
    (hq : SmoothPeriodic q) (hG : SmoothPeriodic G) (hr : SmoothPeriodic r)
    (hm : ∀ i, Margin δ (exterior δ X i) (q-G) H) (hb : SupBound δ 7 G B) :
    flux δ (q-G) (response α a X χ q G r) ≤
      majorant δ (factor α a δ) (Cut.constant α D) H B (q-G) r := by
  let p := (-1 : ℝ) • transport (active α a X q) q
  let s := r - transport (Cut.modelVelocity α a X χ q G) G
  have htr (x : Point) : p x + fderiv ℝ q x (active α a X q x) = 0 := by
    simp [p, transport]
  have hres (x : Point) : s x +
      fderiv ℝ G x (model α a δ X (Cut.law α δ χ) q G x) = r x := by
    rw [Cut.model_identity hα hu hδ hχ hq hG]
    simp [s, transport]
  have heq := error_equation hδ hu.le hq hG htr hres
  have hD' : opConstant α ≤ Cut.constant α D := le_max_left _ _
  have hC := zero_le_two.trans ((opConstant_ge hα).trans hD')
  have hν := mul_nonneg ha (Real.rpow_nonneg hδ.le (-α))
  have he := sub_reg hq hG
  have hR := (approx_response hα hu hχ hc hp hq (Approx.const hG 7) (Approx.const hr 6) a).uniform.1 0
  exact spatial_le hδ hν hC hH (mul_nonneg (by norm_num) (size_nonneg _ _)) hB
    (fun i => (scaled_operator hα hu hδ i).mono hD') (Cut.operator hα hu hδ hχ)
    he hG hR hr (exterior_reg hc hp δ) hm (embedding he hδ h₁) hb
    (by rw [physical_velocity hδ hu.le hq hG]; exact active_divergence hu.le hq hc hd a) heq

theorem flux_limit {F G : ℕ → Field} {f g : Field}
    (hf : Approx 6 F f) (hg : Approx 6 G g) (δ : ℝ) :
    Tendsto (fun l => flux δ (F l) (G l)) atTop (𝓝 (flux δ f g)) := by
  unfold flux
  exact (tendsto_finsetSum _ fun _ hw => hf.pairing hg δ (indices_length hw)).div_const _

theorem majorant_limit {E R : ℕ → Field} {e r : Field}
    (he : Approx 6 E e) (hr : Approx 6 R r) (δ ν C H B : ℝ) :
    Tendsto (fun l => majorant δ ν C H B (E l) (R l)) atTop
      (𝓝 (majorant δ ν C H B e r)) := by
  have hf : Continuous (fun x => growth ν C H (16*x) B) := by unfold growth; fun_prop
  exact (((hf.tendsto _).comp (he.size_limit δ)).mul (he.energy_limit δ)).add
    ((hr.size_limit δ).mul (he.size_limit δ))


/-- The C⁷/C⁶ estimate with the actual cutoff velocity. The only
positive-order bounds on X are imposed on the support of q-G. -/
theorem spatial
    (hα : 1 < α) (hu : α < 2) (ha : 0 ≤ a) (hδ : 0 < δ) (h₁ : δ ≤ 1)
    (hH : 0 ≤ H) (hB : 0 ≤ B) (hχ : Cut.Valid D χ)
    (hc : ContDiff ℝ ∞ X) (hp : Periodic X) (hd : divergence X = 0)
    (hq : SmoothPeriodic q) (hG : FinReg 7 G) (hr : FinReg 6 r)
    (hm : ∀ i, Margin δ (exterior δ X i) (q-G) H) (hb : SupBound δ 7 G B) :
    flux δ (q-G) (response α a X χ q G r) ≤
      majorant δ (factor α a δ) (Cut.constant α D) H B (q-G) r := by
  let E := Mollifier.mollify (q-G)
  let Y := fun l => q - E l
  let R := Mollifier.mollify r
  have he : Approx 7 E (q-G) := Mollifier.approx ((FinReg.of_smooth hq 7).sub hG)
  have hy : Approx 7 Y G := by
    have h := (Approx.const hq 7).sub he
    rw [sub_sub_cancel] at h
    exact h
  have hR : Approx 6 R r := Mollifier.approx hr
  have hy' := (Approx.const hq 7).sub hy
  have ht := approx_response hα hu hχ hc hp hq hy hR a
  have h₀ := flux_limit (hy'.mono (by decide)) ht δ
  let ν := factor α a δ
  let C := Cut.constant α D
  have hs (ε : ℝ) (hε : 0 < ε) :
      flux δ (q-G) (response α a X χ q G r) ≤ majorant δ ν C (H+ε) (B+ε) (q-G) r := by
    refine le_of_tendsto_of_tendsto h₀ (majorant_limit (hy'.mono (by decide)) hR
      δ ν C (H+ε) (B+ε)) ?_
    have hm' : ∀ᶠ l in atTop, ∀ i, Margin δ (exterior δ X i) (E l) (H+ε) :=
      eventually_all.mpr fun i => Mollifier.margin (exterior_reg hc hp _ i) (hm i) hε
    filter_upwards [hm', hy.bounded hb hε] with l hl hl'
    refine smooth_spatial hα hu ha hδ h₁ (add_nonneg hH hε.le) (add_nonneg hB hε.le)
      hχ hc hp hd hq (hy.uniform.1 l) (hR.uniform.1 l) ?_ hl'
    rw [show q - Y l = E l from sub_sub_cancel _ _]
    exact hl
  have hh : Continuous (fun ε => majorant δ ν C (H+ε) (B+ε) (q-G) r) := by
    unfold majorant growth
    fun_prop
  have hz := ge_of_tendsto ((hh.continuousAt (x := 0)).continuousWithinAt
    (s := Ioi 0)) (Eventually.mono self_mem_nhdsWithin fun ε hε => hs ε hε)
  simpa only [add_zero] using hz

end GsqgSingular.GlobalEnergy.FiniteSpatial
