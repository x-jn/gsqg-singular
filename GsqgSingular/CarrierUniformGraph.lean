/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierUniformMass
public import GsqgSingular.CarrierDerivative

@[expose] public section

/-!
# Taylor approximation of the uncut potential on the detuning interval

The approximation order q of the potential is arbitrary, independently
of the fixed degree p of the displacement. The error is measured in
physical graph coordinates, including the two edges of each component.
-/

noncomputable section
namespace GsqgSingular.Carrier
open Finset Filter Horizontal.VerticalJet PacketBudget

variable {α ε R ρ B L Ω c κ μ r y : ℝ} {φ : ℝ → ℝ} {h : Band.Bump ε φ}
    {p q : ℕ} {D : coefficientData} {C₂ C₁ CQ : ℕ → ℕ → ℝ}
    {f : ℝ → ℂ} {Z F : Coeff}

def taylorError (α ε κ : ℝ) (φ : ℝ → ℝ) (p : ℕ) (Z : Coeff)
    (q : ℕ) (r : ℝ) (z : Point) :=
  nonlinearChange α ε κ φ p Z z.1 z.2 r -
    displacement q (form α ε κ φ p Z) r z

theorem error_hasSum (x : ℝ)
    (hs : HasSum (correction α ε κ φ p Z r x y)
      ((potentialChange α κ φ p Z r x y : ℂ) - polynomial p (line α ε κ φ Z) r x y))
    (q : ℕ) :
    HasSum (fun n => (correction α ε κ φ p Z r x y (n+(q+1))).re)
      (taylorError α ε κ φ p Z q r (x,y)) := by
  have h0 : correction α ε κ φ p Z r x y 0 = 0 := by
    simp [correction,synth,form_low (by decide : 0 < 2)]
  have hr : range (q+1) = insert 0 (Icc 1 q) := by
    ext i
    rw [mem_range,mem_insert,mem_Icc]
    omega
  have hh := (hasSum_nat_add_iff' (q+1)).mpr hs
  rw [hr,sum_insert (by simp),h0,zero_add] at hh
  simpa only [taylorError,nonlinearChange,displacement,polynomial,correction,Complex.reCLM_apply,
    Complex.sub_re,Complex.ofReal_re] using Complex.reCLM.hasSum hh

theorem error_velocity (H : Region α ε κ φ) (x : ℝ)
    (hF : ∀ j k, Regular ε (form α ε κ φ p Z j k))
    (hs : ∀ t, HasSum (correction α ε κ φ p Z r t y)
      ((potentialChange α κ φ p Z r t y : ℂ) - polynomial p (line α ε κ φ Z) r t y))
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hM : Summable (remainderMass q ε ρ B r 1 0 (form α ε κ φ p Z))) :
    let g := fun t => taylorError α ε κ φ p Z q r (t,y)
    DifferentiableAt ℝ g x ∧ |deriv g x| ≤
      ∑' i, remainderMass q ε ρ B r 1 0 (form α ε κ φ p Z) i := by
  intro g
  let V := form α ε κ φ p Z
  let A := remainderMass q ε ρ B r 1 0 V
  let U := fun (n : ℕ) t => ((r:ℂ)^(n+(q+1)) * synth (dx V) (n+(q+1)) t y).re
  let G := fun (n : ℕ) t => (correction α ε κ φ p Z r t y (n+(q+1))).re
  have hd (n : ℕ) (t : ℝ) : HasDerivAt (G n) (U n t) t :=
    Complex.reCLM.hasFDerivAt.comp_hasDerivAt _
      ((synth_hasDerivAt V (n+(q+1)) t y).const_mul _)
  have hV (j k) : 0 ≤ size ε 0 (V j k) := (hF j k).size_nonneg H.small H.upper
  have hU (n : ℕ) (t : ℝ) : ‖U n t‖ ≤ A n := by
    unfold U
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_of_nonneg hr]
    exact (mul_le_mul_of_nonneg_left (synth_dx_bound H.small H.upper hF t y _)
      (pow_nonneg hr _)).trans (min_mass hρ hr hB hV 1 _)
  have hu : Summable (fun n => ‖U n x‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun n => hU n x) hM
  have hG (t : ℝ) : HasSum (fun n => G n t) (g t) := error_hasSum t (hs t) q
  have he : g = fun t => ∑' n, G n t := funext fun t => (hG t).tsum_eq.symm
  have hx : HasDerivAt g (∑' n, U n x) x := by
    rw [he]
    exact hasDerivAt_tsum hM hd hU (hG x).summable x
  refine ⟨hx.differentiableAt,?_⟩
  rw [hx.deriv,←Real.norm_eq_abs]
  exact (norm_tsum_le_tsum_norm hu).trans (hu.tsum_le_tsum (fun n => hU n x) hM)


open scoped ContDiff in
theorem error_smooth (H : Region α ε κ φ)
    (hF : ∀ j k, Regular ε (form α ε κ φ p Z j k))
    (hs : ∀ x, ∀ y ∈ domain ε, HasSum (correction α ε κ φ p Z r x y)
      ((potentialChange α κ φ p Z r x y : ℂ) - polynomial p (line α ε κ φ Z) r x y))
    (hr : 0 ≤ r) (hρ : 0 ≤ ρ) (hB : 1 ≤ B)
    (hM : ∀ a m, Summable (remainderMass q ε ρ B r a m (form α ε κ φ p Z))) :
    ContDiffOn ℝ ∞ (taylorError α ε κ φ p Z q r) (Set.univ ×ˢ domain ε) := by
  rw [contDiffOn_infty]
  intro m
  have he := vertical_tsum H.small H.upper hρ hr hB hF (m := m) (p := q) (fun a => hM a m)
  refine (Complex.reCLM.contDiff.comp_contDiffOn he).congr ?_
  intro z hz
  have hc := hs z.1 z.2 hz.2
  have ht := (hasSum_nat_add_iff' (q+1)).mpr hc
  have hv := error_hasSum z.1 hc q
  exact hv.unique (Complex.reCLM.hasSum ht.summable.hasSum)


open scoped ContDiff in
theorem graph_detuning (hD : ∀ b, ∀ a ∈ pairs p, 0 ≤ D b a)
    (hB : 1 ≤ B) (hρ : 0 ≤ ρ) :
    ∃ C : ℝ, ∀ᶠ L : ℝ in atTop, ∀ κ f Z,
      WaveAt α ε R ρ B L Ω c φ h p D C₂ C₁ CQ κ f Z →
      ∀ r ∈ Set.Icc (0:ℝ) (L^(-40:ℝ)), ∀ q ≥ 1,
        let g := taylorError α ε κ φ p Z q r
        ContDiffOn ℝ ∞ g (Set.univ ×ˢ domain ε) ∧
        ∀ x, ∀ y ∈ domain ε, DifferentiableAt ℝ (fun t => g (t,y)) x ∧
          |deriv (fun t => g (t,y)) x| ≤ C * r^2 * (r/L^(-40:ℝ))^(q-1) := by
  obtain ⟨A,hA⟩ := masses (R₀ := R) (Ω := Ω) (c := c) (h := h)
    (C₂ := C₂) (C₁ := C₁) (CQ := CQ) hD (zero_le_one.trans hB) hρ
  refine ⟨A 1 0,?_⟩
  filter_upwards [hA,PacketBudget.threshold (2 * waveRadius p 1 Ω D)]
    with L hA' hL κ f Z w r hr q hq
  intro g
  have hM := hA' κ f Z w
  obtain ⟨H,_,hκ,_,_,_,hf,_,hR,s,hc,_⟩ := w
  have hμ := Real.rpow_pos_of_pos (zero_lt_one.trans_le hL.1) (-40:ℝ)
  have hu : L^(-40:ℝ) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL.1 (by norm_num)
  have ha : |r| ≤ L^(-40:ℝ) := (abs_of_nonneg hr.1).trans_le hr.2
  have hs (x : ℝ) {y : ℝ} (hy : y ∈ domain ε) :=
    actual_closed H hκ hμ hu s.regular (s.mean H hR) (s.real H hR hf) hD hc hL.2 ha x hy
  refine ⟨error_smooth H (s.potential H) (fun x _ hy => hs x hy) hr.1 hρ hB
    (fun a m => (hM a m q hq r hr).1),?_⟩
  intro x y hy
  obtain ⟨hd,hb⟩ := error_velocity H x (s.potential H) (fun t => hs t hy)
    hr.1 hρ hB (hM 1 0 q hq r hr).1
  exact ⟨hd,hb.trans (hM 1 0 q hq r hr).2⟩

end GsqgSingular.Carrier
