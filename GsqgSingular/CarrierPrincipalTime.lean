/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.CarrierPrincipal

@[expose] public section

/-!
# Time derivative of the principal primitive

The derivative is obtained on the closed moving interval. Both endpoints
are included. The zero mode stays zero, including at the initial time.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
namespace GsqgSingular.Carrier.Principal
open Set Horizontal Horizontal.VerticalJet Horizontal.Capped
open Propagator WeightedStep LateGraph
open scoped ComplexConjugate ENNReal

variable {m : ℕ} {α ε : ℝ} {φ : ℝ → ℝ}

section rate
variable {T : Type*} [TopologicalSpace T] [CompactSpace T]
    (w : StripProfile α ε φ) (l B : C(T,ℝ)) (U : C(T, Jet (domain ε) m))

def rate : C(T, Jet (domain ε) m) :=
  ⟨fun t => w.graphMatrix m (l t, B t) (U t),
    ((w.continuous_graphMatrix m).comp
      (l.continuous.prodMk B.continuous)).clm_apply U.continuous⟩

omit [CompactSpace T] in
theorem rate_apply (t : T) :
    rate w l B U t = w.generatorCLM m (l t) (B t) (U t) := rfl

omit [CompactSpace T] in
theorem rate_comp {S : Type*} [TopologicalSpace S] (c : C(S,T)) :
    (rate w l B U).comp c = rate w (l.comp c) (B.comp c) (U.comp c) := rfl


theorem rate_continuous {A : Type*} [TopologicalSpace A]
    {l B : A → C(T, ℝ)} {X : A → C(T, Jet (domain ε) m)}
    (hl : Continuous l) (hB : Continuous B) (hX : Continuous X) :
    Continuous (fun a => rate w (l a) (B a) (X a)) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  have h₁ : Continuous (fun p : A × T => l p.1 p.2) :=
    (hl.comp continuous_fst).eval continuous_snd
  have h₂ : Continuous (fun p : A × T => B p.1 p.2) :=
    (hB.comp continuous_fst).eval continuous_snd
  have h₃ : Continuous (fun p : A × T => X p.1 p.2) :=
    (hX.comp continuous_fst).eval continuous_snd
  exact ((w.continuous_graphMatrix m).comp (h₁.prodMk h₂)).clm_apply h₃

end rate

section time

variable (h₀ : 0 < ε) (hε : ε ≤ 1/10) (G : Grid) (K : ℝ≥0∞) (P : Moving)
    {U V : C(P.Time, Jet (domain ε) m)}

theorem time_zero :
    P.TimeDeriv (0 : C(P.Time, Jet (domain ε) m)) 0 := by
  intro t ht
  rw [extend_on _ ht]
  exact (hasDerivWithinAt_const t (Icc P.a 0) (0:Jet (domain ε) m)).congr_of_mem
    (fun r hr => extend_on _ hr) ht

theorem time_smul (c : ℂ) (h : P.TimeDeriv U V) :
    P.TimeDeriv (c • U) (c • V) := by
  intro t ht
  rw [P.extend_smul _ _ ht]
  exact ((h t ht).const_smul c).congr_of_mem (fun _ hs => P.extend_smul _ _ hs) ht


theorem time_dual (h : P.TimeDeriv U V) :
    P.TimeDeriv (dual h₀ hε U) (dual h₀ hε V) := by
  intro t ht
  change HasDerivWithinAt (extend (barPath U)) (extend (barPath V) t) (Icc P.a 0) t
  rw [extend_bar, extend_bar]
  exact (barMap (domain ε) m).hasFDerivAt.comp_hasDerivWithinAt t (h t ht)

theorem ell_time (h : P.TimeDeriv U V) (j : ℤ) :
    P.TimeDeriv (coeff (ell G K P.W h₀ hε U) j)
      (coeff (ell G K P.W h₀ hε V) j) := by
  by_cases hp : j = (G.N:ℤ)
  · subst j
    rwa [coeff_positive, coeff_positive]
  by_cases hn : j = -(G.N:ℤ)
  · subst j
    rw [coeff_negative, coeff_negative]
    exact time_dual h₀ hε P h
  rw [coeff_else h₀ hε G _ _ U hp hn, coeff_else h₀ hε G _ _ V hp hn]
  exact time_zero P

theorem primitive_time (h : P.TimeDeriv U V) (j : ℤ) :
    P.TimeDeriv (coeff (primitive G K P.W h₀ hε U) j)
      (coeff (primitive G K P.W h₀ hε V) j) :=
  ell_time h₀ hε G K P (time_smul P _ h) j


theorem curve_rate (w : StripProfile α ε φ) {δ : ℝ}
    (S : Hyperplane.Schedule P.a 0 δ) (l B : C(P.Time, ℝ))
    (hl : ∀ t : P.Time, l t = S.lam t) (hB : ∀ t : P.Time, B t = S.shear t)
    {Y : ℝ → Jet (domain ε) m}
    (hY : Propagator.Solves (w.jetField S m 1) 0 P.a 0 P.a (Y P.a) Y) :
    P.TimeDeriv (curve hY.continuousOn)
      (rate w l B (curve hY.continuousOn)) := by
  have hA := w.jetField_continuousOn S m 1
  have hF : ContinuousOn (0 : ℝ → Jet (domain ε) m) (Icc P.a 0) := continuousOn_const
  have hs := left_mem_Icc.mpr P.interval
  have he := solves_unique hA (hF.intervalIntegrable_of_Icc P.interval) hs hY
    (solve_solves hA hF hs _)
  intro t ht
  rw [extend_on _ ht]
  have hd := solve_deriv hA hF hs (Y P.a) t ht
  rw [← he ht, Pi.zero_apply, add_zero, StripProfile.jetField, mul_one] at hd
  rw [rate_apply, hl, hB, curve_apply]
  have hc : EqOn (extend (curve hY.continuousOn)) Y (Icc P.a 0) :=
    fun _ hr => extend_on _ hr
  exact hd.congr_of_mem (hc.trans he) ht

theorem value_time (h : P.TimeDeriv U V) (t : P.Time) (y : domain ε) :
    HasDerivWithinAt (fun s => value 0 (extend U s) y)
      (value 0 (V t) y) (Icc P.a 0) t.val := by
  have hd := (coordCLM (domain ε) m 0 y).restrictScalars ℝ |>.hasFDerivAt.comp_hasDerivWithinAt
    t.val (h t t.property)
  rw [extend_on _ t.property] at hd
  simp only [value_inside _ y.property]
  exact hd

theorem reflected_rate (ha : P.a < 0) (h : P.TimeDeriv U V)
    (hr : ∀ t : P.Time, ∀ y ∈ domain ε, value 0 (U t) (-y) = -conj (value 0 (U t) y)) :
    ∀ t : P.Time, ∀ y ∈ domain ε, value 0 (V t) (-y) = -conj (value 0 (V t) y) := by
  intro t y hy
  have hd := value_time P h t ⟨-y,neg_mem_domain.mpr hy⟩
  have hd' : HasDerivWithinAt (fun s => value 0 (extend U s) (-y))
      (-conj (value 0 (V t) y)) (Icc P.a 0) t.val := by
    refine (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _
      (value_time P h t ⟨y,hy⟩)).neg.congr_of_mem ?_ t.property
    intro s hs
    change value 0 (extend U s) (-y) = -conj (value 0 (extend U s) y)
    rw [extend_on _ hs]
    exact hr _ _ hy
  exact (hd.derivWithin (uniqueDiffOn_Icc ha _ t.property)).symm.trans
    (hd'.derivWithin (uniqueDiffOn_Icc ha _ t.property))

end time
end GsqgSingular.Carrier.Principal
