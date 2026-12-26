/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStep

@[expose] public section

/-!
# Negative horizontal frequencies

Conjugation acts on every component of a compatible jet. Thus replacing
the frequency by its negative leaves all vertical supremum bounds
unchanged. No extension across a boundary of the bands is used.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set Propagator Horizontal Horizontal.VerticalJet
open scoped ComplexConjugate

variable {E : Set ℝ} [CompactSpace E] {M : ℕ} {a k : ℝ}

def barFun (u : C(E,ℂ)) : C(E,ℂ) := ⟨fun y => conj (u y),Complex.continuous_conj.comp u.continuous⟩

omit [CompactSpace E] in
theorem rep_barFun (u : C(E,ℂ)) :
    Compactness.rep (barFun u) = fun y => conj (Compactness.rep u y) := by
  funext y
  by_cases hy : y ∈ E
  · rw [Compactness.rep_of_mem _ hy,Compactness.rep_of_mem _ hy]; rfl
  · simp [Compactness.rep,hy]

def barJet (u : Jet E M) : Jet E M := ofPieces E M (fun i => barFun (coord E M i u)) (by
  intro i K hK hc hv y hy
  rw [rep_barFun,rep_barFun]
  exact Complex.conjCLE.toContinuousLinearMap.hasFDerivAt.comp_hasDerivWithinAt _
    (deriv_piece E M u i K hK hc hv y hy))

@[simp] theorem coord_barJet (u : Jet E M) (i : Fin (M+1)) (y : E) :
    coord E M i (barJet u) y = conj (coord E M i u y) := rfl

@[simp] theorem component_barJet (u : Jet E M) (j : ℕ) (y : E) :
    component E M j (barJet u) y = conj (component E M j u y) := by
  by_cases h : j ≤ M
  · rw [component_eq E M h,coord_barJet]
  · simp [component,show ¬ j < M+1 by omega]

@[simp] theorem barJet_barJet (u : Jet E M) : barJet (barJet u) = u := by
  refine VerticalJet.ext E M fun i => ContinuousMap.ext fun y => ?_
  simp

theorem barJet_sub (u v : Jet E M) : barJet (u-v) = barJet u - barJet v := by
  refine VerticalJet.ext E M fun i => ContinuousMap.ext fun y => ?_
  simp only [coord_barJet,map_sub,sub_apply]

theorem barJet_smul (z : ℂ) (u : Jet E M) : barJet (z • u) = conj z • barJet u := by
  refine VerticalJet.ext E M fun i => ContinuousMap.ext fun y => ?_
  simp only [coord_barJet,map_smul,smul_apply,smul_eq_mul,map_mul]

theorem bar_component_norm (u : Jet E M) (j : ℕ) :
    ‖component E M j (barJet u)‖ = ‖component E M j u‖ := by
  have h (v : Jet E M) : ‖component E M j (barJet v)‖ ≤ ‖component E M j v‖ := by
    refine (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun y => ?_
    rw [component_barJet,Complex.norm_conj]
    exact ContinuousMap.norm_coe_le_norm _ _
  exact le_antisymm (h u) (by simpa using h (barJet u))

theorem bar_norm (u : Jet E M) : ‖barJet u‖ = ‖u‖ := by
  rw [norm_eq_sum _ _ (barJet u),norm_eq_sum _ _ u]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa only [component_val] using bar_component_norm u i.val

def barMap (E : Set ℝ) [CompactSpace E] (M : ℕ) : Jet E M →L[ℝ] Jet E M :=
  LinearMap.mkContinuous
    (show Jet E M →ₗ[ℝ] Jet E M from
      { toFun := barJet
        map_add' := by
          intro u v
          refine VerticalJet.ext E M fun i => ContinuousMap.ext fun y => ?_
          simp only [coord_barJet,map_add,add_apply]
        map_smul' := by
          intro c u
          rw [RingHom.id_apply]
          refine VerticalJet.ext E M fun i => ContinuousMap.ext fun y => ?_
          have h (x : Jet E M) : coord E M i (c • x) = c • coord E M i x :=
            map_smul ((coord E M i).restrictScalars ℝ) c x
          simp only [coord_barJet,h,smul_apply,
            Complex.real_smul,map_mul,Complex.conj_ofReal] })
    1 (fun u => (bar_norm u).le.trans_eq (one_mul _).symm)

@[simp] theorem barMap_apply (u : Jet E M) : barMap E M u = barJet u := rfl

def barPath (X : C(Icc a 0,Jet E M)) : C(Icc a 0,Jet E M) :=
  ⟨fun t => barJet (X t),(barMap E M).continuous.comp X.continuous⟩

@[simp] theorem barPath_apply (X : C(Icc a 0,Jet E M)) (r : Icc a 0) :
    barPath X r = barJet (X r) := rfl

@[simp] theorem barPath_barPath (X : C(Icc a 0,Jet E M)) : barPath (barPath X) = X := by
  exact ContinuousMap.ext fun t => barJet_barJet (X t)

theorem barPath_sub (X Y : C(Icc a 0,Jet E M)) : barPath (X-Y) = barPath X - barPath Y :=
  ContinuousMap.ext fun t => barJet_sub (X t) (Y t)

theorem jets_neg (ρ : ℝ → ℝ) (w : ℕ → ℝ → ℝ) (k : ℝ) (X : C(Icc a 0,Jet E M)) :
    graphJets ρ w (-k) (barPath X) = graphJets ρ w k X := by
  ext j
  simp only [graphJets,pathSup,abs_neg,barPath_apply,bar_component_norm]

variable {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {ι : Jet E M →L[ℝ] H}

theorem energy_neg (hι : ∀ u, ‖ι (barJet u)‖ = ‖ι u‖)
    (ρ v : ℝ → ℝ) (k : ℝ) (X : C(Icc a 0,Jet E M)) :
    graphEnergy ι ρ v (-k) (barPath X) = graphEnergy ι ρ v k X := by
  simp only [graphEnergy,pathSup,abs_neg,barPath_apply,hι]

theorem linear_neg {ρ v : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    {L P S C D b i : ℝ} {A : ℕ → ℝ} {X : C(Icc a 0,Jet E M)}
    (hι : ∀ u, ‖ι (barJet u)‖ = ‖ι u‖)
    (h : LinearEstimates M L P S C D k b i
      (graphEnergy ι ρ v k X) A (graphJets ρ w k X)) :
    LinearEstimates M L P S C D (-k) b i
      (graphEnergy ι ρ v (-k) (barPath X)) A (graphJets ρ w (-k) (barPath X)) := by
  rw [energy_neg hι,jets_neg]
  refine ⟨h.source,h.output,?_,h.jet⟩
  simpa only [linearCost,abs_neg] using h.energy

theorem first_linear_neg {ρ v : ℝ → ℝ} {w : ℕ → ℝ → ℝ}
    {L P S C : ℝ} {X N : C(Icc a 0,Jet E M)}
    (hι : ∀ u, ‖ι (barJet u)‖ = ‖ι u‖)
    (h : LinearEstimates M L P S C 0 k
      (L^78 * graphEnergy ι ρ v k (barPath N)) 0
      (graphEnergy ι ρ v k X)
      (fun j => L^78 * graphJets ρ w k (barPath N) j)
      (graphJets ρ w k X)) :
    LinearEstimates M L P S C 0 (-k)
      (L^78 * graphEnergy ι ρ v (-k) N) 0
      (graphEnergy ι ρ v (-k) (barPath X))
      (fun j => L^78 * graphJets ρ w (-k) N j)
      (graphJets ρ w (-k) (barPath X)) := by
  have hE := energy_neg hι ρ v k (barPath N)
  have hJ := jets_neg ρ w k (barPath N)
  rw [barPath_barPath] at hE hJ
  rw [hE,hJ]
  exact linear_neg hι h

end GsqgSingular.WeightedStep
