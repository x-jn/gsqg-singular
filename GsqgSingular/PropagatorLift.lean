module

public import GsqgSingular.PropagatorEmbedding

@[expose] public section

/-! # Identifying the two nonautonomous solutions

For integrable graph sources lift the initial or terminal value problem
to Cᵐ. Embedding its strong solution gives the unique energy trajectory
for the same data on the same interval, with the full kernel equation.
-/

noncomputable section
namespace GsqgSingular.Propagator.StripProfile

open Set MeasureTheory Filter Horizontal Horizontal.VerticalJet
open Band (Scales both density graphRow graphAction)
open Hyperplane (FullGraph Schedule graphOperator graphOperator_ae)

variable {ε α R a b d k s : ℝ} {φ : ℝ → ℝ} {M : ℕ} (w : StripProfile α ε φ)

theorem generator_ae (k B : ℝ) (u : Jet (domain ε) M) :
    ∀ᵐ y ∂both (density φ), Integrable (graphRow (α-1) k (value 0 u) y) (both (density φ)) ∧
      value 0 (w.generatorCLM M k B u) y =
        graphAction (density φ) (α-1) k B (value 0 u) y := by
  filter_upwards [w.ae_domain] with y hy
  have hv (z : Jet (domain ε) M) : value 0 z y = coord _ M 0 z ⟨y,hy⟩ := by
    rw [value,Compactness.rep_of_mem _ hy,component_eq _ _ (Nat.zero_le M)]
    rfl
  rw [hv (w.generatorCLM M k B u),w.generatorCLM_apply]
  have hi := (GraphKernel.signed_row_integrable w.bump w.thin (abs_nonneg k)
    (α := α) (f := value 0 u) (y := y)).mp (by
      exact w.row_integrable |k| u hy)
  have he := (GraphKernel.generator_action w.bump w.thin (abs_nonneg k) hi B).2
  rcases le_total 0 k with hk | hk
  · rw [abs_of_nonneg hk] at hi he
    exact ⟨hi,he⟩
  · rw [abs_of_nonpos hk,Hyperplane.graphRow_neg_frequency] at hi
    rw [abs_of_nonpos hk,Hyperplane.graphAction_neg_frequency] at he
    have hneg : GraphKernel.generator α φ (-k) (value 0 u) y =
        -GraphKernel.generator α φ k (value 0 u) y := by
      simp only [GraphKernel.generator,GraphKernel.frozen,GraphKernel.blockIntegral,
        GraphKernel.blockDensity,abs_neg,Complex.ofReal_neg,mul_neg,neg_mul]
    rw [hneg,Complex.ofReal_neg,mul_neg,neg_mul,neg_mul] at he
    refine ⟨hi,?_⟩
    replace he := congrArg Neg.neg he
    rw [neg_neg] at he
    rw [← he]
    ring

variable [IsProbabilityMeasure (density φ)] (σ : Scales (α-1) R ε)

/-- Intertwining holds as equality in L². A representative of the
Hilbert-space solution may differ from the continuous graph on a null set. -/
theorem embed_generator (k B : ℝ) (u : Jet (domain ε) M) :
    w.embed M (w.generatorCLM M k B u) =
      graphOperator σ w.bump.profile k B (w.embed M u) := by
  apply Lp.ext
  filter_upwards [w.embed_ae (w.generatorCLM M k B u),w.embed_ae u,w.generator_ae k B u,
    graphOperator_ae σ w.bump.profile k B (w.embed M u)] with y hv hu he hg
  have hr : graphRow (α-1) k (w.embed M u) y =ᵐ[both (density φ)]
      graphRow (α-1) k (value 0 u) y := by
    filter_upwards [w.embed_ae u] with t ht
    rw [graphRow,graphRow,ht]
  rw [hv,he.2,hg.2,graphAction,graphAction,hu,integral_congr_ae hr]

variable (S : Schedule a b d) {N X : ℝ → Jet (domain ε) M} {x : Jet (domain ε) M}

def jetField (M : ℕ) (k r : ℝ) := w.graphMatrix M (S.lam r*k,S.shear r)

omit [IsProbabilityMeasure (density φ)] in
theorem jetField_continuousOn (M : ℕ) (k : ℝ) :
    ContinuousOn (w.jetField S M k) (Icc a b) :=
  (w.continuous_graphMatrix M).comp_continuousOn
    ((S.cont_lam.mul continuousOn_const).prodMk S.cont_shear)

def jetForcing (k : ℝ) (N : ℝ → Jet (domain ε) M) (r : ℝ) :=
  (Complex.I * ((S.lam r*k:ℝ):ℂ)) • N r

omit [IsProbabilityMeasure (density φ)] in
theorem jetForcing_integrable (hab : a ≤ b) (k : ℝ) (hN : IntervalIntegrable N volume a b) :
    IntervalIntegrable (jetForcing S k N) volume a b := by
  refine hN.continuousOn_smul ?_
  rw [uIcc_of_le hab]
  exact continuousOn_const.mul
    (Complex.continuous_ofReal.comp_continuousOn (S.cont_lam.mul continuousOn_const))

include σ in
theorem jet_solution (hX : Solves (w.jetField S M k) (jetForcing S k N) a b s x X) :
    S.GraphSolution (α-1) k (fun r => w.embed M (N r)) s
      (w.embed M x) (fun r => w.embed M (X r)) := by
  apply (S.graphSolution_iff σ w.bump.profile k).mpr
  have hc (r : ℝ) (_hr : r ∈ Icc a b) (z : Jet (domain ε) M) :
      w.embed M (w.jetField S M k r z) = S.graphField σ w.bump.profile k r (w.embed M z) :=
    w.embed_generator σ (S.lam r*k) (S.shear r) z
  have he := intertwine (A := w.jetField S M k) (B := S.graphField σ w.bump.profile k)
    ((w.embed M).restrictScalars ℝ) hc hX
  have hs : (fun r => (w.embed M).restrictScalars ℝ (jetForcing S k N r)) =
      S.graphForcing k (fun r => w.embed M (N r)) := by
    funext r
    exact map_smul (w.embed M) _ _
  rw [hs] at he
  exact he

include σ in
/-- On every closed interval the Banach solution agrees with every
energy representative at each time. The data time may be interior. -/
theorem jet_ivp (hk : 0 ≤ k) (hN : IntervalIntegrable N volume a b)
    (hs : s ∈ Icc a b) (x : Jet (domain ε) M) :
    ∃ X, Solves (w.jetField S M k) (jetForcing S k N) a b s x X ∧
      S.GraphSolution (α-1) k (fun r => w.embed M (N r)) s
        (w.embed M x) (fun r => w.embed M (X r)) ∧
      ∀ f, S.GraphSolution (α-1) k (fun r => w.embed M (N r)) s (w.embed M x) f →
        EqOn (fun r => w.embed M (X r)) f (Icc a b) := by
  have hF := jetForcing_integrable S (hs.1.trans hs.2) k hN
  obtain ⟨X,hX,_⟩ := strong_exists_unique (w.jetField_continuousOn S M k) hF hs x
  have he := w.jet_solution σ S hX
  refine ⟨X,hX,he,?_⟩
  have hi : IntervalIntegrable (fun r => w.embed M (N r)) volume a b :=
    ⟨(w.embed M).integrable_comp hN.1,(w.embed M).integrable_comp hN.2⟩
  obtain ⟨Y,_,hu⟩ := S.graph_ivp σ w.bump.profile hk hi hs (w.embed M x)
  exact fun f hf => (hu _ he).symm.trans (hu _ hf)

end GsqgSingular.Propagator.StripProfile
