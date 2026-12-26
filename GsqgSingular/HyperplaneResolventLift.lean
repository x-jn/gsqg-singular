module

public import GsqgSingular.HyperplaneEquation
public import GsqgSingular.HyperplaneShift

@[expose] public section

/-! # Passing a resolvent estimate to the two-strip graph

The inverse is taken separately in the two real quadratures. The factor
√2 from the measure of the two strips cancels on the two sides.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set Filter
open Band (Scales Profile)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def ShiftBound (A : E →L[ℝ] E) (ζ C : ℝ) : Prop :=
  ∀ g : E, ∃ f : E, ζ • f - A f = g ∧ ‖f‖ ≤ C * ‖g‖ ∧ ∀ w, ζ • w - A w = g → w = f

variable {ζ C : ℝ} {A : E →L[ℝ] E}

theorem ShiftBound.neg (h : ShiftBound A ζ C) : ShiftBound (-A) (-ζ) C := by
  intro g
  obtain ⟨f,hf,hb,hu⟩ := h (-g)
  have he (x : E) : (-ζ) • x - (-A) x = -(ζ • x - A x) := by
    change (-ζ) • x - -A x = _
    rw [neg_smul]
    abel
  rw [norm_neg] at hb
  refine ⟨f,by rw [he,hf,neg_neg],hb,?_⟩
  intro w hw
  rw [he,neg_eq_iff_eq_neg] at hw
  exact hu w hw

theorem ShiftBound.transport {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (h : ShiftBound A ζ C) (e : E ≃L[ℝ] V) {d : ℝ} (hd : 0 < d)
    (he : ∀ x, ‖e x‖ = d * ‖x‖) (B : V →L[ℝ] V) (hc : ∀ x, B (e x) = e (A x)) :
    ShiftBound B ζ C := by
  intro y
  obtain ⟨g,rfl⟩ := e.surjective y
  obtain ⟨f,hf,hb,hu⟩ := h g
  have hm (x : E) : ζ • e x - B (e x) = e (ζ • x - A x) := by
    rw [hc,map_sub,map_smul]
  refine ⟨e f,by rw [hm,hf],?_,?_⟩
  · rw [he,he,mul_left_comm C]
    exact mul_le_mul_of_nonneg_left hb hd.le
  · intro w hw
    obtain ⟨u,rfl⟩ := e.surjective w
    rw [hm] at hw
    exact congrArg e (hu _ (e.injective hw))

omit [NormedSpace ℝ E] [NormedAddCommGroup E] in
private theorem pair_ext {x y : Pair E} (h₁ : x.fst = y.fst) (h₂ : x.snd = y.snd) : x = y :=
  congrArg (WithLp.toLp 2) (show x.ofLp = y.ofLp from Prod.ext h₁ h₂)

section Inner

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] {D : V →L[ℝ] V}

theorem ShiftBound.doubled (h : ShiftBound D ζ C) (hC : 0 ≤ C) :
    ShiftBound (block D D) ζ C := by
  intro g
  obtain ⟨x,hx,hx',h₁⟩ := h g.fst
  obtain ⟨y,hy,hy',h₂⟩ := h g.snd
  let f : Pair V := WithLp.toLp 2 (x,y)
  refine ⟨f,pair_ext hx hy,?_,?_⟩
  · apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2 f,mul_pow,WithLp.prod_norm_sq_eq_of_L2 g,
      mul_add,← mul_pow,← mul_pow]
    exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hx' 2)
      (pow_le_pow_left₀ (norm_nonneg _) hy' 2)
  · intro w hw
    exact pair_ext (h₁ w.fst (congrArg WithLp.fst hw)) (h₂ w.snd (congrArg WithLp.snd hw))

end Inner

variable {ν : Measure ℝ} [IsProbabilityMeasure ν] {q R ε k : ℝ}

theorem ShiftBound.graph (s : Scales q R ε) (p : Profile ε ν)
    (h : ShiftBound (atFrequency s p k 0) ζ C) (hC : 0 ≤ C) :
    ShiftBound (graphOperator s p k 0) ζ C :=
  (h.doubled hC).transport (graphEquiv s p) (by positivity : 0 < Real.sqrt 2)
    (graphEquiv_norm s p) _ (graphOperator_apply s p k 0)

theorem graphOperator_neg (s : Scales q R ε) (p : Profile ε ν) (k B : ℝ) :
    graphOperator s p (-k) B = -graphOperator s p k B := by
  apply ContinuousLinearMap.ext
  intro f
  apply Lp.ext
  filter_upwards [graphOperator_ae s p (-k) B f,graphOperator_ae s p k B f,
    Lp.coeFn_neg (graphOperator s p k B f)] with z hn hp he
  change _ = (-graphOperator s p k B f) z
  rw [he,Pi.neg_apply,hn.2,hp.2,graphAction_neg_frequency]

theorem graph_shift_ae (s : Scales q R ε) (p : Profile ε ν) (k ζ : ℝ) (f : FullGraph ν) :
    ResolventEquation ν q k ζ (ζ • f - graphOperator s p k 0 f : FullGraph ν) f := by
  filter_upwards [graphOperator_ae s p k 0 f,Lp.coeFn_sub (ζ • f) (graphOperator s p k 0 f),
    Lp.coeFn_smul ζ f] with z hz he hf
  refine ⟨hz.1,?_⟩
  rw [he,Pi.sub_apply,hf,Pi.smul_apply,Complex.real_smul,hz.2]

theorem graph_shift_iff (s : Scales q R ε) (p : Profile ε ν) (k ζ : ℝ) (g f : FullGraph ν) :
    ResolventEquation ν q k ζ g f ↔ ζ • f - graphOperator s p k 0 f = g := by
  constructor
  · intro h
    apply Lp.ext
    filter_upwards [h,graph_shift_ae s p k ζ f] with z hz he
    exact he.2.symm.trans hz.2
  · intro h
    rw [← h]
    exact graph_shift_ae s p k ζ f

end GsqgSingular.Hyperplane
