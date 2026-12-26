module

public import GsqgSingular.HyperplaneTrace
public import GsqgSingular.HyperplaneComplex

@[expose] public section

/-!
# Selection at the switching time in the two real quadratures

Both constraints apply at the same prescribed time, possibly before
the final time. The minimization is over all solutions on the entire
interval. Its uniqueness uses the continuation after the constraint.
-/

noncomputable section
namespace GsqgSingular.Hyperplane

open MeasureTheory Set GsqgSingular.Propagator
open Band (Scales Profile)

variable {E : Type*} [NormedAddCommGroup E]

theorem pair_le_sum (x : Pair E) : ‖x‖ ≤ ‖x.fst‖ + ‖x.snd‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [WithLp.prod_norm_sq_eq_of_L2]
  linarith only [mul_nonneg (norm_nonneg x.fst) (norm_nonneg x.snd)]

theorem pair_minimum {x y : Pair E}
    (h₁ : ‖x.fst‖ ≤ ‖y.fst‖ ∧ (‖y.fst‖ ≤ ‖x.fst‖ → y.fst = x.fst))
    (h₂ : ‖x.snd‖ ≤ ‖y.snd‖ ∧ (‖y.snd‖ ≤ ‖x.snd‖ → y.snd = x.snd)) :
    ‖x‖ ≤ ‖y‖ ∧ (‖y‖ ≤ ‖x‖ → y = x) := by
  have hp := pow_le_pow_left₀ (norm_nonneg _) h₁.1 2
  have hq := pow_le_pow_left₀ (norm_nonneg _) h₂.1 2
  constructor
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2]
    exact add_le_add hp hq
  intro hxy
  have h := pow_le_pow_left₀ (norm_nonneg _) hxy 2
  rw [WithLp.prod_norm_sq_eq_of_L2,WithLp.prod_norm_sq_eq_of_L2] at h
  have he := h₁.2 ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [h,hq]))
  have hf := h₂.2 ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by linarith only [h,hp]))
  change WithLp.toLp 2 (y.fst,y.snd) = WithLp.toLp 2 (x.fst,x.snd)
  rw [he,hf]

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]
variable {q R ε a e t δ L μ l k η r₀ : ℝ}
variable {w : Schedule a t δ} {P : Graph ν →L[ℝ] Graph ν} {Y : Graph ν}

namespace Window

variable (v : Window ν q R L μ l k η r₀ e w P Y)
variable (s : Scales q R ε) (p : Profile ε ν)

theorem path_terminal {G : ℝ → Graph ν} (hG : IntervalIntegrable G volume a t) :
    bracket (pairRotation _) Y (v.path s p hG v.ending) = 0 := by
  let S := w.evolution s p v.freq.1.le
  have hu := v.ending_mem
  have hi := hG.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hu))
  change bracket S.J Y (S.pathTo hG v.ending Y 0 v.ending) = 0
  rw [S.pathTo_selected hG hu Y 0 hi (right_mem_Icc.mpr hu.1)]
  exact (S.restrict le_rfl hu.2).selected_terminal hu.1 v.choice.nonzero 0 hi

theorem path_minimum {G X : ℝ → Graph ν} (hG : IntervalIntegrable G volume a t)
    (hX : (w.evolution s p v.freq.1.le).Orbit G X)
    (ht : bracket (pairRotation _) Y (X v.ending) = 0) :
    ‖v.path s p hG a‖ ≤ ‖X a‖ ∧ (‖X a‖ ≤ ‖v.path s p hG a‖ → X a = v.path s p hG a) := by
  let S := w.evolution s p v.freq.1.le
  have hu := v.ending_mem
  have hi := hG.mono_set (uIcc_subset_uIcc_left (Icc_subset_uIcc hu))
  have hx := hX.restrict le_rfl hu.2 hu.1
  have he : v.path s p hG a = (S.restrict le_rfl hu.2).initial Y 0 G :=
    (S.pathTo_selected hG hu Y 0 hi (left_mem_Icc.mpr hu.1)).trans
      ((S.restrict le_rfl hu.2).selected_initial hu.1 Y 0 hi)
  rw [he]
  exact ⟨Evolution.initial_minimum hu.1 v.choice.nonzero hx ht,
    Evolution.initial_unique hu.1 v.choice.nonzero hx ht⟩

variable {F : ℝ → Pair (Graph ν)} (hF : IntervalIntegrable F volume a t)

def pathDouble : ℝ → Pair (Graph ν) :=
  solveInt (w.evolution s p v.freq.1.le).contDouble hF a (WithLp.toLp 2
    (v.path s p (integrable_map_time copy₁ hF) a,v.path s p (integrable_map_time copy₂ hF) a))

theorem pathDouble_parts {r : ℝ} (hr : r ∈ Icc a t) :
    (v.pathDouble s p hF r).fst = v.path s p (integrable_map_time copy₁ hF) r ∧
    (v.pathDouble s p hF r).snd = v.path s p (integrable_map_time copy₂ hF) r := by
  let S := w.evolution s p v.freq.1.le
  have ha := left_mem_Icc.mpr (v.join.1.trans v.join.2)
  have hg₁ := integrable_map_time copy₁ hF
  have hg₂ := integrable_map_time copy₂ hF
  have hx := v.orbit s p hg₁
  have hy := v.orbit s p hg₂
  obtain ⟨h₁,h₂⟩ := Evolution.components (S := S) (solveInt_solves S.contDouble hF ha
    (WithLp.toLp 2 (v.path s p hg₁ a,v.path s p hg₂ a)))
  exact ⟨solves_unique S.contA hg₁ ha h₁ (Y := v.path s p hg₁) ⟨hx.1,rfl,hx.2⟩ hr,
    solves_unique S.contA hg₂ ha h₂ (Y := v.path s p hg₂) ⟨hy.1,rfl,hy.2⟩ hr⟩

theorem pathDouble_solves :
    Propagator.Solves (w.evolution s p v.freq.1.le).doubled F a t a
      (v.pathDouble s p hF a) (v.pathDouble s p hF) := by
  let S := w.evolution s p v.freq.1.le
  have ha := left_mem_Icc.mpr (v.join.1.trans v.join.2)
  have hx := solveInt_solves S.contDouble hF ha (WithLp.toLp 2
    (v.path s p (integrable_map_time copy₁ hF) a,v.path s p (integrable_map_time copy₂ hF) a))
  exact ⟨hx.1,rfl,hx.2.2⟩

theorem pathDouble_terminal :
    complexTrace (pairRotation _) Y (v.pathDouble s p hF v.ending) = 0 := by
  obtain ⟨h₁,h₂⟩ := v.pathDouble_parts s p hF v.ending_mem
  rw [complexTrace_eq,h₁,h₂,Complex.zero_im,neg_zero,Complex.zero_re]
  exact ⟨v.path_terminal s p _,v.path_terminal s p _⟩

theorem pathDouble_minimum {X : ℝ → Pair (Graph ν)}
    (hX : Propagator.Solves (w.evolution s p v.freq.1.le).doubled F a t a (X a) X)
    (ht : complexTrace (pairRotation _) Y (X v.ending) = 0) :
    ‖v.pathDouble s p hF a‖ ≤ ‖X a‖ ∧
      (‖X a‖ ≤ ‖v.pathDouble s p hF a‖ → EqOn X (v.pathDouble s p hF) (Icc a t)) := by
  let S := w.evolution s p v.freq.1.le
  have ha := left_mem_Icc.mpr (v.join.1.trans v.join.2)
  obtain ⟨h₁,h₂⟩ := Evolution.components hX
  obtain ⟨hg₁,hg₂⟩ := v.pathDouble_parts s p hF ha
  rw [complexTrace_eq,Complex.zero_im,neg_zero,Complex.zero_re] at ht
  have hmin : ‖v.pathDouble s p hF a‖ ≤ ‖X a‖ ∧
      (‖X a‖ ≤ ‖v.pathDouble s p hF a‖ → X a = v.pathDouble s p hF a) := by
    apply pair_minimum
    · rw [hg₁]
      exact v.path_minimum s p _ (X := fun r => (X r).fst) ⟨h₁.1,h₁.2.2⟩ ht.1
    · rw [hg₂]
      exact v.path_minimum s p _ (X := fun r => (X r).snd) ⟨h₂.1,h₂.2.2⟩ ht.2
  refine ⟨hmin.1,?_⟩
  intro h
  rw [hmin.2 h] at hX
  exact solves_unique S.contDouble hF ha hX (v.pathDouble_solves s p hF)

end Window
end GsqgSingular.Hyperplane
