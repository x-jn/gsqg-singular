/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.WeightedStepSymmetry

@[expose] public section

/-!
# Complete signed-frequency response

Only positive frequencies require choosing a solution. The conjugate
extension is real on Fourier series, kills the constant mode exactly,
and preserves the trace at every vertical order.
-/

noncomputable section
namespace GsqgSingular.WeightedStep

open Set MeasureTheory Propagator Hyperplane Horizontal.VerticalJet

variable {α ε a d K k : ℝ} {φ : ℝ → ℝ} {M n : ℕ}

def SmoothTrace (w : StripProfile α ε φ) (K : ℝ) (n : ℕ) (z : Jet (domain ε) M) : Prop :=
  ∃ x : Jet (domain ε) n, w.embed n x = w.embed M z ∧ ‖x‖ ≤ K * ‖w.embed M z‖

theorem SmoothTrace.zero (w : StripProfile α ε φ) (K : ℝ) (n : ℕ) :
    SmoothTrace (M := M) w K n 0 := ⟨0,by simp,by simp⟩

theorem embed_bar_norm (w : StripProfile α ε φ) (z : Jet (domain ε) M) :
    ‖w.embed M (barJet z)‖ = ‖w.embed M z‖ := by
  simp only [w.embed_norm,GraphKernel.tau,value_bar,Complex.norm_conj]

theorem SmoothTrace.bar {w : StripProfile α ε φ} {z : Jet (domain ε) M}
    (h : SmoothTrace w K n z) : SmoothTrace w K n (barJet z) := by
  obtain ⟨x,hx,hb⟩ := h
  refine ⟨barJet x,?_,by rw [bar_norm,embed_bar_norm]; exact hb⟩
  apply Lp.ext
  filter_upwards [w.embed_ae (barJet x),w.embed_ae (barJet z),w.embed_ae x,w.embed_ae z]
    with y h₁ h₂ h₃ h₄
  rw [hx] at h₃
  rw [h₁,h₂,value_bar,value_bar,← h₃,← h₄]

abbrev PositiveFamily (ε : ℝ) (M : ℕ) (a : ℝ) :=
  ∀ k : ℝ, 0 < k → Course ε M a → Course ε M a

theorem barPath_zero : barPath (0 : Course ε M a) = 0 := by
  refine ContinuousMap.ext fun t => ?_
  change barMap (domain ε) M 0 = 0
  exact map_zero _

theorem extend_zero : extend (0 : Course ε M a) = 0 := by
  funext t
  by_cases ht : t ∈ Icc a 0
  · rw [extend_on _ ht]; rfl
  · simp [extend,ht]

variable (F : PositiveFamily ε M a)

def signed (k : ℝ) (N : Course ε M a) : Course ε M a :=
  if h : 0 < k then F k h N
  else if h' : k < 0 then barPath (F (-k) (neg_pos.mpr h') (barPath N)) else 0

theorem signed_pos (hk : 0 < k) (N : Course ε M a) :
    signed F k N = F k hk N := dite_eq_left hk

theorem signed_neg (hk : k < 0) (N : Course ε M a) :
    signed F k N = barPath (F (-k) (neg_pos.mpr hk) (barPath N)) := by
  rw [signed,dite_eq_right hk.not_gt,dite_eq_left hk]

@[simp] theorem signed_zero (N : Course ε M a) : signed F 0 N = 0 := by simp [signed]

theorem signed_conj (k : ℝ) (N : Course ε M a) :
    signed F (-k) (barPath N) = barPath (signed F k N) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [signed_pos F (neg_pos.mpr hk),signed_neg F hk,barPath_barPath]
  · subst k; rw [neg_zero,signed_zero,signed_zero,barPath_zero]
  · rw [signed_neg F (neg_neg_of_pos hk),barPath_barPath,signed_pos F hk]
    simp

theorem signed_sub (h : ∀ k hk N N', F k hk (N-N') = F k hk N - F k hk N')
    (k : ℝ) (N N' : Course ε M a) :
    signed F k (N-N') = signed F k N - signed F k N' := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [signed_neg F hk,signed_neg F hk,signed_neg F hk,barPath_sub,h,barPath_sub]
  · subst k; simp
  · rw [signed_pos F hk,signed_pos F hk,signed_pos F hk,h]

theorem signed_response {w : StripProfile α ε φ} {S : Schedule a 0 d}
    (h : ∀ k hk N, IsResponse w S k N (F k hk N)) (k : ℝ) (N : Course ε M a) :
    IsResponse w S k N (signed F k N) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [signed_neg F hk]
    simpa only [neg_neg,barPath_barPath] using (h _ (neg_pos.mpr hk) (barPath N)).neg
  · subst k; rw [signed_zero]; exact zero_response _ _ _
  · rw [signed_pos F hk]; exact h _ _ _

theorem signed_odd (h : ∀ k hk N, EvenPotential N → OddCoefficient (F k hk N))
    (k : ℝ) (N : Course ε M a) (hN : EvenPotential N) : OddCoefficient (signed F k N) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [signed_neg F hk]
    exact (h _ _ _ hN.bar).bar
  · subst k; rw [signed_zero]
    intro t y _
    simp [Horizontal.value,rep_zero]
  · rw [signed_pos F hk]; exact h _ _ _ hN

theorem signed_high (h : ∀ k hk N, 7/2 < k → extend (F k hk N) a = 0)
    (k : ℝ) (N : Course ε M a) (hc : 7/2 < |k|) : extend (signed F k N) a = 0 := by
  rcases lt_or_ge k 0 with hk|hk
  · rw [signed_neg F hk,extend_bar,Function.comp_apply]
    rw [abs_of_neg hk] at hc
    rw [h _ _ _ hc,map_zero]
  · rw [abs_of_nonneg hk] at hc
    rw [signed_pos F (lt_trans (by norm_num) hc)]
    exact h _ _ _ hc

theorem signed_trace {w : StripProfile α ε φ}
    (h : ∀ k hk N, SmoothTrace w K n (extend (F k hk N) a))
    (k : ℝ) (N : Course ε M a) :
    SmoothTrace w K n (extend (signed F k N) a) := by
  rcases lt_trichotomy k 0 with hk | hk | hk
  · rw [signed_neg F hk,extend_bar,Function.comp_apply,barMap_apply]
    exact (h _ _ _).bar
  · subst k; rw [signed_zero,extend_zero,Pi.zero_apply]
    exact SmoothTrace.zero _ _ _
  · rw [signed_pos F hk]; exact h _ _ _

end GsqgSingular.WeightedStep
