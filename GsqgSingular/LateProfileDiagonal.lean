/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.LateGraphTerminal

@[expose] public section

/-!
# The full potential at an active time

This is a bound for the primitive potential, before horizontal
differentiation. Only the current frequency and shear occur.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 850000
open Set
namespace GsqgSingular.LateProfile.Lattice.Instant
open Horizontal Horizontal.VerticalJet Horizontal.Capped LateGraph
open Propagator (StripProfile signedProfile)
open Moving.Stretch (data ordinary local_one A_minus)

variable {P : Moving} {α e Q M L E : ℝ} {m b c : ℕ} {φ : ℝ → ℝ}
  (w : StripProfile α e φ) (hm : 0 < m)
  (hp : GraphKernel.ProfileJet e m (signedProfile φ) Q)

def operatorPrice (M : ℝ) :=
  ordinary (data w hm hp).full M + (2^(m+1)-1) * ‖w.heightJet m‖

theorem operatorPrice_nonneg (hM : 0 ≤ M) : 0 ≤ operatorPrice w hm hp M :=
  add_nonneg (Moving.Stretch.ordinary_nonneg _ hM)
    (mul_nonneg (sub_nonneg.mpr (one_le_pow₀ (by norm_num))) (norm_nonneg _))

theorem operator (S : Moving.Stretch P) (B : C(P.Time,ℝ)) (s : P.Time)
    (hM : 1 ≤ M) (h₁ : S.lam s ≤ M) (h₂ : 1 ≤ M*S.lam s) (hB : |B s| ≤ 1)
    (k : ℝ) (v : C(P.Time,Jet (domain e) m)) :
    A 1 k ((S.full w hm hp B).atMode k v s) ≤
      operatorPrice w hm hp M * A 1 k (v s) := by
  have hb : ‖Moving.shear w m B s‖ ≤ ‖w.heightJet m‖ := by
    change ‖(B s:ℂ) • w.heightJet m‖ ≤ _
    rw [norm_smul,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_of_le_one_left (norm_nonneg _) hB
  have hprod := A_prod zero_le_one 0 k (Moving.shear w m B s) (v s)
  rw [zero_add,A_zero_freq] at hprod
  rw [Moving.Stretch.full,S.operator_at,operatorPrice,add_mul]
  exact (A_minus _ _ _).trans (add_le_add
    (S.local_one _ k v s hM h₁ h₂)
    (hprod.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (sub_nonneg.mpr (one_le_pow₀ (by norm_num))))
      (A_nonneg zero_le_one ..))))

theorem terminal (I : Range) (A₀ : Motion L E) (hf : A₀.f ∈ Icc I.lo I.hi)
    (b c : ℕ) (s : (A₀.clock α b c).Time) (hs : s.val ∈ (A₀.clock α b c).J) :
    (A₀.stretch α b c).lam s ≤ I.ceiling ∧
      ∀ k (v : C((A₀.clock α b c).Time,Jet (domain e) m)),
      A 1 k ((A₀.full w hm hp b c).atMode k v s) ≤
        operatorPrice w hm hp I.ceiling * A 1 k (v s) := by
  obtain ⟨h₁,h₂⟩ := A₀.terminal_point (α := α) b c s hs
  have hd := Motion.distance_small L
  have hc : A₀.lam s ≤ I.ceiling := le_trans (b := I.hi+1)
    (by linarith only [hf.2,(abs_le.mp h₁).2,hd]) I.ceiling_upper
  exact ⟨hc,operator w hm hp (A₀.stretch α b c) A₀.shearPath s I.one_le_ceiling
    hc (I.ceiling_lower (hf.1.trans (A₀.lower s))) (h₂.trans hd)⟩

end GsqgSingular.LateProfile.Lattice.Instant
