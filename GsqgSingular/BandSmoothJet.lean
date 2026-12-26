/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothDefs

@[expose] public section

/-!
# From uniform vertical derivatives to jets

All inequalities use the sum of the suprema of the vertical derivatives.
An equality of representatives on the two intervals suffices.
-/

noncomputable section
open Set MeasureTheory Filter
open scoped ContDiff
namespace GsqgSingular.Band
open Horizontal Horizontal.VerticalJet

variable {ε q R C D : ℝ} {m : ℕ} {f g : ℝ → ℂ}

theorem jet_value (v : Jet (domain ε) m) {z : ℝ} (hz : z ∈ domain ε) :
    value 0 v z = coord (domain ε) m 0 v ⟨z,hz⟩ := by
  rw [value,Compactness.rep_of_mem _ hz,component_eq _ _ (Nat.zero_le _)]
  rfl

theorem JetBound.nonneg (h : JetBound ε f m C) : 0 ≤ C := by
  obtain ⟨v,hv,_⟩ := h
  exact (norm_nonneg v).trans hv

theorem JetBound.bound (h : JetBound ε f m C) (z : ℝ) (hz : z ∈ domain ε) :
    ‖f z‖ ≤ C := by
  obtain ⟨v,hv,he⟩ := h
  rw [← he hz]
  exact (value_le _ _ _).trans ((norm_component_le _ _ _ _).trans hv)

theorem JetBound.weaken (h : JetBound ε f m C) (hCD : C ≤ D) : JetBound ε f m D := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv.trans hCD,he⟩

theorem JetBound.congr (h : JetBound ε f m C) (hfg : EqOn f g (domain ε)) :
    JetBound ε g m C := by
  obtain ⟨v,hv,he⟩ := h
  exact ⟨v,hv,he.trans hfg⟩

theorem JetBound.add (h : JetBound ε f m C) (h' : JetBound ε g m D) :
    JetBound ε (fun z => f z + g z) m (C+D) := by
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨w,hw,hg⟩ := h'
  refine ⟨v+w,(norm_add_le _ _).trans (add_le_add hv hw),fun z hz => ?_⟩
  dsimp only
  rw [← he hz,← hg hz,jet_value _ hz,jet_value _ hz,jet_value _ hz,map_add]
  rfl

theorem JetBound.smul (h : JetBound ε f m C) (c : ℂ) :
    JetBound ε (fun z => c * f z) m (‖c‖*C) := by
  obtain ⟨v,hv,he⟩ := h
  refine ⟨c • v,(norm_smul _ _).le.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg _)),
    fun z hz => ?_⟩
  dsimp only
  rw [← he hz,jet_value _ hz,jet_value _ hz,map_smul]
  rfl

theorem JetBound.mul (h : JetBound ε f m C) (h' : JetBound ε g m D) :
    JetBound ε (fun z => f z * g z) m ((2^(m+1)-1)*C*D) := by
  have hC := h.nonneg
  have h₀ : 0 ≤ (2:ℝ)^(m+1)-1 := sub_nonneg.mpr (one_le_pow₀ (by norm_num))
  obtain ⟨v,hv,he⟩ := h
  obtain ⟨w,hw,hg⟩ := h'
  refine ⟨prodCLM _ _ v w,(norm_prodCLM_le _ _ _ _).trans
    (mul_le_mul (mul_le_mul_of_nonneg_left hv h₀) hw (norm_nonneg _)
      (mul_nonneg h₀ hC)),fun z hz => ?_⟩
  dsimp only
  rw [← he hz,← hg hz,jet_value _ hz,jet_value _ hz,jet_value _ hz,coord_zero_prod]
  rfl

def jetSum (A : ℕ → ℝ) (m : ℕ) := ∑ i : Fin (m+1), |A i|

theorem jet_bound_of_derivatives (s : Scales q R ε) (hd : ContDiff ℝ m f)
    (A : ℕ → ℝ) (h : ∀ n ≤ m, ∀ z ∈ domain ε, ‖iteratedDeriv n f z‖ ≤ A n) :
    JetBound ε f m (jetSum A m) := by
  have hi := (domain_geometry s.pos s.thin).2
  let v := ofContDiffOn (domain ε) m hi f hd.contDiffOn
  have he (i : Fin (m+1)) (z : domain ε) :
      coord (domain ε) m i v z = iteratedDeriv i.val f z := by
    unfold v
    rw [coord_ofContDiffOn]
    exact iteratedDerivWithin_eq_iteratedDeriv hi
      (hd.of_le (by exact_mod_cast Nat.le_of_lt_succ i.isLt : (i.val:ℕ∞ω) ≤ m)).contDiffAt
      z.property
  refine ⟨v,?_,fun z hz => ?_⟩
  · rw [norm_eq_sum,jetSum]
    refine Finset.sum_le_sum fun i _ => (ContinuousMap.norm_le _ (abs_nonneg _)).mpr ?_
    intro z
    rw [he]
    exact (h _ (Nat.le_of_lt_succ i.isLt) _ z.property).trans (le_abs_self _)
  rw [jet_value _ hz,he]
  simp

end GsqgSingular.Band
