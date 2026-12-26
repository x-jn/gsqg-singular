/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.OldFlowDrop
public import GsqgSingular.CausalObservedColumn

@[expose] public section

/-!
# Subexponential growth on surviving families

A nonterminal frame is tested using the drop of the next scalar.
The last frame is tested directly against the full flow. Both tests
are uniform in the truncation, the clock, and the physical prefix.
-/

noncomputable section
namespace GsqgSingular.OldFlow
open Set Filter Scales LayerScale FrameChain FiniteHistory
open TrialUpdate (Domain)
open Causal.Observed (matrix total matrix_speed)
set_option maxRecDepth 4096
set_option maxHeartbeats 600000

variable {α b first c C ε : ℝ} {K : ℕ → ℝ}

theorem drop_excludes_growth {a g M α C l w ε : ℝ} {N : ℕ}
    (hg : 0 < g) (hw : 0 ≤ w) (hw' : w ≤ 1) (hl : 0 < l)
    (hn : 2*α*C + 1 < N*ε) (hM : 0 < M) (hm : M ≤ Real.exp l)
    (ha : Real.exp (-(2*α*C)*l) ≤ a) (hd : a ≤ M*(w/g)^N) :
    g < Real.exp (ε*l) := by
  by_contra! hb
  have h₁ := (le_div_iff₀ (pow_pos hg N)).mp (show a ≤ M*w^N/g^N from by
    rwa [div_pow,← mul_div_assoc] at hd)
  have h₂ := mul_le_mul ha (pow_le_pow_left₀ (Real.exp_pos _).le hb N)
    (pow_nonneg (Real.exp_pos _).le _) ((Real.exp_pos _).le.trans ha)
  have h₃ := h₂.trans (h₁.trans ((mul_le_of_le_one_right hM.le (pow_le_one₀ hw hw')).trans hm))
  rw [← Real.exp_natCast_mul,← Real.exp_add,Real.exp_le_exp] at h₃
  linarith only [h₃,mul_lt_mul_of_pos_right hn hl]

theorem Survives.terminal (h : Survives α b first c C K) (ha : 1 < α) (hu : α < 2)
    (hb : 0 < b) (hf : 0 < first) (hc : 0 < c) :
    ∃ M : ℝ, ∀ {n : ℕ} {B S : ℝ} {x : Domain α b first c C K} {y : Stage b},
      physical ha hu n B x S → S ≤ T b →
      EqOn y.M (matrix ha hu.le B (T_pos b) n x n) (Icc 0 S) →
      ∀ t ∈ Icc 0 S, y.F.g t ≤ M := by
  obtain ⟨M,hM⟩ := Clock.compact_flow_bound ha hu.le (T_pos b)
    (compact_candidates (zero_lt_one.trans ha) hb hf hc C K) h Clock.continuous_horizontalStretch
  refine ⟨M,?_⟩
  intro n B S x y hp hS he t ht
  let F := RecoveryEnergy.Geometry.subframe y.F hS
  have hmat (u : ℝ) (hu' : u ∈ Icc 0 S) :
      y.M u = fderiv ℝ (Clock.physicalVelocity ha hu.le B (datum n x) u) 0 := by
    have hu'' := Icc_subset_Icc_right hS hu'
    rw [total ha hu.le B (T_pos b) n x hu'',← matrix_speed ha hu.le B (T_pos b) n x n hu'']
    exact he hu'
  have hr := Clock.frame_stretch (f := datum n x) (R := S) (M := y.M)
    ha hu.le (T_pos b) B hp.2 (datum_even n x)
    (RecoveryEnergy.physical_threshold hp) hS F hmat ⟨t,ht⟩
  exact hr.symm.trans_le (hM _ (Schauder.assembled_mem (Finset.range (n+1)) x) B _ _)

set_option maxHeartbeats 900000 in
theorem Survives.subcritical (h : Survives α b first c C K)
    (ha : 1 < α) (hu : α < 2) (hb : 800 ≤ b) (hf : 0 < first) (hf' : first ≤ 1)
    (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ i : ℕ in atTop, ∀ {n : ℕ} {B S D m A β c' C' : ℝ} {J : ℕ → ℝ}
      {x : Domain α b first c C K} {y : ℕ → Stage b} {g : Path} {W : ℕ → Path},
      i ≤ n → 1 ≤ m → LayerScale.Growth b c' C' n (lengths y) →
      FirstWindow ha hu B S D m n x y W →
      (∀ j < n, TrialChoice.Unscaled b A J (W j)) →
      RecoveryEnergy.Seed ha hu B S β n x g (UniformDecay.time (T b) g) →
      EqOn (y n).M (matrix ha hu.le B (T_pos b) n x n) (Icc 0 S) →
      ∀ t ∈ Icc 0 S, (y i).F.g t < Real.exp (ε * L b i) := by
  have hb' : 0 < b := by linarith
  obtain ⟨N,hN⟩ := exists_nat_gt ((2*α*C + 1)/ε)
  obtain ⟨M,hM,hdrop⟩ := h.uniform_drop ha hu hb hf hf' hc N
  obtain ⟨A,hend⟩ := h.terminal ha hu hb' hf hc
  filter_upwards [(tendsto_L hb').eventually_ge_atTop M,
    (tendsto_L hb').eventually_ge_atTop (A/ε)] with i hL hL'
  intro n B S D m A' β c' C' J x y g W hi hm hg hw hW hs hM' t ht
  have hw' := hw
  obtain ⟨hS,hp,_⟩ := hw'
  rcases hi.eq_or_lt with eq | hi'
  · subst n
    refine (hend hp hS.2 hM' t ht).trans_lt ?_
    have hle : A ≤ ε*L b i := (div_le_iff₀' he).mp hL'
    exact (hle.trans_lt (lt_add_one _)).trans_le (Real.add_one_le_exp _)
  have h₁ : Real.exp (-(2*α*C) * L b i) ≤ Schauder.amplitude x (i+1) :=
    (x.2 (i+1)).property.1
  have h₂ := hdrop hm hg hw hW hs t ht (i+1) hi'
  exact drop_excludes_growth ((y i).F.positive t (Icc_subset_Icc_right hS.2 ht))
    (w_pos b i).le (w_lt_one b i).le (L_pos b i) ((div_lt_iff₀ he).mp hN) hM
    ((hL.trans (le_add_of_nonneg_right zero_le_one)).trans (Real.add_one_le_exp _)) h₁ h₂

end GsqgSingular.OldFlow
end
