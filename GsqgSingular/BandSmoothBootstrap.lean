/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.BandSmoothSplit
public import GsqgSingular.BandSmoothFinite

@[expose] public section

/-!
# Closing the finite iteration at the prescribed vertical order

The iteration count depends on q and the target order. Neither the
frequency nor the distance to a spectral threshold enters the count.
-/

noncomputable section
open Set MeasureTheory Filter
namespace GsqgSingular.Band.Smooth
open Horizontal Horizontal.VerticalJet

variable {ε q R : ℝ} {φ : ℝ → ℝ}

theorem approximate (s : Scales q R ε) (h : Bump ε φ) (m n : ℕ) :
    ∃ T : ℝ, 1 ≤ T ∧ ∀ p ∈ box, ∀ k > 0, ∀ (B : ℝ) (g f : ℝ → ℂ),
      JetBound ε g m B → Fixed s φ k p g f → Integrable (scalarWave φ f) →
      (∫ z, ‖scalarWave φ f z‖) ≤ 2*B →
        Approx ε φ m (n*(1-q)) (T*B) f := by
  induction n with
  | zero =>
    refine ⟨2,by norm_num,?_⟩
    intro _ _ _ _ B _ f hg _ hi hb
    rw [Nat.cast_zero,zero_mul]
    refine ⟨0,_,jet_zero _ _ (mul_nonneg (by norm_num) hg.nonneg),hi,Decays.base hb,?_⟩
    exact Eventually.of_forall fun z => by simp [scalarWave]
  | succ n ih =>
    obtain ⟨U,hU,hu⟩ := ih
    have hr : 0 ≤ n*(1-q) := mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr s.exponent.2.le)
    obtain ⟨T,hT,ht⟩ := advance s h m hr
    refine ⟨T*U,one_le_mul_of_one_le_of_one_le hT hU,?_⟩
    intro p hp k hk B g f hg he hi hb
    have h₁ := hu p hp k hk B g f hg he hi hb
    have h₂ := ht p hp k hk _ g f (hg.weaken (le_mul_of_one_le_left hg.nonneg hU)) he h₁
    rw [Nat.cast_succ,add_mul,one_mul,mul_assoc]
    exact h₂.next h s.thin

theorem regular_fixed (s : Scales q R ε) (h : Bump ε φ) (m : ℕ) :
    ∃ C > 0, ∀ p ∈ box, ∀ k > 0, ∀ (B : ℝ) (g f : ℝ → ℂ),
      JetBound ε g m B → Fixed s φ k p g f → Integrable (scalarWave φ f) →
      (∫ z, ‖scalarWave φ f z‖) ≤ 2*B →
        ∃ v : Jet (domain ε) m, value 0 v =ᵐ[both (density φ)] f ∧ ‖v‖ ≤ C*B := by
  have hq := sub_pos.mpr s.exponent.2
  obtain ⟨n,hn⟩ := exists_nat_gt (((m:ℝ)+2)/(1-q))
  have hr : 0 ≤ n*(1-q) := mul_nonneg (Nat.cast_nonneg _) hq.le
  obtain ⟨U,hU,hu⟩ := approximate s h m n
  obtain ⟨T,hT,ht⟩ := advance s h m hr
  have hC := cost_nonneg m
  have h₁ : 0 < T := one_pos.trans_le hT
  have h₂ : 0 < U := one_pos.trans_le hU
  refine ⟨(1+cost m)*T*U,by positivity,?_⟩
  intro p hp k hk B g f hg he hi hb
  have h₃ := hu p hp k hk B g f hg he hi hb
  obtain ⟨u,y,hv,hy,hd,_,_,hf⟩ :=
    ht p hp k hk _ g f (hg.weaken (le_mul_of_one_le_left hg.nonneg hU)) he h₃
  have h₄ := ((div_lt_iff₀ hq).mp hn).le.trans (le_add_of_nonneg_right hq.le)
  obtain ⟨he',hj⟩ := reconstruct_jet s hy (hd.weaken h₄ le_rfl)
  obtain ⟨v,hvb,hve⟩ := hv.add hj
  have he'' : y =ᵐ[both (density φ)] reconstruct y :=
    (h.graph_ae s.thin).mpr (he'.mono fun _ hz _ => hz)
  refine ⟨v,?_,hvb.trans (le_of_eq (by ring))⟩
  filter_upwards [hf,he'',h.profile.both_domain] with z hz hz' hmem
  rw [hve hmem,hz,hz']

end GsqgSingular.Band.Smooth
