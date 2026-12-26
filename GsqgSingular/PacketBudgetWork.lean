/- Jianuo Xu. CC BY 4.0. -/
module

public import GsqgSingular.PacketBudgetCarrierExtraction
public import GsqgSingular.Horizontal.LatticeInput
public import GsqgSingular.Horizontal.LatticeSynthesis

@[expose] public section

/-!
# Transfer to the capped space on a compact clock

The allowance and the analytic radius may vary with time. To pass from
the variable horizontal scale inside the potential to the unit scale
of the work norm, we spend m powers of 1+|k| in the cutoff estimate.
The amplitude is restored before the transfer.
-/

noncomputable section
namespace GsqgSingular.PacketBudget
open Horizontal Horizontal.Capped Horizontal.VerticalJet
open scoped ENNReal

set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512

variable {S : Type*} [TopologicalSpace S] [CompactSpace S] {m : ℕ}
    {ε K ρ R : ℝ} {err : ℝ → ℝ → ℝ → ℝ → ℂ}
    {G : Grid} {σ r : S → ℝ} {W : Weights S}

abbrev Work (G : Grid) (K : ℝ) (W : Weights S) (ε : ℝ) (m : ℕ) :=
  Capped.Space G (ENNReal.ofReal K) W (domain ε) m

def workValue (U : Work G K W ε m) (x : ℝ) (t : S) (y : domain ε) :=
  coordCLM (domain ε) m 0 y (synth G (ENNReal.ofReal K) W (domain ε) m x t U)

def InWork (G : Grid) (m : ℕ) (K : ℝ) (W : Weights S) (ε : ℝ)
    (σ r : S → ℝ) (err : ℝ → ℝ → ℝ → ℝ → ℂ) (R : ℝ) : Prop :=
  ∃ U : Work G K W ε m, ‖U‖ ≤ R ∧
    ∀ t x (y : domain ε), workValue U x t y = err (σ t) (r t) x y

theorem work_order {E : Set ℝ} [CompactSpace E] {a b u : ℝ}
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (k : ℝ) (v : Jet E m) :
    A a k ((u:ℂ) • v) ≤ u * ((1+|k|)^m * A b k v) := by
  rw [A_smul,Complex.norm_real,Real.norm_of_nonneg hu]
  refine mul_le_mul_of_nonneg_left ((A_le ha k v).trans ?_) hu
  exact mul_le_mul (pow_le_pow_left₀ (P_nonneg ha k)
    (by simpa only [P,one_mul] using P_mono ha' k) m)
      (norm_le_A hb _ _) (norm_nonneg _) (by positivity)

theorem work_weight {V : S → ℤ → Jet (domain ε) m}
    (hK : 0 ≤ K) (hρ : ∀ t, W.ρ t ≤ ρ) (hω : ∀ t, W.ω t ≤ 1)
    (hσ : ∀ t, 0 ≤ σ t) (hr : ∀ t, 0 < r t) (hw : ∀ t, r t ≤ W.w t)
    (n : ℤ) (hdd : BddAbove (Set.range fun t => A (σ t) (G.freq n) (V t n)))
    (F : C(S, Jet (domain ε) m)) (hF : ∀ t, F t = (r t:ℂ) • V t n) [Nonempty S] :
    weight W (ENNReal.ofReal K) (G.freq n) F ≤ outputMass G m K ρ σ V n := by
  let k := G.freq n
  have h₀ (t : S) : A (σ t) k (V t n) ≤ ⨆ s, A (σ s) k (V s n) := le_ciSup hdd t
  obtain ⟨t₀⟩ := ‹Nonempty S›
  have hpos : 0 ≤ outputMass G m K ρ σ V n :=
    mul_nonneg (gridWeight_pos _ _ _ _ _).le ((A_nonneg (hσ t₀) _ _).trans (h₀ t₀))
  refine Weights.envelope_le _ _ _ hpos fun t => ?_
  rw [factor_eq,height_finite hK,hF]
  have he := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hρ t)
    (le_min (abs_nonneg k) hK))
  have hu := work_order (W.ω_pos t).le (hω t) (hσ t) (hr t).le k (V t n)
  have hn := A_nonneg (hσ t) k (V t n)
  have hv := hu.trans (mul_le_mul (hw t)
    (mul_le_mul_of_nonneg_left (h₀ t) (by positivity : 0 ≤ (1+|k|)^m))
    (mul_nonneg (by positivity) hn) (W.w_pos t).le)
  refine (mul_le_mul_of_nonneg_left hv
    (div_nonneg (Real.exp_pos _).le (W.w_pos t).le)).trans ?_
  rw [← mul_assoc,div_mul_cancel₀ _ (W.w_pos t).ne']
  refine (mul_le_mul_of_nonneg_right he
    (mul_nonneg (by positivity) (hn.trans (h₀ t)))).trans_eq ?_
  rw [outputMass,gridWeight,multiplier,← mul_assoc,mul_comm (Real.exp _)]

set_option maxHeartbeats 620000 in
theorem UniformError.inWork [Nonempty S] [FirstCountableTopology S]
    (h : UniformError G m m K ρ ε σ r err R)
    (hK : 0 ≤ K) (hρ : ∀ t, W.ρ t ≤ ρ) (hω : ∀ t, W.ω t ≤ 1)
    (hσ : ∀ t, 0 ≤ σ t) (hr : ∀ t, 0 < r t) (hw : ∀ t, r t ≤ W.w t)
    (hsc : Continuous σ) (hrc : Continuous r) :
    InWork G m K W ε σ r err R := by
  obtain ⟨V,hc,hdd,hs,hb,hv⟩ := h
  let F := fun n => (⟨fun t => (r t:ℂ) • V t n,
    (Complex.continuous_ofReal.comp hrc).smul (hc hsc hrc n)⟩ : C(S, Jet (domain ε) m))
  have he (n) := work_weight hK hρ hω hσ hr hw n (hdd n) (F n) (fun _ => rfl)
  have hF : Capped.Finite G (ENNReal.ofReal K) W F :=
    Summable.of_nonneg_of_le (fun _ => weight_nonneg _ _ _ _) he hs
  refine ⟨hF.toSpace,hF.norm.trans_le ((Summable.tsum_le_tsum he hF hs).trans hb),?_⟩
  intro t x y
  let L := coordCLM (domain ε) m 0 y
  have hL := L.hasSum (synth_hasSum hF.toSpace x t)
  have hz := (hv t x y).mul_left (r t:ℂ)
  rw [← mul_assoc,← Complex.ofReal_mul,mul_inv_cancel₀ (hr t).ne',Complex.ofReal_one,one_mul] at hz
  refine (hL.congr_fun ?_).unique hz
  intro n
  simp only [wave,hF.coefficient,F,ContinuousMap.coe_mk,map_smul,smul_eq_mul]
  exact mul_left_comm _ _ _

end GsqgSingular.PacketBudget
