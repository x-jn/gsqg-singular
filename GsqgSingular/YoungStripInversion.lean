/- Jianuo Xu, 2026. CC BY 4.0. -/
module

public import GsqgSingular.YoungStripProduct
public import GsqgSingular.Horizontal.LatticeInverse
public import GsqgSingular.Horizontal.LatticeMeasure
public import GsqgSingular.Horizontal.Reality

@[expose] public section

/-!
# Reflection and conjugation recovered from the complete lattice

The argument uses the entire period of the reconstructed field at each
time and label. In particular it also treats the zero Fourier mode.
-/

noncomputable section
set_option synthInstance.maxHeartbeats 140000
set_option synthInstance.maxSize 512
set_option maxHeartbeats 700000
open Set
open scoped ENNReal
namespace GsqgSingular.YoungStrip
open Horizontal Horizontal.VerticalJet

open Horizontal.Capped MeasureTheory
open scoped ComplexConjugate

variable {T : Type*} [TopologicalSpace T] [CompactSpace T] {ε : ℝ} {m : ℕ}
    {G : Grid} {K : ℝ≥0∞} {W : Weights T}

theorem flip_mem {y : ℝ} (hy : y ∈ domain ε) : -y ∈ domain ε := by
  rcases hy with ⟨ha,hb⟩|⟨ha,hb⟩
  · exact Or.inr ⟨by linarith, by linarith⟩
  · exact Or.inl ⟨by linarith, by linarith⟩

def flip (y : domain ε) : domain ε := ⟨-y.val, flip_mem y.property⟩

theorem phase_conj (G : Grid) (j : ℤ) (x : ℝ) :
    phase G (-j) x = conj (phase G j x) := by
  simp only [phase,Grid.freq_neg,neg_mul,Complex.ofReal_neg,
    ← Complex.exp_conj,map_mul,Complex.conj_ofReal,Complex.conj_I,mul_neg]

theorem phase_flip (G : Grid) (j : ℤ) (x : ℝ) :
    phase G (-j) (-x) = phase G j x := by
  simp [phase]

variable (u : Space G K W (domain ε) m) (t : T) (y : domain ε)

def atom (j : ℤ) : ℂ := coordCLM (domain ε) m 0 y (coeff u j t)

theorem atom_value (j : ℤ) :
    atom u t y j = value 0 (coeff u j t) y := by
  rw [value,Compactness.rep_of_mem _ y.property,component_eq _ _ (Nat.zero_le m)]
  rfl

theorem eval_hasSum (x : ℝ) :
    HasSum (fun j => phase G j x * atom u t y j) (eval G K W m x t y u) := by
  have h := (coordCLM (domain ε) m 0 y).hasSum (synth_hasSum u x t)
  simp only [wave,map_smul,smul_eq_mul] at h
  exact h

theorem eval_inverse (j : ℤ) :
    atom u t y j = (G.period : ℂ)⁻¹ *
      ∫ x in G.cell, phase G (-j) x * eval G K W m x t y u := by
  have hs : Continuous (fun x => synth G K W (domain ε) m x t u) := by
    simp_rw [← synth_spectrum]
    exact StarProduct.synth_continuous ((data u t).integrable (W.ω_pos t).le)
  have hc : Continuous (fun x => phase G (-j) x • synth G K W (domain ε) m x t u) :=
    (show Continuous (phase G (-j)) by unfold phase; fun_prop).smul hs
  have hi : IntegrableOn (fun x => phase G (-j) x • synth G K W (domain ε) m x t u)
      G.cell volume := hc.continuousOn.integrableOn_compact
    (show IsCompact G.cell from isCompact_Icc)
  rw [atom,inversion u t j,map_smul,← (coordCLM (domain ε) m 0 y).integral_comp_comm hi]
  simp only [map_smul,smul_eq_mul]
  rfl

theorem atom_conj (h : ∀ x, conj (eval G K W m x t y u) = eval G K W m x t y u)
    (j : ℤ) :
    atom u t y (-j) = conj (atom u t y j) := by
  rw [eval_inverse,eval_inverse,map_mul,map_inv₀,Complex.conj_ofReal,← integral_conj]
  simp only [map_mul,← phase_conj,h]

theorem atom_even (h : ∀ x, eval G K W m (-x) t (flip y) u = eval G K W m x t y u)
    (j : ℤ) :
    atom u t (flip y) (-j) = atom u t y j := by
  rw [eval_inverse,eval_inverse]
  have he : Neg.neg ⁻¹' G.cell = G.cell := by
    ext x
    simp only [mem_preimage,Grid.cell,mem_Icc,← abs_le,abs_neg]
  have hn := (Measure.measurePreserving_neg (volume : Measure ℝ)).setIntegral_preimage_emb
    measurableEmbedding_neg (fun x => phase G (- -j) x * eval G K W m x t (flip y) u) G.cell
  rw [he] at hn
  simp only [phase_flip,h] at hn
  exact congrArg ((G.period : ℂ)⁻¹ * ·) hn.symm

theorem eval_odd (h : ∀ j, atom u t (flip y) (-j) = -atom u t y j) (x : ℝ) :
    eval G K W m (-x) t (flip y) u = -eval G K W m x t y u := by
  rw [← (eval_hasSum u t (flip y) (-x)).tsum_eq,← (eval_hasSum u t y x).tsum_eq,
    ← (Equiv.neg ℤ).tsum_eq,← tsum_neg]
  exact tsum_congr fun j => by simp only [Equiv.neg_apply,phase_flip,h,mul_neg]

end GsqgSingular.YoungStrip
